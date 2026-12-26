"""Unit & governance tests for TimevaultCert-Frontier (`arXiv:2611.41404`)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

from python.timevault_engine import (
    MvRcuCluster,
    OutwardBound,
    cow_wls_overlap,
    node_page_layout_safe,
    non_cow_wls_overlap,
    outward_le_gate,
    pws_overlap,
    rcu_range_query,
    rcu_time_travel_load,
    stl_max_spec_retries,
    stl_split_decay_ceiling,
    stl_split_decay_sum,
    tso_rmw_eval,
)
from python.verify_parity import run_parity
from scripts.channel1_connectome_mvrcu_audit import run_channel1_audit
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_cow_wls_vs_non_cow_lost_write_fig() -> None:
    assert pws_overlap(0, 0, [1, 2], 1, 1, [3]) is True
    assert cow_wls_overlap(4, 0, 0, [1, 2], 1, 1, [3]) is True
    assert non_cow_wls_overlap(0, 0, [1, 2], 1, 1, [3]) is False
    # Disjoint installation slots on same node without replacing it do not overlap
    assert pws_overlap(1, 0, [2], 1, 3, [4]) is False
    assert cow_wls_overlap(8, 1, 0, [2], 1, 3, [4]) is False


def test_memlayout_page_cert_bounds() -> None:
    assert node_page_layout_safe(48, 64, 16, 64, 4096, 4096, 65536) is True
    assert node_page_layout_safe(48, 64, 16, 48, 4096, 4096, 65536) is False
    assert node_page_layout_safe(64, 253, 16, 64, 4096, 0, 4096) is False
    assert node_page_layout_safe(48, 64, 16, 64, 4096, 65536, 65536) is False


def test_stl_split_decay_exact_series_and_retry_ceiling() -> None:
    alpha = Fraction(6, 100)
    ceil = stl_split_decay_ceiling(alpha, 64)
    assert ceil == Fraction(48, 775)
    for h in range(1, 8):
        s_h = stl_split_decay_sum(alpha, 64, h)
        assert s_h < ceil
        assert (Fraction(1) - Fraction(2, 64)) * s_h == alpha * (Fraction(1) - Fraction(2, 64) ** h)
        assert stl_max_spec_retries(h) < h


def test_mvrcu_cluster_invariants_and_blocker_protection() -> None:
    cl = MvRcuCluster(3)
    for _ in range(10):
        cl.write_commit()
    cl.try_quiesce(0, 10)
    cl.try_quiesce(1, 10)
    cl.try_quiesce(2, 10)
    assert cl.check_invariants()
    assert cl.tvis == [0, 0, 10]
    assert cl.add_legal_blocker(2, 5) is True
    assert cl.add_legal_blocker(2, 0) is True
    cl.try_quiesce(0, 10)
    cl.try_quiesce(1, 10)
    assert cl.check_invariants()
    assert all(cl.tgc[k] <= 0 for k in range(3))


def test_time_travel_load_and_range_atomicity() -> None:
    ch1 = [(10, 100), (6, 60), (2, 20), (0, 1)]
    ch2 = [(9, 90), (4, 40), (0, 2)]
    assert rcu_time_travel_load(ch1, 7) == (6, 60)
    assert rcu_time_travel_load(ch1, 6) == (6, 60)
    assert rcu_range_query([ch1, ch2], 6) == [(6, 60), (4, 40)]


def test_tso_rmw_and_outward_gate_mirage() -> None:
    res = tso_rmw_eval(7, 100, 1, 20, 7, 200, 2, 10, 3)
    assert res["tso_aligned"] is False
    assert res["rmw_read_age"] == 2

    exact = Fraction(48, 775)
    cap = exact - Fraction(1, 10**16)
    mirage = exact - Fraction(2, 10**16)
    pad = Fraction(4, 10**16)
    outward = OutwardBound(mirage, mirage).widen_pad(pad)
    assert outward.contains(exact)
    assert outward_le_gate(outward, OutwardBound(cap, cap)) == "UNRESOLVED_NUMERICAL"


def test_golden_vectors_exact_parity() -> None:
    res = run_parity(REPO_ROOT / "artifacts" / "golden_vectors.json", receipt_path=None)
    assert res["status"] == "PASS"
    assert res["total_vectors"] == 128
    assert res["passed_vectors"] == 128
    assert res["agreement_rate"] == 1.0
    assert res["pearson_r"] == 1.0
    assert res["max_abs_drift"] == 0.0


def test_dual_tcb_and_hard_negative_self_tests() -> None:
    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 8
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert tcb["passed"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    assert tcb["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert tcb["lean_holes_count"] == 0
    assert tcb["python_violations_count"] == 0


def test_channel1_fallback_audit_readonly() -> None:
    rep = run_channel1_audit(fallback_only=True, write_path=None)
    assert rep["ok"] is True
    assert rep["read_only_enforced"] is True
    assert rep["external_writes"] == 0
    assert rep["gpu_vram_mib"] == 0
    assert rep["mvrcu_cluster_bridge"]["uaf_violations"] == 0
    assert rep["mvrcu_cluster_bridge"]["ro_thread_gc_live"] is True
