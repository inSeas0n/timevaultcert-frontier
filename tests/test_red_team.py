"""Adversarial 4-class red-team suite tests (`RT1`-`RT4`) for TimevaultCert-Frontier."""

from __future__ import annotations

from python.redteam_suite import run_redteam


def test_redteam_all_four_classes_pass() -> None:
    rep = run_redteam(write_path=None)
    assert rep["status"] == "PASS"
    assert rep["passed_classes"] == 4
    assert rep["total_classes"] == 4
    assert rep["gpu_vram_mib"] == 0


def test_redteam_rt2_zero_uaf_and_zero_rollback() -> None:
    rep = run_redteam(write_path=None)
    rt2 = next(c for c in rep["classes"] if c["class"] == "RT2_mvrcu_grace_period_uaf")
    assert rt2["passed"] is True
    assert rt2["inv_violations"] == 0
    assert rt2["rollback_violations"] == 0
    assert rt2["uaf_violations"] == 0
    assert rt2["illegal_blockers_rejected"] > 0


def test_redteam_rt4_all_eight_bugcert_witnesses() -> None:
    rep = run_redteam(write_path=None)
    rt4 = next(c for c in rep["classes"] if c["class"] == "RT4_bugcert_w1_to_w8_and_float_mirage")
    assert rt4["passed"] is True
    assert rt4["witnesses_passed"] == 8
    assert rt4["witnesses_total"] == 8
    assert rt4["w8_verdict"] == "UNRESOLVED_NUMERICAL"
    assert rt4["live_nextafter_verdict"] == "UNRESOLVED_NUMERICAL"
