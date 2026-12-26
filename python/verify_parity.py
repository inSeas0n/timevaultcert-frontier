#!/usr/bin/env python3
"""Exact 1:1 Lean-to-Python golden-vector parity verifier for TimevaultCert (arXiv:2611.41404).

Verifies all 128 balanced exact vectors emitted by `lean/EmitGoldenVectors.lean` across
8 families (16 each) against `python/timevault_engine.py`, enforcing:
  - agreement_rate = 1.0
  - pearson_r = 1.0 (with exact-equality short-circuit avoiding 1-ULP float64 drift)
  - max_abs_drift = 0.0
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.timevault_engine import (  # noqa: E402
    OutwardBound,
    align_pad,
    cow_lock_count,
    cow_wls_overlap,
    frac_to_pair,
    is_pow2,
    mvrcu_try_quiesce_step,
    node_page_layout_safe,
    non_cow_wls_overlap,
    outward_le_gate,
    pair_to_frac,
    pws_overlap,
    qsbr_blocker_liveness_eval,
    stl_decay_ratio,
    stl_max_spec_retries,
    stl_split_decay_ceiling,
    stl_split_decay_sum,
    tso_rmw_eval,
    tt_barrier_eval,
)


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    if len(xs) < 2 or len(xs) != len(ys):
        return 1.0 if xs == ys else 0.0
    if xs == ys and any(x != xs[0] for x in xs):
        return 1.0
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 and dy == 0.0:
        return 1.0
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def _verify_vector(vec: dict[str, Any]) -> tuple[bool, list[tuple[Fraction, Fraction]], list[str]]:
    kind = str(vec["kind"])
    scalars: list[tuple[Fraction, Fraction]] = []
    diffs: list[str] = []

    def cmp_rat(label: str, lean_pair: list[int], py_val: Fraction) -> None:
        lv = pair_to_frac(lean_pair)
        scalars.append((lv, py_val))
        if lv != py_val or frac_to_pair(py_val) != lean_pair:
            diffs.append(f"{label}: lean={lean_pair} py={frac_to_pair(py_val)}")

    def cmp_int(label: str, lean_val: int, py_val: int) -> None:
        scalars.append((Fraction(lean_val), Fraction(py_val)))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    def cmp_bool(label: str, lean_val: bool, py_val: bool) -> None:
        scalars.append((Fraction(int(lean_val)), Fraction(int(py_val))))
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    def cmp_str(label: str, lean_val: str, py_val: str) -> None:
        if lean_val != py_val:
            diffs.append(f"{label}: lean={lean_val} py={py_val}")

    if kind == "cow_wls":
        b = int(vec["branching"])
        inst1, slot1 = int(vec["inst1"]), int(vec["slot1"])
        repl1 = [int(x) for x in vec["repl1"]]
        inst2, slot2 = int(vec["inst2"]), int(vec["slot2"])
        repl2 = [int(x) for x in vec["repl2"]]
        cmp_bool("pws_overlap", bool(vec["pws_overlap"]), pws_overlap(inst1, slot1, repl1, inst2, slot2, repl2))
        cmp_bool(
            "cow_wls_overlap",
            bool(vec["cow_wls_overlap"]),
            cow_wls_overlap(b, inst1, slot1, repl1, inst2, slot2, repl2),
        )
        cmp_bool(
            "non_cow_wls_overlap",
            bool(vec["non_cow_wls_overlap"]),
            non_cow_wls_overlap(inst1, slot1, repl1, inst2, slot2, repl2),
        )
        cmp_int("w1_cow_lock_count", int(vec["w1_cow_lock_count"]), cow_lock_count(b, repl1))
        cmp_int("w2_cow_lock_count", int(vec["w2_cow_lock_count"]), cow_lock_count(b, repl2))

    elif kind == "memlayout":
        hdr = int(vec["header_bytes"])
        slots = int(vec["slot_count"])
        sbytes = int(vec["slot_bytes"])
        align = int(vec["align"])
        page = int(vec["page_bytes"])
        base = int(vec["base_off"])
        arena = int(vec["total_arena_bytes"])
        pad_hdr = align_pad(hdr, align)
        slot_area = slots * sbytes
        cmp_int("padded_header", int(vec["padded_header"]), pad_hdr)
        cmp_int("slot_area_bytes", int(vec["slot_area_bytes"]), slot_area)
        cmp_int("total_used_bytes", int(vec["total_used_bytes"]), pad_hdr + slot_area)
        cmp_bool("align_is_pow2", bool(vec["align_is_pow2"]), is_pow2(align))
        cmp_bool(
            "layout_safe",
            bool(vec["layout_safe"]),
            node_page_layout_safe(hdr, slots, sbytes, align, page, base, arena),
        )

    elif kind == "stl_series":
        alpha = pair_to_frac(vec["alpha"])
        b, h, req = int(vec["b"]), int(vec["h"]), int(vec["req_locks"])
        q = stl_decay_ratio(b)
        s_h = stl_split_decay_sum(alpha, b, h)
        ceil = stl_split_decay_ceiling(alpha, b)
        lhs = (Fraction(1) - q) * s_h
        rhs = alpha * (Fraction(1) - q**h)
        gap = ceil - s_h
        r_max = stl_max_spec_retries(req)
        cmp_rat("decay_q", vec["decay_q"], q)
        cmp_rat("s_h", vec["s_h"], s_h)
        cmp_rat("ceiling", vec["ceiling"], ceil)
        cmp_rat("cleared_lhs", vec["cleared_lhs"], lhs)
        cmp_rat("closed_rhs", vec["closed_rhs"], rhs)
        cmp_rat("strict_gap", vec["strict_gap"], gap)
        cmp_int("r_max", int(vec["r_max"]), r_max)
        cmp_bool("strict_below_ceiling", bool(vec["strict_below_ceiling"]), s_h < ceil)
        cmp_bool("r_max_lt_h", bool(vec["r_max_lt_h"]), r_max < h)

    elif kind == "tso_rmw":
        res = tso_rmw_eval(
            int(vec["k1"]),
            int(vec["v1"]),
            int(vec["t1"]),
            int(vec["inst1"]),
            int(vec["k2"]),
            int(vec["v2"]),
            int(vec["t2"]),
            int(vec["inst2"]),
            int(vec["t_rmw"]),
        )
        cmp_bool("keys_disjoint", bool(vec["keys_disjoint"]), bool(res["keys_disjoint"]))
        cmp_int("tso_expected_val", int(vec["tso_expected_val"]), int(res["tso_expected_val"]))
        cmp_int("physical_final_val", int(vec["physical_final_val"]), int(res["physical_final_val"]))
        cmp_bool("tso_aligned", bool(vec["tso_aligned"]), bool(res["tso_aligned"]))
        cmp_int("rmw_read_age", int(vec["rmw_read_age"]), int(res["rmw_read_age"]))

    elif kind == "mvrcu_step":
        res = mvrcu_try_quiesce_step(
            int(vec["tc"]),
            [int(x) for x in vec["tp_in"]],
            [int(x) for x in vec["tvis_in"]],
            [int(x) for x in vec["tsa_in"]],
            [int(x) for x in vec["tgc_in"]],
            [int(x) for x in vec["blockers"]],
            int(vec["tid"]),
            int(vec["tc_read"]),
        )
        for key in ("tp_out", "tvis_out", "tsa_out", "tgc_out"):
            for idx, (lv, pv) in enumerate(zip(vec[key], res[key], strict=True)):
                cmp_int(f"{key}[{idx}]", int(lv), int(pv))
        cmp_int("tvis_new", int(vec["tvis_new"]), int(res["tvis_new"]))
        cmp_int("tsa_new", int(vec["tsa_new"]), int(res["tsa_new"]))
        cmp_int("tgc_new", int(vec["tgc_new"]), int(res["tgc_new"]))
        cmp_bool("chain_ok", bool(vec["chain_ok"]), bool(res["chain_ok"]))
        cmp_bool("safe_cross_gc", bool(vec["safe_cross_gc"]), bool(res["safe_cross_gc"]))

    elif kind == "qsbr_liveness":
        res = qsbr_blocker_liveness_eval(
            int(vec["t0_tvis"]),
            int(vec["t0_tgc"]),
            int(vec["t1_tgc"]),
            int(vec["repl_ts"]),
            int(vec["old_tsa"]),
            int(vec["min_tvis"]),
            int(vec["blocker"]),
            int(vec["global_tc"]),
            int(vec["writer_twl"]),
            int(vec["reader_twl"]),
        )
        cmp_bool("qsbr_uaf_occurs", bool(vec["qsbr_uaf_occurs"]), bool(res["qsbr_uaf_occurs"]))
        cmp_bool("mvrcu_safe", bool(vec["mvrcu_safe"]), bool(res["mvrcu_safe"]))
        cmp_int("new_tsa_raw", int(vec["new_tsa_raw"]), int(res["new_tsa_raw"]))
        cmp_bool("blocker_legal", bool(vec["blocker_legal"]), bool(res["blocker_legal"]))
        cmp_bool("tsa_rolled_back", bool(vec["tsa_rolled_back"]), bool(res["tsa_rolled_back"]))
        cmp_int("twl_tvis", int(vec["twl_tvis"]), int(res["twl_tvis"]))
        cmp_int("tc_tvis", int(vec["tc_tvis"]), int(res["tc_tvis"]))
        cmp_bool("twl_stalled", bool(vec["twl_stalled"]), bool(res["twl_stalled"]))

    elif kind == "tt_barrier":
        res = tt_barrier_eval(
            [int(x) for x in vec["chain_ts"]],
            [int(x) for x in vec["chain_vals"]],
            int(vec["tsa"]),
            int(vec["tvis"]),
            int(vec["t_target"]),
            int(vec["t_barrier"]),
            int(vec["t_b_prime"]),
            int(vec["tvis_after"]),
            int(vec["t_read_after"]),
        )
        cmp_bool("in_legal_window", bool(vec["in_legal_window"]), bool(res["in_legal_window"]))
        cmp_bool("found", bool(vec["found"]), bool(res["found"]))
        cmp_int("ret_ts", int(vec["ret_ts"]), int(res["ret_ts"]))
        cmp_int("ret_val", int(vec["ret_val"]), int(res["ret_val"]))
        cmp_bool("barrier_valid", bool(vec["barrier_valid"]), bool(res["barrier_valid"]))
        cmp_bool("read_ge_barrier", bool(vec["read_ge_barrier"]), bool(res["read_ge_barrier"]))

    elif kind == "outward_gate":
        b_l = OutwardBound.safe(pair_to_frac(vec["lhs_lo"]), pair_to_frac(vec["lhs_hi"]))
        b_r = OutwardBound.safe(pair_to_frac(vec["rhs_lo"]), pair_to_frac(vec["rhs_hi"]))
        pad = pair_to_frac(vec["pad"])
        b_w = b_l.widen_pad(pad)
        cmp_str("verdict_raw", str(vec["verdict_raw"]), outward_le_gate(b_l, b_r))
        cmp_str("verdict_widened", str(vec["verdict_widened"]), outward_le_gate(b_w, b_r))
        cmp_rat("widened_width", vec["widened_width"], b_w.width())

    else:
        diffs.append(f"unknown vector kind: {kind}")

    return len(diffs) == 0, scalars, diffs


def run_parity(
    golden_path: Path,
    *,
    receipt_path: Path | None = None,
) -> dict[str, Any]:
    raw_bytes = golden_path.read_bytes().replace(b"\r\n", b"\n")
    golden_sha = hashlib.sha256(raw_bytes).hexdigest()
    sha_sidecar = golden_path.with_name(golden_path.name + ".sha256")
    sha_ok = True
    if sha_sidecar.is_file():
        expected_sha = sha_sidecar.read_text(encoding="utf-8").strip().split()[0]
        sha_ok = expected_sha == golden_sha

    data = json.loads(raw_bytes.decode("utf-8"))
    vectors = data["vectors"]
    family_counts: dict[str, list[int]] = {}
    all_scalars: list[tuple[Fraction, Fraction]] = []
    failures: list[dict[str, Any]] = []
    passed = 0

    for vec in vectors:
        fam = str(vec["family"])
        pair = family_counts.setdefault(fam, [0, 0])
        pair[1] += 1
        ok, scalars, diffs = _verify_vector(vec)
        all_scalars.extend(scalars)
        if ok:
            passed += 1
            pair[0] += 1
        else:
            failures.append({"id": vec["id"], "family": fam, "diffs": diffs})

    total = len(vectors)
    agreement = passed / total if total > 0 else 0.0
    max_drift = max((abs(float(a - b)) for a, b in all_scalars), default=0.0)
    xs = [float(a) for a, _ in all_scalars]
    ys = [float(b) for _, b in all_scalars]
    pearson = 1.0 if all(a == b for a, b in all_scalars) else _pearson_r(xs, ys)
    status = "PASS" if (passed == total and total == 128 and max_drift == 0.0 and sha_ok) else "FAIL"

    receipt: dict[str, Any] = {
        "schema_version": "timevaultcert.parity_receipt.v1",
        "paper_arxiv": "2611.41404",
        "status": status,
        "golden_sha256": golden_sha,
        "sha256_sidecar_ok": sha_ok,
        "total_vectors": total,
        "passed_vectors": passed,
        "scalar_comparisons": len(all_scalars),
        "agreement_rate": agreement,
        "pearson_r": pearson,
        "max_abs_drift": max_drift,
        "families": {k: {"passed": v[0], "total": v[1]} for k, v in sorted(family_counts.items())},
        "failures": failures,
    }
    if receipt_path is not None:
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        receipt_path.write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return receipt


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="TimevaultCert Lean-to-Python golden parity check.")
    ap.add_argument(
        "--golden",
        type=Path,
        default=REPO_ROOT / "artifacts" / "golden_vectors.json",
    )
    ap.add_argument(
        "--write",
        type=Path,
        default=REPO_ROOT / "artifacts" / "parity_receipt.json",
    )
    ap.add_argument("--strict", action="store_true")
    args = ap.parse_args(argv)

    receipt = run_parity(args.golden, receipt_path=args.write)
    print(json.dumps(receipt, indent=2, sort_keys=True))
    return 0 if receipt["status"] == "PASS" else 2


if __name__ == "__main__":
    raise SystemExit(main())
