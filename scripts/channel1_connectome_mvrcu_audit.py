#!/usr/bin/env python3
"""Strictly read-only Channel-1 Connectome MV-RCU & Time-Travel audit for TimevaultCert-Frontier.

Reads (never writes, never modifies external files, 0 B GPU):
  1. `%LOCALAPPDATA%/connectome/ev_calibration.sqlite` via `TemporaryDirectory()` copy +
     SQLite URI `?mode=ro` -> replays live calibration prediction rows as timestamped multi-version
     B+-tree key-value commits through `MvRcuCluster` (`N = 4` threads: 3 writers + 1 read-only
     auditor), registering legal GC blockers and executing:
     - Multi-thread `TryQuiesce()` verifying `TGC_i <= TSA_i <= TVis_i <= TP_i <= TC` & `TGC_k <= TSA_i`
       with zero UAF and zero watermark rollback,
     - Exact `RCUTimeTravelLoad` point & atomic range snapshot replay across historical checkpoints,
     - `ConstellationCore.MemLayout` 4 KiB / 64 B page layout check and STL split-decay ceiling check.
  2. `%LOCALAPPDATA%/connectome/reflex_ab_evidence.json` read-only -> audits distinct rule/audit
     keys as secondary snapshot keys to confirm atomic multi-key range reads without torn states.

When live host files are unavailable (e.g. GitHub Actions CI) or `--fallback-only` is set,
runs on an anonymized deterministic fixture matching the exact schema. Never emits host paths,
usernames, or secrets in `artifacts/channel1_mvrcu_audit.json`.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import sqlite3
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.timevault_engine import (  # noqa: E402
    MvRcuCluster,
    OutwardBound,
    node_page_layout_safe,
    outward_le_gate,
    rcu_range_query,
    stl_split_decay_ceiling,
    stl_split_decay_sum,
)


def _fallback_events() -> list[tuple[int, int]]:
    """Deterministic anonymized fallback `(key_bucket, scaled_value)` stream for CI/offline runs."""
    return [(i % 16, 500 + ((i * 37) % 500)) for i in range(1, 81)]


def _connectome_dir() -> Path | None:
    local_app = os.environ.get("LOCALAPPDATA", "")
    if not local_app:
        return None
    p = Path(local_app) / "connectome"
    return p if p.is_dir() else None


def _load_telemetry_events_readonly(
    fallback_only: bool,
) -> tuple[str, list[tuple[int, int]], dict[str, int]]:
    """Load anonymized telemetry commits strictly read-only (`?mode=ro` over temporary copy)."""
    if fallback_only:
        return "ci_fallback", _fallback_events(), {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}
    cdir = _connectome_dir()
    if cdir is None:
        return "ci_fallback", _fallback_events(), {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}

    db_src = cdir / "ev_calibration.sqlite"
    if not db_src.is_file():
        return "ci_fallback", _fallback_events(), {"external_writes": 0, "live_rows": 0, "reflex_keys": 0}

    st_before = db_src.stat()
    events: list[tuple[int, int]] = []
    live_rows = 0

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        db_copy = td_path / "ev_calibration.sqlite"
        shutil.copy2(db_src, db_copy)
        for suffix in ("-wal", "-shm"):
            side = cdir / f"ev_calibration.sqlite{suffix}"
            if side.is_file():
                shutil.copy2(side, td_path / f"ev_calibration.sqlite{suffix}")
        uri = f"{db_copy.as_uri()}?mode=ro"
        con = sqlite3.connect(uri, uri=True)
        try:
            cur = con.execute(
                "SELECT prediction_id, predicted_p, realized_outcome "
                "FROM ev_predictions "
                "WHERE predicted_p IS NOT NULL "
                "ORDER BY prediction_id"
            )
            for idx, (_pid, pred_p, out_val) in enumerate(cur.fetchall()):
                live_rows += 1
                key_bucket = idx % 16
                scaled_val = int(round(float(pred_p) * 1000.0)) + (1000 if (out_val is not None and float(out_val) >= 0.5) else 0)
                events.append((key_bucket, scaled_val))
        finally:
            con.close()

    st_after = db_src.stat()
    if st_before.st_size != st_after.st_size or st_before.st_mtime_ns != st_after.st_mtime_ns:
        raise RuntimeError("Read-only invariant violated on ev_calibration.sqlite")

    reflex_keys = 0
    json_src = cdir / "reflex_ab_evidence.json"
    if json_src.is_file():
        jst_before = json_src.stat()
        rdata = json.loads(json_src.read_bytes().decode("utf-8"))
        jst_after = json_src.stat()
        if jst_before.st_size != jst_after.st_size or jst_before.st_mtime_ns != jst_after.st_mtime_ns:
            raise RuntimeError("Read-only invariant violated on reflex_ab_evidence.json")
        audits = rdata.get("audits") or {}
        if isinstance(audits, dict):
            for idx, _ in enumerate(sorted(audits.keys())):
                reflex_keys += 1
                events.append((idx % 16, 2000 + idx))

    if live_rows < 10:
        return "ci_fallback", _fallback_events(), {"external_writes": 0, "live_rows": live_rows, "reflex_keys": reflex_keys}

    return (
        "live_readonly",
        events,
        {"external_writes": 0, "live_rows": live_rows, "reflex_keys": reflex_keys},
    )


def run_channel1_audit(
    *,
    fallback_only: bool = False,
    write_path: Path | None = None,
) -> dict[str, Any]:
    mode, events, meta = _load_telemetry_events_readonly(fallback_only)

    # Replay telemetry stream through 4-thread MV-RCU cluster (3 writers + 1 read-only auditor)
    n_threads = 4
    cl = MvRcuCluster(n_threads)
    n_keys = 16
    chains: list[list[tuple[int, int]]] = [[(0, 0)] for _ in range(n_keys)]
    inv_violations = 0
    uaf_violations = 0
    snapshots_pinned: list[int] = []
    quiesce_calls = 0

    for step_idx, (k_bucket, val) in enumerate(events):
        ts = cl.write_commit()
        chains[k_bucket].insert(0, (ts, val))
        # Periodic TryQuiesce across all threads including read-only thread 3 (proving TC_i liveness)
        if (step_idx + 1) % 4 == 0:
            for tid in range(n_threads):
                cl.try_quiesce(tid, cl.tc)
                quiesce_calls += 1
            if not cl.check_invariants():
                inv_violations += 1
            for i in range(n_threads):
                for k in range(n_threads):
                    if cl.tgc[k] > cl.tsa[i]:
                        uaf_violations += 1
        # Pin a legal GC-blocker snapshot at 25% and 50% of stream
        if step_idx in (len(events) // 4, len(events) // 2):
            if cl.add_legal_blocker(3, cl.tc):
                snapshots_pinned.append(cl.tc)

    # Final quiescence sweep across all 4 threads
    for tid in range(n_threads):
        cl.try_quiesce(tid, cl.tc)
        quiesce_calls += 1
    if not cl.check_invariants():
        inv_violations += 1

    # Verify exact atomic time-travel range queries on every pinned snapshot + regular TVis range
    tt_checks = 0
    tt_exact = 0
    targets = [*snapshots_pinned, cl.tvis[3]]
    for t_tt in targets:
        if cl.tsa[3] <= t_tt <= cl.tvis[3]:
            snap = rcu_range_query(chains, t_tt)
            ok_snap = True
            for k in range(n_keys):
                oracle = max((e for e in chains[k] if e[0] <= t_tt), key=lambda x: x[0])
                if snap[k] != oracle:
                    ok_snap = False
            tt_checks += 1
            if ok_snap:
                tt_exact += 1

    # Verify read-only thread 3 advanced TVis > 0 (TC_i vs TWL_i liveness)
    ro_thread_live = cl.tvis[3] > 0 and cl.tvis[3] == cl.tc

    # Verify canonical page layout + STL split-decay ceiling via fail-closed outward bound gate
    page_safe = node_page_layout_safe(48, 64, 16, 64, 4096, 4096, 65536)
    s_h = stl_split_decay_sum(Fraction(6, 100), 64, 4)
    ceil = stl_split_decay_ceiling(Fraction(6, 100), 64)
    outward_verdict = outward_le_gate(
        OutwardBound.from_float64_outward(float(s_h), ulp_steps=1),
        OutwardBound(ceil, ceil),
    )

    ok = (
        inv_violations == 0
        and uaf_violations == 0
        and tt_checks > 0
        and tt_exact == tt_checks
        and ro_thread_live
        and page_safe
        and outward_verdict == "CERTIFIED_VALID"
        and meta["external_writes"] == 0
    )

    report: dict[str, Any] = {
        "schema_version": "timevaultcert.channel1_audit.v1",
        "paper_arxiv": "2611.41404",
        "ok": ok,
        "read_only_enforced": True,
        "external_writes": 0,
        "gpu_vram_mib": 0,
        "source_mode": mode,
        "live_ev_rows": meta["live_rows"],
        "live_reflex_keys": meta["reflex_keys"],
        "events_replayed": len(events),
        "mvrcu_cluster_bridge": {
            "threads": n_threads,
            "final_tc": cl.tc,
            "final_tvis_ro": cl.tvis[3],
            "final_tsa_ro": cl.tsa[3],
            "final_tgc_ro": cl.tgc[3],
            "active_blockers": sorted(cl.blockers),
            "quiesce_calls": quiesce_calls,
            "inv_violations": inv_violations,
            "uaf_violations": uaf_violations,
            "ro_thread_gc_live": ro_thread_live,
        },
        "time_travel_range_bridge": {
            "snapshots_pinned": snapshots_pinned,
            "range_queries_checked": tt_checks,
            "range_queries_exact": tt_exact,
        },
        "stl_and_memlayout_bridge": {
            "canonical_page_4k_safe": page_safe,
            "stl_s4_float": round(float(s_h), 8),
            "stl_ceiling_float": round(float(ceil), 8),
            "outward_bound_verdict": outward_verdict,
        },
    }
    if write_path is not None:
        write_path.parent.mkdir(parents=True, exist_ok=True)
        write_path.write_text(
            json.dumps(report, indent=2, sort_keys=True) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Strictly read-only Channel-1 Connectome MV-RCU & Time-Travel audit."
    )
    ap.add_argument("--read-only", action="store_true", help="Explicit read-only confirmation flag.")
    ap.add_argument(
        "--fallback-only", action="store_true", help="Use deterministic CI fallback fixture."
    )
    ap.add_argument(
        "--write",
        type=Path,
        default=REPO_ROOT / "artifacts" / "channel1_mvrcu_audit.json",
    )
    ap.add_argument("--pretty", action="store_true")
    args = ap.parse_args(argv)

    rep = run_channel1_audit(fallback_only=args.fallback_only, write_path=args.write)
    print(json.dumps(rep, indent=2 if args.pretty else None, sort_keys=True))
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
