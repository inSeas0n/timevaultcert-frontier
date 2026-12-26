#!/usr/bin/env python3
"""Deterministic single-entry verifier for TimevaultCert-Frontier (`arXiv:2611.41404`).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with zero volatile
timestamps or `elapsed_sec` fields so repeated `--strict` runs produce zero diff.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.verify_parity import run_parity  # noqa: E402
from scripts.trust_audit import (  # noqa: E402
    run_hard_negative_self_tests,
    scan_trust_boundary,
)

EXPECTED_CORE_VERSION = "1.8.0"
EXPECTED_CORE_COMMIT = "c7649d4a74aa5957b36f86ef0da3687dc8571024"
EXPECTED_CORE_SHA256 = "6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9"
EXPECTED_CORE_BYTES = 285720
EXPECTED_TOTAL_VECTORS = 128
EXPECTED_CHALLENGE_PINS = 45
EXPECTED_VERIFY_AXIOMS_PINS = 156
EXPECTED_NEG_FILES = 8

EXPECTED_NAMESPACE_AXIOMS: dict[str, tuple[int, int]] = {
    "TimevaultCert": (1, 1),
    "TimevaultCert.BugInjection": (2, 1),
    "TimevaultCert.BugInjection.B01": (5, 0),
    "TimevaultCert.BugInjection.B02": (5, 0),
    "TimevaultCert.BugInjection.B03": (5, 0),
    "TimevaultCert.BugInjection.B04": (5, 0),
    "TimevaultCert.BugInjection.B05": (5, 0),
    "TimevaultCert.BugInjection.B06": (5, 0),
    "TimevaultCert.BugInjection.B07": (5, 0),
    "TimevaultCert.BugInjection.B08": (3, 2),
    "TimevaultCert.Core": (1, 52),
    "TimevaultCert.Proofs": (34, 24),
}

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "unknown constant",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)

SKIP_DIRS = {
    ".git",
    ".lake",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "build",
    "out",
    "tmp",
}

TEXT_EXTS = {
    ".lean",
    ".py",
    ".sh",
    ".json",
    ".sha256",
    ".toml",
    ".yaml",
    ".yml",
    ".md",
    ".txt",
    ".svg",
    ".cff",
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\](?:Users|Anti" + r"gravity)"
    + r"|/mnt/[a-z]/(?:Users|Anti" + r"gravity)"
    + r"|AppData[/\\]Local[/\\]Temp"
    + r"|\b" + "jd" + "end" + r"\b)",
    re.IGNORECASE,
)

FORBIDDEN_LABELS = (
    "Google " + "Research",
    "Anthro" + "pic",
    "NATURE " + "2-COL",
    "Nature " + "Preprint PDF",
    "analytica" + ".gg",
)


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _parse_axiom_pins(lean_file: Path) -> dict[str, str]:
    txt = lean_file.read_text(encoding="utf-8")
    pins: dict[str, str] = {}
    for m in re.finditer(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/",
        txt,
    ):
        pins[m.group(1)] = m.group(2)
    return pins


def _run_lean_strict(lean_dir: Path, rel_file: str) -> tuple[int, str]:
    env = dict(os.environ)
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            rel_file,
        ],
        check=False,
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def run_verification(*, strict: bool = False, skip_lean_build: bool = False) -> dict[str, Any]:
    lean_dir = REPO_ROOT / "lean"

    # 1. Verify vendored ConstellationCore v1.8.0 pin
    vendor_path = lean_dir / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    vendor_raw = vendor_path.read_bytes()
    vendor_sha = hashlib.sha256(vendor_raw).hexdigest()
    pin_data = json.loads(pin_path.read_text(encoding="utf-8"))
    vendor_ok = (
        vendor_sha == EXPECTED_CORE_SHA256
        and len(vendor_raw) == EXPECTED_CORE_BYTES
        and b"\r\n" not in vendor_raw
        and pin_data.get("sha256") == EXPECTED_CORE_SHA256
        and pin_data.get("version") == EXPECTED_CORE_VERSION
        and pin_data.get("tag_commit") == EXPECTED_CORE_COMMIT
    )

    # 2. Sequential Lean build & strict standalone checks
    lake_ok = True
    if not skip_lean_build:
        env = dict(os.environ)
        env["ELAN_NO_UPDATE"] = "1"
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        pb = subprocess.run(
            ["lake", "build"], check=False, cwd=lean_dir, env=env, capture_output=True, text=True
        )
        lake_ok = pb.returncode == 0

    va_rc, _ = _run_lean_strict(lean_dir, "VerifyAxioms.lean")
    ch_rc, _ = _run_lean_strict(lean_dir, "Challenge.lean")

    # 3. Parse VerifyAxioms & Challenge axiom splits (0 Classical.choice / Quot.sound / sorryAx)
    va_pins = _parse_axiom_pins(lean_dir / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(lean_dir / "Challenge.lean")
    disallowed_axioms: list[str] = []
    for name, msg in {**va_pins, **ch_pins}.items():
        if any(bad in msg for bad in FORBIDDEN_AXIOMS):
            disallowed_axioms.append(f"{name}: {msg}")

    ns_splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        ns = name.rsplit(".", 1)[0]
        pair = ns_splits.setdefault(ns, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        elif msg == "depends on axioms: [propext]":
            pair[1] += 1
    expected_splits_list = {k: list(v) for k, v in EXPECTED_NAMESPACE_AXIOMS.items()}
    axioms_ok = (
        va_rc == 0
        and ch_rc == 0
        and len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
        and len(ch_pins) == EXPECTED_CHALLENGE_PINS
        and len(disallowed_axioms) == 0
        and ns_splits == expected_splits_list
    )

    # 4. Golden vectors: live emit determinism + exact Python parity
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    exe = lean_dir / ".lake" / "build" / "bin" / (
        "emit_golden_vectors.exe" if os.name == "nt" else "emit_golden_vectors"
    )
    emit_cmd = (
        [str(exe), "--stdout"]
        if exe.is_file()
        else ["lake", "env", "lean", "--run", "EmitGoldenVectors.lean", "--stdout"]
    )
    pe = subprocess.run(emit_cmd, check=False, cwd=lean_dir, capture_output=True)
    emitted_bytes = pe.stdout.replace(b"\r\n", b"\n")
    emitted_sha = hashlib.sha256(emitted_bytes).hexdigest()
    disk_bytes = golden_path.read_bytes().replace(b"\r\n", b"\n")
    disk_sha = hashlib.sha256(disk_bytes).hexdigest()
    parity_res = run_parity(golden_path, receipt_path=None)
    golden_ok = (
        pe.returncode == 0
        and emitted_bytes == disk_bytes
        and parity_res["status"] == "PASS"
        and parity_res["total_vectors"] == EXPECTED_TOTAL_VECTORS
        and parity_res["passed_vectors"] == EXPECTED_TOTAL_VECTORS
        and parity_res["agreement_rate"] == 1.0
        and parity_res["pearson_r"] == 1.0
        and parity_res["max_abs_drift"] == 0.0
    )

    # 5. All 8 lowercase lean/neg/neg_*.lean must genuinely fail with rc=1
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    for nf in neg_files:
        rc_n, out_n = _run_lean_strict(lean_dir, f"neg/{nf.name}")
        low = out_n.lower()
        clean_refutation = (
            rc_n == 1
            and not any(m in low for m in BAD_NEG_ERROR_MARKERS)
            and (
                "proved that the proposition" in low
                or "evaluated to `false`" in low
                or "is false" in low
                or "declaration uses `sorry`" in low
                or "does not match generated message" in low
            )
        )
        neg_results.append({"file": nf.name, "rc": rc_n, "genuine_refutation": clean_refutation})
    neg_ok = len(neg_files) == EXPECTED_NEG_FILES and all(
        r["genuine_refutation"] for r in neg_results
    )

    # 6. Anti-Goodhart Dual-TCB + 8/8 hard-negative self-tests + disk receipt parity
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    tcb_self = run_hard_negative_self_tests()
    tcb_disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    tcb_disk_ok = False
    if tcb_disk_path.is_file():
        tcb_disk = json.loads(tcb_disk_path.read_text(encoding="utf-8"))
        tcb_disk_ok = (
            tcb_disk.get("strata_4_project_owned", {}).get("tier1_spec_loc")
            == tcb["strata_4_project_owned"]["tier1_spec_loc"]
            and tcb_disk.get("strata_4_project_owned", {}).get("total_project_owned_loc")
            == tcb["strata_4_project_owned"]["total_project_owned_loc"]
            and tcb_disk.get("stratum_5_vendored_canon", {}).get("full_repo_loc")
            == tcb["stratum_5_vendored_canon"]["full_repo_loc"]
        )
    tcb_ok = (
        bool(tcb["passed"])
        and bool(tcb_self["ok"])
        and tcb_self["passed_cases"] == 8
        and tcb_disk_ok
    )

    # 6b. Comparator & mirror 1:1 parity against lean/Challenge.lean and disk SHA-256
    comp_path = REPO_ROOT / "comparator.json"
    comp_mirror = REPO_ROOT / "comparator" / "timevault.json"
    comp_ok = False
    comp_hash = ""
    if (
        comp_path.is_file()
        and comp_mirror.is_file()
        and comp_path.read_bytes() == comp_mirror.read_bytes()
    ):
        comp = json.loads(comp_path.read_text(encoding="utf-8"))
        ch_txt = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
        ch_thms = re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", ch_txt)
        file_shas = comp.get("file_sha256") or {}
        files_match = bool(file_shas) and all(
            (REPO_ROOT / rel).is_file() and _sha256_lf(REPO_ROOT / rel) == h
            for rel, h in file_shas.items()
        )
        comp_hash = str(comp.get("comparator_hash", ""))
        comp_ok = (
            comp.get("theorem_names") == ch_thms
            and len(ch_thms) == EXPECTED_CHALLENGE_PINS
            and comp.get("lake_dir") == "lean"
            and files_match
        )

    # 6c. Red-team receipt check
    rt_path = REPO_ROOT / "artifacts" / "redteam_receipt.json"
    rt_ok = False
    if rt_path.is_file():
        rt = json.loads(rt_path.read_text(encoding="utf-8"))
        rt_ok = rt.get("status") == "PASS" and rt.get("passed_classes") == 4

    # 6d. Channel-1 Connectome read-only MV-RCU audit receipt check
    ch1_path = REPO_ROOT / "artifacts" / "channel1_mvrcu_audit.json"
    ch1_ok = False
    if ch1_path.is_file():
        ch1 = json.loads(ch1_path.read_text(encoding="utf-8"))
        ch1_ok = (
            ch1.get("ok") is True
            and ch1.get("read_only_enforced") is True
            and ch1.get("external_writes") == 0
            and ch1.get("gpu_vram_mib") == 0
            and ch1.get("mvrcu_cluster_bridge", {}).get("uaf_violations") == 0
            and ch1.get("mvrcu_cluster_bridge", {}).get("inv_violations") == 0
            and ch1.get("mvrcu_cluster_bridge", {}).get("ro_thread_gc_live") is True
        )

    # 7. Hygiene: LF, no root lean-toolchain, zero host-path leaks or forbidden labels
    root_tc_absent = not (REPO_ROOT / "lean-toolchain").exists()
    leaks: list[str] = []
    crlf_files: list[str] = []
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(REPO_ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if p.suffix in TEXT_EXTS:
            raw = p.read_bytes()
            if b"\r\n" in raw:
                crlf_files.append(rel.as_posix())
            txt = raw.decode("utf-8")
            if HOST_LEAK_RE.search(txt):
                leaks.append(f"host_path:{rel.as_posix()}")
            for lbl in FORBIDDEN_LABELS:
                if lbl in txt:
                    leaks.append(f"forbidden_label:{lbl}:{rel.as_posix()}")
    hygiene_ok = root_tc_absent and (len(crlf_files) == 0) and (len(leaks) == 0)

    overall_ok = (
        vendor_ok
        and lake_ok
        and axioms_ok
        and golden_ok
        and neg_ok
        and tcb_ok
        and comp_ok
        and rt_ok
        and ch1_ok
        and hygiene_ok
    )
    return {
        "schema_version": "timevaultcert.verify_all.v1",
        "paper_arxiv": "2611.41404",
        "ok": overall_ok,
        "strict": strict,
        "vendor_pin": {
            "ok": vendor_ok,
            "version": EXPECTED_CORE_VERSION,
            "sha256": vendor_sha,
            "bytes": len(vendor_raw),
        },
        "lean_verification": {
            "ok": lake_ok and axioms_ok,
            "lake_build_ok": lake_ok,
            "verify_axioms_rc": va_rc,
            "challenge_rc": ch_rc,
            "verify_axioms_pins": len(va_pins),
            "challenge_pins": len(ch_pins),
            "namespace_axiom_splits": dict(sorted(ns_splits.items())),
            "disallowed_axioms": disallowed_axioms,
        },
        "golden_vectors_parity": {
            "ok": golden_ok,
            "emitted_sha256": emitted_sha,
            "disk_sha256": disk_sha,
            "total_vectors": parity_res["total_vectors"],
            "passed_vectors": parity_res["passed_vectors"],
            "scalar_comparisons": parity_res["scalar_comparisons"],
            "agreement_rate": parity_res["agreement_rate"],
            "pearson_r": parity_res["pearson_r"],
            "max_abs_drift": parity_res["max_abs_drift"],
        },
        "negative_controls": {
            "ok": neg_ok,
            "total": len(neg_results),
            "passed": sum(1 for r in neg_results if r["genuine_refutation"]),
            "results": neg_results,
        },
        "dual_tcb": {
            "ok": tcb_ok,
            "disk_receipt_parity_ok": tcb_disk_ok,
            "anti_goodhart_vendor_excluded": tcb["anti_goodhart_vendor_excluded"],
            "tier1_spec_loc": tcb["strata_4_project_owned"]["tier1_spec_loc"],
            "project_owned_loc": tcb["strata_4_project_owned"]["total_project_owned_loc"],
            "tier1_percent": tcb["strata_4_project_owned"]["tier1_percent"],
            "vendored_canon_loc": tcb["stratum_5_vendored_canon"]["vendored_canon_loc"],
            "full_repo_loc": tcb["stratum_5_vendored_canon"]["full_repo_loc"],
            "self_test_passed": tcb_self["passed_cases"],
            "self_test_total": tcb_self["total_cases"],
        },
        "comparator": {
            "ok": comp_ok,
            "comparator_hash": comp_hash,
            "theorem_count": EXPECTED_CHALLENGE_PINS,
        },
        "redteam_suite": {
            "ok": rt_ok,
        },
        "channel1_audit": {
            "ok": ch1_ok,
        },
        "hygiene": {
            "ok": hygiene_ok,
            "root_lean_toolchain_absent": root_tc_absent,
            "crlf_files": crlf_files,
            "leaks": leaks,
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="TimevaultCert Deterministic Verifier")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--skip-lean-build", action="store_true")
    ap.add_argument(
        "--write",
        default=str(REPO_ROOT / "artifacts" / "verify_all_report.json"),
        help="Output path for deterministic JSON report",
    )
    ap.add_argument("--no-write", action="store_true")
    args = ap.parse_args(argv)

    t0 = time.monotonic()
    report = run_verification(strict=args.strict, skip_lean_build=args.skip_lean_build)
    text = json.dumps(report, indent=2) + "\n"
    if not args.no_write and args.write:
        Path(args.write).parent.mkdir(parents=True, exist_ok=True)
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    print(
        f"[verify_all] completed in {time.monotonic() - t0:.2f}s (ok={report['ok']})",
        file=sys.stderr,
    )
    return 0 if report["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
