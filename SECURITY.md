# Security Policy

## Scope & Defensive-Only Verification Posture

`TimevaultCert` (`timevaultcert-frontier`) is a defensive-only formal verification and cross-language parity repository certifying Constantin Pestka and Marcus Paradies's Timevault B+-tree concurrency control and Multi-Version RCU design (`arXiv:2611.41404`) in Pure-`Init` Lean `4.37.0` paired with a stdlib-only exact-rational Python reference engine.

- **Fail-closed numerical gate:** The outward rational bound gate (`tvOutwardLeGate` / `outward_le_gate` with `math.nextafter` IEEE-754 outward enclosures) rejects floating-point STL split-decay ceiling rounding mirages by returning `UNRESOLVED_NUMERICAL`.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_mvrcu_audit.py` operates strictly read-only (`?mode=ro` over a temporary copy of local Connectome SQLite/JSON telemetry or deterministic CI fallback, `0` mutations to external state, `0 B` GPU) and emits path-redacted receipts.
- **Zero external network calls:** All Lean proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit or DoS payloads).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `TimevaultCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
