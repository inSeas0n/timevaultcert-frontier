# TimevaultCert Trusted Computing Base (Anti-Goodhart Dual-TCB)

This document audits the exact Trusted Computing Base (TCB) of `timevaultcert-frontier` (`TimevaultCert`, `arXiv:2611.41404`), reconciling `scripts/trust_audit.py` against Connectome `rc trust-audit boundary --exclude-dir neg` (`0`-LOC delta across all `36` source files, `0 sorry`, `beta_audit = 0.0%`).

---

## 1. Anti-Goodhart Dual-TCB Summary

Under our **Anti-Goodhart Dual-TCB** rule, vendored shared libraries (`lean/Vendor/ConstellationCoreSingle.lean`, `ConstellationCore v1.8.0`, DOI [`10.5281/zenodo.25642332`](https://doi.org/10.5281/zenodo.25642332), LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720` B, `6,392` raw lines / `5,169` stripped code LOC) are **strictly excluded** from the project-owned Tier-1 denominator so vendored code can never artificially dilute the human-audited specification budget (`<= 5.00%`). Theorem `tv10_dual_tcb_dominance` in `Proofs/CompositionalSafety.lean` machine-checks that ex-vendor `<= 5.00%` strictly dominates full-repo `<= 5.00%`, and `tv10_anti_goodhart_gaming_detected` refutes the inclusive-only metric on a concrete `6,392`-line gaming witness.

### 4-Strata Project-Owned Accounting (Normative Tier-1 Budget)

| Stratum | Scope | Files | Stripped Code LOC | Share of Project LOC |
| :---: | :--- | :---: | :---: | :---: |
| **Stratum 1** | **Tier-1 Normative Spec** (`lean/TimevaultCert/Spec/SecuritySpec.lean`) | `1` | **`39`** | **`0.7605%`** (`<= 5.00%`) |
| **Stratum 2** | **Tier-2 Models & Pillar Specs** (`Core.lean` + 5 `Spec/*.lean`) | `6` | `834` | `16.2637%` |
| **Stratum 3** | **Disjoint Lean Proofs, BugCerts & Harnesses** (`Proofs/*.lean`, `BugInjection/*.lean`, `TimevaultCert.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `EmitGoldenVectors.lean`) | `18` | `2,171` | `42.3362%` |
| **Stratum 4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | `10` | `2,084` | `40.6396%` |
| **Total (Project)** | **4-Strata Project-Owned Total** | **`35`** | **`5,128`** | **`100.0000%`** |

### 5-Strata Full-Repository Sum & `rc trust-audit boundary` Reconciliation

| Accounting View | Stripped Code LOC | Formula / Reconciliation |
| :--- | :---: | :--- |
| **Stratum 5 (Vendored Canon, Excluded)** | `5,169` | `lean/Vendor/ConstellationCoreSingle.lean` (`v1.8.0`, `PIN_VERIFIED`, `30` canon refs across `7/13` pillars, `0` duplicates) |
| **5-Strata Full-Repo Total** | **`10,297`** | `5,128 + 5,169 = 10,297` (full-repo Tier-1 ratio `39 / 10,297 = 0.3788%`) |
| **`rc trust-audit boundary` (`machine_verified_loc`)** | `8,213` | `39 + 834 + 2,171 + 5,169 = 8,213` across `26` positive Lean files (`0 sorry`, `0` boundary items) |
| **`rc trust-audit boundary` (`safe_host_loc`)** | `2,084` | Exact match across `10` Python files (`0` `eval`/`exec`/`shell=True`/`os.system` calls) |
| **LOC Delta (`scripts/trust_audit.py` vs. `rc`)** | **`0`** | `files_scanned = 36`, `total_loc = 10,297`, `beta_audit = 0.0%`, verdict `PASS_BOUNDARY_WITHIN_BUDGET` |

---

## 2. Transitive Tier-1 Import Closure

`lean/TimevaultCert/Spec/SecuritySpec.lean` imports **strictly** `Vendor.ConstellationCoreSingle` and zero project-owned Tier-2 modules. Consequently, the **transitive project-owned Tier-1 import closure** equals `SecuritySpec.lean` alone: **`39` LOC (`0.7605%`)**.

All 11 normative `Prop` definitions in `SecuritySpec.lean` (`CowNewestNodeSpec`, `AtomicSubtreeInstallSpec`, `WriteConflictSerialSpec`, `StlSplitDecayCeilingSpec`, `EquivReadPathSpec`, `GlobalTsoAndRmwSpec`, `MvRcuVisibilityAndSafeGcSpec`, `TimeTravelExactnessSpec`, `KvMonoAndBarrierSpec`, `OutwardBoundGateSpec`, and `DualTcbDominanceSpec`) contain zero `ite` branches inside `Prop`, never call Tier-2 solver implementations in hypotheses, and have **0 orphaned predicates** (every predicate is discharged by universal theorems in `Proofs/` / `Core.lean` and mirrored in `lean/Challenge.lean`).

---

## 3. Hard-Negative Scanner Self-Tests (`8 / 8 PASS`)

`scripts/trust_audit.py` combines a primed-identifier / nested-comment / char-literal-aware Lean scanner with an AST + zero-exemption Python `tokenize` scanner and verifies all 8 hard-negative cases on every run (`--self-test`):

1. `anti_goodhart_vendor_excluded`: 600-LOC vendored canon cannot dilute a `20%` project-owned Tier-1 breach below `5%`.
2. `reject_lean_sorry_after_string_double_dash`: catches `sorry` on the same line after `"--"` inside a string literal.
3. `reject_lean_sorry_after_quote_char_literal`: catches `sorry` following an escaped quote character literal `'\"'`.
4. `reject_lean_hole_after_primed_ident`: primed identifier `s'` does not falsely open a character literal to mask `sorry`.
5. `reject_lean_native_decide_after_nested_comment`: catches `native_decide` after nested `/- ... /- ... -/ -/` block comments.
6. `reject_python_eval_after_string_literal`: catches `eval(...)` following a benign string containing `"eval(1)"`.
7. `reject_python_shell_true_and_os_system`: catches both `subprocess.run(..., shell=True)` and `os.system(...)` via tokenize + AST.
8. `accept_benign_python_string_literal`: confirms benign strings mentioning `eval()` or `os.system()` produce zero false positives.
