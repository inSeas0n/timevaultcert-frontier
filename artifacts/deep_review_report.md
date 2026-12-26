# Deep Review Report: `TimevaultCert-Frontier` (`v1.0.0`, `arXiv:2611.41404`)

**Repository:** `timevaultcert-frontier` (`TimevaultCert`, `v1.0.0`)  
**Target Paper:** Constantin Pestka & Marcus Paradies (LMU Munich), *"Timevault: A B+-Tree with RCU-based Multi-Versioning"* (`arXiv:2611.41404`, 2026-11-30)  
**Shared Canon Dependency:** `ConstellationCore v1.8.0` (`lean/Vendor/ConstellationCoreSingle.lean`, DOI `10.5281/zenodo.25642332`, LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`)  
**Audit Posture:** Independent, blind, read-only verification (`0 B` GPU, `0` file mutations)

---

## Executive Verdict

**Verdict: PASS**

All formal soundness gates, axiom-ceiling invariants, Palomar comparator locks, negative controls, Lean-to-Python golden-vector parity checks, 4-class red-team suites, read-only Channel-1 telemetry audits, Anti-Goodhart Dual-TCB reconciliations, static type/lint/test suites, and attribution/hygiene invariants pass independently with **0 Blocking Findings**. Six minor **Non-Blocking Observations** (including a 1-theorem row swap between `P1` and `P5` in the `README.md` summary table, modeling-boundary transparency notes, and minor test/spec tightening opportunities) were documented and resolved where applicable below.

---

## Strengths

1. **Strict Pure-`Init` Soundness & Exhaustive Axiom Auditing (`lean/`):**
   - `lean/lakefile.toml` enforces `autoImplicit = false`, `relaxedAutoImplicit = false`, and `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]` across all project-owned libraries, scoping `autoImplicit = true` exclusively to `Vendor`. `lean/lean-toolchain` pins `leanprover/lean4:v4.37.0` with `lake_dir = "lean"`, zero root `lean-toolchain`, and `lean/lake-manifest.json` has `"packages": []` (`0` Mathlib).
   - Independent AST/regex scanning confirms **0** `sorry`, `sorryAx`, `admit`, `native_decide`, custom `axiom`, `opaque`, `partial`, `unsafe`, `Classical`, `Quot`, or `set_option` escapes across all `25` project-owned positive Lean modules.
   - All **156** discovered project-owned public theorems (zero missing, zero extra) are exhaustively pinned in `lean/VerifyAxioms.lean` (`76` zero-axiom `[]`, `80` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`) and re-verified directly under `lake env lean -D warningAsError=true -D warn.sorry=true` (`rc = 0`).
   - `lean/Challenge.lean` mirrors **45** anonymous `example`s in exact 1:1 order with **45** `#guard_msgs` axiom pins (`25 []`, `20 [propext]`) and `comparator.json` `theorem_names`, locked identically in `comparator/timevault.json` across all `29` non-`neg` Lean/Lake files (`comparator_hash = 9165eff8e6664f3b97f4af5b6851ac3ffc19c094a49cf80b72a5e33c4f9f5b2b`, zero SHA-256 mismatches).

2. **Substantive Operational & Algebraic Mechanization of `arXiv:2611.41404`:**
   - **Pillar 3 MV-RCU Transition System (`lean/TimevaultCert/Proofs/MvRcuAndSafeGc.lean`):** Models `writeCommit`, `tryQuiesce`, `addLegalBlocker` (`b >= TSA_k`), and `dropBlocker` over `ConstellationCore.Protocol.TransSys`, proving inductive preservation (`InvMvRcu`), `EpochMono` and multi-step anti-rollback across `(TC, TP_i, TVis_i, min_j TSA_j, TGC_i)`, and Theorem 4 (`theo_safe_gc` + `theo_safe_gc_no_uaf_and_blockers`: `TGC_k <= TSA_i <= TVis_i <= TP_i <= TC` with zero cross-thread UAF). Under a cross-thread legal blocker `b >= TSA_k`, `min_j TSA_j` and `TGC_i` remain globally monotone while per-thread `mvRcu_tsa_step_mono` explicitly carries the sharp hypothesis `∀ b ∈ s.blockers, s.tsa j <= b`.
   - **Pillar 1 CoW WLS, `MemLayout`, & Exact `RatQ` Split-Decay Series (`lean/TimevaultCert/Proofs/StlAndCowLocking.lean`, `lean/TimevaultCert/Core.lean`):** Constructively proves `overlapping_pws_share_cow_lock` across all four installation/replacement overlap cases under the paper's installation-point exception, proves the Fig. `lost_write_conflict` separation (`w1_lost_write_conflict_cow_vs_noncow`), certifies `ConstellationCore.MemLayout` page alignment/disjointness/no-overflow bounds (`tvNodePageLayoutSafe_sound`), proves `r_max < h`, and proves the exact telescoping `RatQ` identity `(1 - 2/b) * s(h) == alpha * (1 - (2/b)^h)` and strict bound `s(h) < alpha / (1 - 2/b)` for all `alpha > 0`, `b > 2`, and `h : Nat`.
   - **Pillar 2 & Pillar 4 Inductive Proofs (`lean/TimevaultCert/Proofs/GlobalTsoAndPaths.lean`, `lean/TimevaultCert/Proofs/TimeTravelAndBarriers.lean`):** Mechanizes arbitrary-length `W_Above` path-segment chaining (`lemma_equiv_read_paths_chain`), pointwise and log-level disjoint-write commutativity without `funext` (`lemma_w_non_conflict`), structural-induction exactness of `rcuTimeTravelLoad` (`rcuTimeTravelLoad_exact`, `theo_tt`), atomic & wait-free regular (`T_tt = TVis_i`) range snapshots (`theo_atomicity`, `regular_range_query_wait_free`), and fail-closed 3-way outward bound gating (`tvOutwardLeGate_sound` catching the `48/775` float64 split-decay ceiling mirage `W8`).

3. **Active, Verified `ConstellationCore v1.8.0` Reuse & Clean Tier-1 Isolation:**
   - `lean/Vendor/ConstellationCoreSingle.lean` matches the pinned SHA-256 (`6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`), byte size (`285,720` B), raw line count (`6,392`), and LF discipline with zero modifications.
   - Actively consumes `7 / 13` canon pillars (`Protocol`, `MemLayout`, `RatQ`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `76` distinct canon symbols referenced across project-owned modules, including transitive `ByteSec.noOverflowWindow`).
   - `lean/TimevaultCert/Spec/SecuritySpec.lean` imports strictly `Vendor.ConstellationCoreSingle` (zero Tier-2 project imports), uses zero `ite`/`match` inside `Prop`, spans `39` stripped LOC (`0.7605% <= 5.00%` of `5,128` project-owned LOC), and has **0 orphaned predicates** (all `11 / 11` normative `Prop` definitions are discharged in `Proofs/` or `Core.lean` and mirrored in `lean/Challenge.lean`).

4. **Bit-for-Bit Cross-Language Parity, Genuine Negative Controls, Read-Only Channel-1 & Zero-Delta Dual-TCB:**
   - All `8 / 8` lowercase negative controls (`lean/neg/neg_01..08_*.lean`) fail with `rc = 1` via genuine Lean kernel refutation (`Tactic decide proved that the proposition ... is false`), with zero syntax, import, or elaboration errors.
   - `python/timevault_engine.py` uses strictly Python stdlib imports (`__future__`, `dataclasses`, `fractions`, `math`, `typing`). Live Lean golden-vector emission matches `artifacts/golden_vectors.json` and `artifacts/golden_vectors.json.sha256` bit-for-bit (`4a3f3cea543362afd41605cf6cfff7ccea6a8927c9a60a83d3ed8f21a67218f5`), and live parity evaluation matches `artifacts/parity_receipt.json` identically (`128 / 128` vectors across `8` balanced families, `868` scalar comparisons, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`).
   - Live `scripts/trust_audit.py` + `8 / 8` hard-negative self-tests match `artifacts/trust_boundary_report.json` identically and reconcile with **0-LOC delta** against `artifacts/rc_trust_boundary_receipt.json` (`36` files, `8,213` Lean LOC, `2,084` Python LOC, `10,297` total LOC, `0` `sorry`, `beta_audit = 0.0%`).
   - `scripts/channel1_connectome_mvrcu_audit.py` enforces read-only isolation (`TemporaryDirectory` copy, SQLite URI `?mode=ro`, pre/post `stat` invariance checks, deterministic CI fallback), and `artifacts/channel1_mvrcu_audit.json` records `live_readonly` replay (`76` events = `75` live EV rows + `1` reflex key, `80` `TryQuiesce()` calls, `2` pinned blockers `[20, 39]`, `3 / 3` exact atomic range queries, `0` invariant/UAF violations, `0` external writes, `0 B` GPU).
   - Full repository hygiene passes with zero UTF-8 BOMs, zero CRLF files, zero host-path or username leaks, `0 forbidden identity/affiliation labels`, GFM-safe Markdown throughout, and consistent attribution/licensing metadata across `README.md`, `llms.txt`, `docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `formalization.yaml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `SECURITY.md`, and `assets/hero-{light,dark}.svg`.

---

## Blocking Findings

**0** blocking findings.

---

## Non-Blocking Observations

1. **Minor 1-Theorem Row Swap in `README.md` Five-Pillar Table (`P1` vs `P5`):** Corrected post-review (`P1` updated from `14 (7/7)` to `15 (8/7)`; `P5` updated from `52 (48/4)` to `51 (47/4)`, preserving the exact `156 = 76 [] + 80 [propext]` grand total).
2. **Explicit Abstraction Boundary for Hardware Memory-Model & Lock-Table Steps:** Seven hardware/runtime interface theorems (`lemma_w_newest_nodes`, `lemma_atomic_mod`, `theorem_rw_r_age`, `lemma_tvisi`, `coro_version_chain`, `theo_kv_monotonic`, `theo_barrier`) discharge their Tier-1 specs from structured precondition records matching the C++11/LLVM acquire-release / CoRR boundary assumed in `arXiv:2611.41404`.
3. **Unused Helper Declarations in Tier-2 Modules:** `CowLockTrace.nonAbortedHasAllWls`, `allSkippedAbove`, `tvFrac`, and `tvTwo` are benign unused helpers left available for future extensions.
4. **Optional Strengthening of `B02`, `tvAllBugSlots`, and `RT3` Auxiliary Checks:** `b02CleanSafe` and `tvAllBugSlots` are complemented by `b02BuggySafe`, `neg_02`, `w2_premature_unlock_breaks_retention`, and `tv_all_eight_bugs_disproved` / `tv_all_eight_nonvacuous_separated`.
5. **CI `ty check` Scope Alignment:** Resolved post-review by updating `.github/workflows/ci.yml` to run full-repo `ty check` (covering `python/`, `scripts/`, and `tests/`).
6. **Pre-Seal Git State:** Uninitialized local commit history on `main`, sealed after prepublish and Pass-1/Pass-2 audit gates.

---

## Verification Checklist Table

| Audit Dimension | Independent Check & Measured Evidence | Status |
| :--- | :--- | :---: |
| **Lean Toolchain & Lake Hygiene** | `lean/lean-toolchain` = `leanprover/lean4:v4.37.0`, `lake_dir = "lean"`, `0` root `lean-toolchain`, `0` Mathlib (`packages = []`), `autoImplicit = false` on owned libs (`true` on `Vendor` only), `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]` | **PASS** |
| **Zero Holes & Axiom Ceiling** | `0` `sorry`/`sorryAx`/`admit`/`native_decide`/`Classical.choice`/`Quot.sound`; `156 / 156` project public theorems audited in `lean/VerifyAxioms.lean` (`76 []`, `80 [propext]`, `rc = 0`, `0` missing, `0` extra) | **PASS** |
| **Palomar `Challenge.lean` & Comparator** | `45` anonymous `example`s in exact 1:1 order with `45` `#guard_msgs` pins (`25 []`, `20 [propext]`, `rc = 0`); `comparator.json == comparator/timevault.json`; `29 / 29` exact LF `file_sha256`; `comparator_hash` verified | **PASS** |
| **Negative Controls (`lean/neg/`)** | `8 / 8` lowercase `lean/neg/neg_01..08_*.lean` fail with `rc = 1` via genuine Lean `decide` refutation (`0` syntax/import/type errors) | **PASS** |
| **Tier-1 Declarative Spec & Orphans** | `lean/TimevaultCert/Spec/SecuritySpec.lean`: `39` LOC (`0.7605% <= 5.00%`), imports strictly `Vendor.ConstellationCoreSingle`, `0` `ite`/`match`, `11 / 11` predicates discharged (`0` orphaned) | **PASS** |
| **`ConstellationCore v1.8.0` Pin & Reuse** | `lean/Vendor/ConstellationCoreSingle.lean`: exact LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720` B, `6,392` raw lines (`5,169` code LOC), `7 / 13` pillars actively consumed (`0` duplicate candidates) | **PASS** |
| **Mathematical Fidelity (`arXiv:2611.41404`)** | Lemmas 1–6, Theorems 1–8, CoW WLS & `Fig. lost_write_conflict`, `MemLayout`, STL `r_max < h` & `s(h) < alpha / (1 - 2/b)`, `TransSys` MV-RCU `EpochMono` & Safe GC, QSBR singleton, `RCUTimeTravelLoad`, wait-free ranges (`T_tt = TVis_i`), WW/RR/RW/WR mono, barriers, `tvOutwardLeGate_sound`, `8 / 8` `BugCert` | **PASS** |
| **Python Engine & Golden Parity** | `python/timevault_engine.py` stdlib-only; live Lean emit SHA-256 = disk `artifacts/golden_vectors.json` & `.sha256`; live parity == `artifacts/parity_receipt.json` (`128 / 128`, `868` checks, `agreement = 1.0`, `r = 1.0`, `0.0` drift) | **PASS** |
| **Red-Team Suite (`RT1`–`RT4`)** | Live `run_redteam` == `artifacts/redteam_receipt.json` (`4 / 4` PASS, `500` CoW trials `0` missed vs `455` non-CoW lost writes, `4,000` MV-RCU steps `0` inv/rollback/UAF + `35` illegal blockers rejected, `400 / 400` exact ranges, `8 / 8` `B01`–`B08` + live `math.nextafter` `UNRESOLVED_NUMERICAL`) | **PASS** |
| **Channel-1 Connectome Audit** | Strictly read-only (`TemporaryDirectory` + `?mode=ro` + `stat` checks, `0` external writes, `0 B` GPU); `artifacts/channel1_mvrcu_audit.json` (`live_readonly`, `76` events, `80` quiesces, `3 / 3` exact ranges, `0` UAF, `ro_thread_gc_live = true`); CI fallback verified via pytest | **PASS** |
| **Anti-Goodhart Dual-TCB & `rc` Parity** | Live `scripts/trust_audit.py` + `8 / 8` self-tests == `artifacts/trust_boundary_report.json` (`39 / 5,128` = `0.7605%` ex-vendor; `5,169` vendor excluded; `10,297` full-repo = `0.3788%`); exact `0`-LOC delta vs `artifacts/rc_trust_boundary_receipt.json` (`36` files, `8,213` Lean, `2,084` Python) | **PASS** |
| **Automated Verifiers & Static Quality** | `scripts/verify_all.py --strict --skip-lean-build` (`ok = true`, `rc = 0`); `pytest tests/ -v -p no:cacheprovider` (`12 / 12 PASSED`); `ruff check --no-cache` (`0` errors); `ty check` (`0` errors) | **PASS** |
| **Metadata, Attribution & Hygiene** | UTF-8 (0 BOM), LF (`0` CRLF), `0` host-path/username leaks, `0 forbidden identity/affiliation labels`, GFM-safe docs, matching SVGs, complete attribution (Jordan D. Endres, ORCID `0009-0007-1081-324X`, Gemini 4 Neon (XHigh)), full non-affiliation disclaimer, MIT / CC0-1.0 / CC-BY-4.0 licenses | **PASS** |
