# TimevaultCert Technical Report: Pure-`Init` Lean `4.37.0` Formal Verification of Timevault B+-Tree and Multi-Version RCU (`arXiv:2611.41404`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))  
**AI Verification Assistance:** Gemini 4 Neon (XHigh) — all Lean `4.37.0` proofs, negative controls, `BugCert` disproofs, golden-vector parity checks, and multi-kernel replays are machine-verified.  
**Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Constantin Pestka, Marcus Paradies, LMU Munich, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Executive Summary & Formal Scope

`TimevaultCert` (`timevaultcert-frontier`, `v1.0.0`) provides a Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly `<= {propext}`, `autoImplicit = false` on all project-owned libraries) formal verification and stdlib-only Python exact-rational / outward-interval reference engine for **Constantin Pestka and Marcus Paradies (2026)**, *"Timevault: A B+-Tree with RCU-based Multi-Versioning"* (`arXiv:2611.41404`, LMU Munich).

Building verbatim on **`ConstellationCore v1.8.0`** (Endres, 2026; DOI [`10.5281/zenodo.25642332`](https://doi.org/10.5281/zenodo.25642332), LF SHA-256 `6c03d106dc17f9a59e4173aea73acaeedc53fd0a3c4b6d0042de9156b7b7d0b9`, `285,720` B, `6,392` raw lines / `5,169` stripped code LOC) across **`7 / 13` canon pillars** (`Protocol`, `MemLayout`, `RatQ`, `CertComb`, `WireJson`, `PairwiseWitness`, `BugCert`; `30` canon references, `0` duplicate candidates, `PIN_VERIFIED`), the proof tower spans **26 positive Lean modules** (`25` project-owned + `1` vendored, `86 / 86` Lake jobs) and certifies:

- **156 audited project-owned public theorems** (`76` zero-axiom `[]`, `80` `[propext]`, `0` `Classical.choice`, `0` `Quot.sound`) in [`lean/VerifyAxioms.lean`](../lean/VerifyAxioms.lean).
- **45 anonymous Palomar headline restatements** and **45 `#guard_msgs` axiom pins** (`25 []`, `20 [propext]`) in [`lean/Challenge.lean`](../lean/Challenge.lean), locked 1:1 in [`comparator.json`](../comparator.json) and [`comparator/timevault.json`](../comparator/timevault.json).
- **8 / 8 `BugCert` disproofs** (`B01`–`B08`) and **8 / 8 lowercase failing negative controls** (`lean/neg/neg_01..08_*.lean`, each failing via genuine kernel refutation `rc = 1`).
- **128 / 128 balanced Lean-emitted golden vectors** (`8` families × `16`, `868` exact scalar comparisons) matching stdlib-only [`python/timevault_engine.py`](../python/timevault_engine.py) with `agreement_rate = 1.0`, `pearson_r = 1.0`, and `max_abs_drift = 0.0`.
- **Anti-Goodhart Dual-TCB boundary** of **`0.7605%`** (`39` Tier-1 LOC / `5,128` project-owned LOC, strictly excluding `5,169` LOC vendored canon; `10,297` full-repo LOC, `0`-LOC delta vs. `rc trust-audit boundary`).

---

## 2. Five-Pillar Mathematical Formalization

### 2.1 Pillar 1 — Expanded CoW Write Lock Set, `MemLayout`, Lemmas 1–3 & STL Split-Decay Series

High-performance main-memory indexes frequently combine optimistic read paths with write-side synchronization, including Optimistic Lock Coupling (OLC) and Read-Optimized Write EXclusion (ROWEX) for ART (Leis et al., 2016), Height Optimized Tries (HOT; Binna et al., 2018), and Wormhole (Wu et al., 2019). Pestka and Paradies (2026) introduce a fully Read-Copy-Update (RCU) B+-tree using an expanded Copy-on-Write Write Lock Set (CoW WLS) and Speculative Traversal Locking (STL). In [`Proofs/StlAndCowLocking.lean`](../lean/TimevaultCert/Proofs/StlAndCowLocking.lean):

- **`lemma_w_newest_nodes` (Lemma 1):** Discharges Tier-1 `CowNewestNodeSpec`. Because STL locks all child pointers in every node of the path replacement set and never unlocks replaced nodes upon successful commit, any non-aborted write observes only the newest version of every node in its path write set.
- **`lemma_atomic_mod` (Lemma 2):** Discharges Tier-1 `AtomicSubtreeInstallSpec`. Private subtree assembly is unreachable prior to the release-ordered `rcu_store` at the installation point, making all modifications of a write atomically visible at the single `rcu_store` linearization point.
- **`overlapping_pws_share_cow_lock` & `lemma_w_conflict_serial` (Lemma 3):** Discharges Tier-1 `WriteConflictSerialSpec`. Under the verbatim installation-point exception (two writes sharing only their common installation node with distinct installation slots do not overlap), any two writes with overlapping path write sets constructively share a concrete lock `(n, s)` in their expanded CoW WLS and strictly serialize.
- **`tvNodePageLayoutSafe_sound` (`ConstellationCore.MemLayout`):** Certifies power-of-two alignment, header/slot span disjointness (`spansDisjoint`), slot-stride divisibility (`blockDivisible_reconstruct`), and overflow-free page containment (`ByteSec.noOverflowWindow`) for Timevault's custom page allocator.
- **`stl_retry_ceiling_lt_height`, `stl_split_decay_closed_form`, `stl_split_decay_ceiling_spec` & `stl_split_decay_lt_ceiling_div`:** Proves the speculative retry ceiling `r_max < h` (`1 <= reqLocks <= h`), the exact telescoping `RatQ` identity `(1 - 2/b) * s(h) == alpha * (1 - (2/b)^h)`, and the strict asymptotic bound `s(h) < alpha / (1 - 2/b)` for all leaf split rates `alpha > 0`, branching factors `b > 2`, and tree heights `h : Nat`, discharging `StlSplitDecayCeilingSpec`.
- **Sharpness Witnesses (`W1`, `W2`):** `w1_lost_write_conflict_cow_vs_noncow` formalizes the lost-write conflict example of Pestka and Paradies (2026) where a double-pointer split `W1` replacing internal node `I` and a simple write `W2` installing leaf `L2'` into `I` have disjoint traditional non-CoW WLSs yet overlap on `(I, slot2)` under Timevault's expanded CoW WLS; `w2_premature_unlock_breaks_retention` captures the Lemma 1 breach when replaced-node locks are prematurely released on commit.

### 2.2 Pillar 2 — Equivalent Read Paths, Commutativity, Global TSO & RMW Read Age (Lemmas 4–5, Theorems 1–2)

Whereas Sequential Consistency (Lamport, 1979) requires a single global order over both loads and stores, Total Store Order (TSO; formalized operationally for x86 multiprocessors by Sewell et al., 2010) orders all stores globally while permitting stale reads. Pestka and Paradies (2026) adopt Global TSO as Timevault's index consistency criterion. In [`Proofs/GlobalTsoAndPaths.lean`](../lean/TimevaultCert/Proofs/GlobalTsoAndPaths.lean):

- **`lemma_equiv_read_paths` & `lemma_equiv_read_paths_chain` (Lemma 4):** Discharges Tier-1 `EquivReadPathSpec`. Any concurrent `W_Above` split replacing `I_WA -> LS -> NS` leaves the child pointer to `NS` untouched, and structural induction over an arbitrary finite chain of concurrent `W_Above` segments proves that every observable combination of old/new segments routes traversal to the identical installation node `I_cur`.
- **`kv_disjoint_writes_commute` & `lemma_w_non_conflict` (Lemma 5):** Proves pointwise key-value tree commutativity for disjoint writes and inductive commutation across arbitrary lists of non-conflicting writes.
- **`theorem_tso` (Theorem 1):** Proves that assigning global timestamps via atomic `TC` increment strictly inside each write's lock critical section (`acqTick < ts < relTick`) aligns lock serialization order with timestamp order (`rel1 < acq2 -> ts1 < ts2`), yielding a legal Global TSO across conflicting and commuting writes.
- **`theorem_rw_r_age` & `global_tso_and_rmw_spec` (Theorem 2):** Discharges Tier-1 `GlobalTsoAndRmwSpec`, proving every read-modify-write operation at `T_RW > 0` reads at exact timestamp `T_RW - 1`.
- **Sharpness Witness (`W3`):** `w3_pre_lock_tc_inverts_tso` exhibits a pre-lock `TC` increment where `W1` (`ts = 1`) installs after `W2` (`ts = 2`), leaving physical value `100 != 200` and inverting Global TSO.

### 2.3 Pillar 3 — Multi-Version RCU `TransSys`, `EpochMono`, Visibility & Safe GC (Lemma 6, Theorems 3–4)

User-level Read-Copy-Update implementations commonly employ Quiescent-State-Based Reclamation (QSBR) for lock-free deferred reclamation (Desnoyers et al., 2012), while multi-version synchronization frameworks such as MV-RLU maintain internal versions for concurrency control (Kim et al., 2019). Pestka and Paradies (2026) extend QSBR-RCU to Multi-Version RCU (MV-RCU) via four per-thread timestamp arrays (`TP`, `TVis`, `TSA`, `TGC`) and user-registered garbage-collection blockers (`TGCB`). In [`Proofs/MvRcuAndSafeGc.lean`](../lean/TimevaultCert/Proofs/MvRcuAndSafeGc.lean):

- **`mvRcu_inv_preserved` & `mvRcu_inv_reachable` (`ConstellationCore.Protocol.TransSys`):** Models `writeCommit`, `tryQuiesce`, `addLegalBlocker` (`b >= TSA_k`), and `dropBlocker` as a `TransSys` and proves via `inv_holds_all_reachable` that every reachable state preserves `TP_i <= TC`, `TVis_i <= min_j TP_j`, `TSA_i <= min_j TVis_j`, `TGC_i <= min_j TSA_j`, and `min_j TSA_j <= b` for all `b in TGCB`.
- **`mvRcu_*_epochMono`, `mvRcu_tsa_step_mono` & `mvRcu_no_epoch_rollback`:** Proves `ConstellationCore.Protocol.EpochMono` and multi-step anti-rollback for `TC`, `TP_i`, `TVis_i`, the global GC watermark `min_j TSA_j`, and `TGC_i` under arbitrary legal blockers `b >= TSA_k`, plus per-thread `TSA_i` step monotonicity when active blockers satisfy `b >= TSA_j`.
- **`lemma_tvisi` (Lemma 6) & `coro_version_chain` (Theorem 3):** Formalizes acquire-release publish-acknowledge visibility (`T_W <= TVis_i`) and proves direct traversal observes either the exact newest version at `TVis_i` or a version with timestamp `> TVis_i`.
- **`qsbr_only_window_singleton`:** Proves that in QSBR-only mode (`TSA_i = TVis_i`), the legal time-travel window `[TSA_i, TVis_i]` collapses to the singleton `{TVis_i}`.
- **`theo_safe_gc` & `theo_safe_gc_no_uaf_and_blockers` (Theorem 4):** Discharges Tier-1 `MvRcuVisibilityAndSafeGcSpec`, establishing both the 5-timestamp chain `TGC_i <= TSA_i <= TVis_i <= TP_i <= TC` and cross-thread Safe GC `TGC_k <= TSA_i <= TVis_i` for all threads `(i, k)`, ruling out use-after-free on both direct pointers and version chains.
- **Sharpness Witnesses (`W4`, `W5`, `W7`):** `w4_qsbr_tgc_as_tsa_uaf` proves QSBR-only `TGC_i` used as `TSA_i` enables version-chain UAF; `w5_illegal_blocker_breaks_mono` proves an illegal blocker `b < TSA_k` rolls back `TSA`; `w7_twl_stalls_readonly_gc` proves setting `TP_i := TWL_i` instead of `TC_i` stalls GC at `0` when any thread is read-only.

### 2.4 Pillar 4 — Time-Travel Loads, Atomic Ranges, Single-Key Monotonicity & Barriers (Theorems 5–8)

In [`Proofs/TimeTravelAndBarriers.lean`](../lean/TimevaultCert/Proofs/TimeTravelAndBarriers.lean):

- **`rcuTimeTravelLoad_exact` & `theo_tt` (Theorem 5):** Discharges Tier-1 `TimeTravelExactnessSpec`. Structural induction over strictly descending version chains proves that `RCUTimeTravelLoad` (skipping versions with `ts > T_tt` and returning the first entry with `ts <= T_tt`) returns the unique newest version `<= T_tt` for any legal `T_tt in [TSA_i, TVis_i]`.
- **`theo_atomicity` & `regular_range_query_wait_free` (Theorem 6):** Proves every key in a range query evaluated at a common `T_tt in [TSA_i, TVis_i]` returns its exact snapshot at `T_tt`, and because `TSA_i <= TVis_i` always holds, regular non-time-travel range queries at `T_tt = TVis_i` are wait-free with zero retries.
- **`theo_kv_monotonic` (Theorem 7) & `theo_barrier` (Theorem 8):** Discharges Tier-1 `KvMonoAndBarrierSpec`, proving single-key program-order monotonicity `T1 <= T2` across all four cases (`WW`, `RR`, `RW`, `WR`) and proving every non-time-travel read after a barrier at `T_B` executes at `T_R >= T_B`.
- **`tvOutwardLeGate_sound` & Sharpness Witnesses (`W6`, `W8`):** Discharges Tier-1 `OutwardBoundGateSpec`. `w6_out_of_window_tt_torn_read` demonstrates a torn range snapshot when `T_tt = 8 > TVis_i = 5`; `w8_float64_split_decay_mirage_caught` constructs an IEEE-754 float64 rounding mirage around exact STL split-decay ceiling `48/775` and certifies that `tvOutwardLeGate` fails closed as `UNRESOLVED_NUMERICAL`.

### 2.5 Pillar 5 — Compositional Safety, Anti-Goodhart Dual-TCB & `8/8` `BugCert` Disproofs

[`Proofs/CompositionalSafety.lean`](../lean/TimevaultCert/Proofs/CompositionalSafety.lean) and [`BugInjection/All.lean`](../lean/TimevaultCert/BugInjection/All.lean) discharge `DualTcbDominanceSpec` (`tv10_dual_tcb_dominance`), prove Anti-Goodhart gaming detection (`tv10_anti_goodhart_gaming_detected`), certify `ConstellationCore.CertComb` multi-constraint checkers, prove strict pairwise separation of `W1`–`W8` via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`, certify `ConstellationCore.WireJson` LF hygiene, and prove all `8 / 8` `BugCert` disproofs (`B01`–`B08`) plus non-vacuous clean-vs-buggy separation.

---

## 3. Empirical Parity, Red-Team & Read-Only Channel-1 Verification

1. **Exact Golden-Vector Parity (`artifacts/parity_receipt.json`):** `128 / 128` vectors across `8` balanced families (`868` exact scalar comparisons) achieve `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, and `sha256_sidecar_ok = true`.
2. **4-Class Red-Team Suite (`artifacts/redteam_receipt.json`):**
   - `RT1`: `500` randomized double-pointer split vs. simple-write trials (`0` CoW WLS missed conflicts vs. `455` non-CoW lost writes exposed), `200 / 200` STL retry/split-decay checks, and `MemLayout` boundary validation.
   - `RT2`: `80` multi-thread traces (`N = 2..8`, `4,000` MV-RCU transitions) with `0` invariant violations, `0` watermark rollbacks, `0` cross-thread UAF breaches, and `35` illegal GC blockers rejected.
   - `RT3`: `400 / 400` exact multi-key time-travel and wait-free regular range snapshots, `0` barrier violations, and `0` single-key monotonicity violations.
   - `RT4`: `8 / 8` `BugCert` witnesses (`B01`–`B08`) verified alongside live `math.nextafter` outward float64 enclosure catching the `48/775` split-decay ceiling mirage as `UNRESOLVED_NUMERICAL`.
3. **Strictly Read-Only Channel-1 Connectome Audit (`artifacts/channel1_mvrcu_audit.json`):** Executed read-only (`?mode=ro` over a temporary copy of local Connectome SQLite/JSON telemetry, `0` external writes, `0 B` GPU) across `75` live `ev_calibration.sqlite` rows plus `1` `reflex_ab_evidence.json` audit key (`76` timestamped commits replayed on a 4-thread MV-RCU cluster with `1` read-only auditor thread, `80` `TryQuiesce()` calls, `2` legal snapshot blockers `[20, 39]`, `3 / 3` exact atomic range queries, `0` invariant/UAF violations, `ro_thread_gc_live = true`, `canonical_page_4k_safe = true`, `outward_bound_verdict = CERTIFIED_VALID`).

---

## References

1. Lamport, L. (1979). How to Make a Multiprocessor Computer That Correctly Executes Multiprocess Programs. *IEEE Transactions on Computers*, C-28(9), 690–691. https://doi.org/10.1109/TC.1979.1675439
2. Sewell, P., Sarkar, S., Owens, S., Zappa Nardelli, F., & Myreen, M. O. (2010). x86-TSO: A Rigorous and Usable Programmer's Model for x86 Multiprocessors. *Communications of the ACM*, 53(7), 89–97. https://doi.org/10.1145/1785414.1785443
3. Desnoyers, M., McKenney, P. E., Stern, A. S., Dagenais, M. R., & Walpole, J. (2012). User-Level Implementations of Read-Copy Update. *IEEE Transactions on Parallel and Distributed Systems*, 23(2), 375–382. https://doi.org/10.1109/TPDS.2011.159
4. Leis, V., Scheibner, F., Kemper, A., & Neumann, T. (2016). The ART of Practical Synchronization. In *Proceedings of the 12th International Workshop on Data Management on New Hardware (DaMoN '16)*, Article 3, pp. 1–8. https://doi.org/10.1145/2933349.2933352
5. Binna, R., Zangerle, E., Pichl, M., Specht, G., & Leis, V. (2018). HOT: A Height Optimized Trie Index for Main-Memory Database Systems. In *Proceedings of the 2018 International Conference on Management of Data (SIGMOD '18)*, pp. 521–534. https://doi.org/10.1145/3183713.3196896
6. Wu, X., Ni, F., & Jiang, S. (2019). Wormhole: A Fast Ordered Index for In-Memory Data Management. In *Proceedings of the Fourteenth EuroSys Conference 2019 (EuroSys '19)*, Article 18, pp. 1–16. https://doi.org/10.1145/3302424.3303955
7. Kim, J., Mathew, A., Kashyap, S., Ramanathan, M. K., & Min, C. (2019). MV-RLU: Scaling Read-Log-Update with Multi-Versioning. In *Proceedings of the Twenty-Fourth International Conference on Architectural Support for Programming Languages and Operating Systems (ASPLOS '19)*, pp. 779–792. https://doi.org/10.1145/3297858.3304040
8. Pestka, C., & Paradies, M. (2026). Timevault: A B+-Tree with RCU-based Multi-Versioning. *arXiv preprint* arXiv:2611.41404. https://arxiv.org/abs/2611.41404
9. Endres, J. D. (2026). ConstellationCore v1.8.0: Shared Pure-Init Lean 4 Verification Canon (13 Pillars). *Zenodo*. https://doi.org/10.5281/zenodo.25642332
