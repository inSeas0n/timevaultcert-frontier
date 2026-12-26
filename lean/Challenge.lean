/-
  Challenge — Palomar Mirror of Headline P1-P5 Theorems, Sharpness Witnesses, BugCerts & Capstone
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every headline theorem is restated as an anonymous `example` in exact 1:1 order-preserving
  bijection with `#guard_msgs (whitespace := lax) in #print axioms` pins (`<= {propext}`) and
  `comparator.json` `theorem_names` (45 headline theorems).
-/
import TimevaultCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.MemLayout
open ConstellationCore.Protocol
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open TimevaultCert
open TimevaultCert.Spec
open TimevaultCert.Core
open TimevaultCert.Proofs
open TimevaultCert.BugInjection

/-! ### P1: CoW WLS, Lemmas 1-3, `ConstellationCore.MemLayout`, STL Retry & Split-Decay Series (W1-W2) -/

example (w : TvWriteFootprint) (n : NodeId) (hn : inPathWriteSet w n) :
    ∃ s : ChildSlot, s < w.branching ∧ inCowWls w (n, s) :=
  pws_node_has_cow_lock w n hn

example (tr : CowLockTrace) (w : TvWriteFootprint)
    (hNonAbort : ∀ lk, inCowWls w lk → tr.lockAcquiredBy w lk) :
    CowNewestNodeSpec (inPathWriteSet w) tr.replaced :=
  lemma_w_newest_nodes tr w hNonAbort

example {Mod : Type} (tStore : Nat) (visibleAt : Nat → Mod → Prop)
    (hPrivBefore : ∀ t m, visibleAt t m → tStore ≤ t)
    (hReleaseAfter : ∀ t m, tStore ≤ t → visibleAt t m) :
    AtomicSubtreeInstallSpec visibleAt tStore :=
  lemma_atomic_mod tStore visibleAt hPrivBefore hReleaseAfter

example (w1 w2 : TvWriteFootprint) (hSameB : w1.branching = w2.branching)
    (hOv : pathWriteSetsOverlap w1 w2) :
    ∃ lk : LockId, inCowWls w1 lk ∧ inCowWls w2 lk :=
  overlapping_pws_share_cow_lock w1 w2 hSameB hOv

example (w1 w2 : TvWriteFootprint) (s1 s2 : LockSerialSchedule)
    (hSameB : w1.branching = w2.branching) (hOv : pathWriteSetsOverlap w1 w2)
    (hMutex : (∃ lk, inCowWls w1 lk ∧ inCowWls w2 lk) → intervalsDisjoint s1 s2) :
    WriteConflictSerialSpec (inCowWls w1) (inCowWls w2) s1.commitTime s2.commitTime :=
  lemma_w_conflict_serial w1 w2 s1 s2 hSameB hOv hMutex

example (cfg : TvNodePageConfig) (h : tvNodePageLayoutSafe cfg = true) :
    (0 < cfg.align ∧ ∃ k, cfg.align = 2 ^ k) ∧
    spansDisjoint 0 cfg.headerBytes (alignPad cfg.headerBytes cfg.align) ∧
    alignPad cfg.headerBytes cfg.align + cfg.slotCount * cfg.slotBytes ≤ cfg.pageBytes ∧
    ((cfg.slotCount * cfg.slotBytes) / cfg.slotBytes) * cfg.slotBytes = cfg.slotCount * cfg.slotBytes ∧
    ByteSec.noOverflowWindow (cfg.baseOff + 0) cfg.pageBytes cfg.totalArenaBytes :=
  tvNodePageLayoutSafe_sound cfg h

example (reqLocks h : Nat) (hPos : 0 < h) (hLe : reqLocks ≤ h) :
    stlMaxSpecRetries reqLocks < h :=
  stl_retry_ceiling_lt_height reqLocks h hPos hLe

example (alpha : RatQ) (b h : Nat) :
    RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one (stlDecayRatio b)) (stlSplitDecaySum alpha b h))
             (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ (stlDecayRatio b) h))) :=
  stl_split_decay_closed_form alpha b h

example (alpha : RatQ) (b reqLocks h : Nat)
    (hAlpha : RatQ.lt RatQ.zero alpha) (hb : 2 < b) (hPos : 0 < h) (hLe : reqLocks ≤ h) :
    StlSplitDecayCeilingSpec (stlMaxSpecRetries reqLocks) h
      (RatQ.sub RatQ.one (stlDecayRatio b)) (stlSplitDecaySum alpha b h) alpha :=
  stl_split_decay_ceiling_spec alpha b reqLocks h hAlpha hb hPos hLe

example (alpha : RatQ) (b h : Nat) (hAlpha : RatQ.lt RatQ.zero alpha) (hb : 2 < b) :
    RatQ.lt (stlSplitDecaySum alpha b h) (stlSplitDecayCeiling alpha b) :=
  stl_split_decay_lt_ceiling_div alpha b h hAlpha hb

example :
    pathWriteSetsOverlap w1DoublePtrWrite w1SimpleWrite ∧
    inCowWls w1DoublePtrWrite w1SharedCowLock ∧
    inCowWls w1SimpleWrite w1SharedCowLock ∧
    ¬ (∃ lk, inNonCowWls w1DoublePtrWrite lk ∧ inNonCowWls w1SimpleWrite lk) :=
  w1_lost_write_conflict_cow_vs_noncow

example :
    w2CleanRetained.lockHeldAfterCommit = true ∧
    w2BuggyUnlocked.lockHeldAfterCommit = false ∧
    w2CleanRetained.lockHeldAfterCommit ≠ w2BuggyUnlocked.lockHeldAfterCommit :=
  w2_premature_unlock_breaks_retention

/-! ### P2: Global TSO, Equivalent Read Paths (Lemmas 4-5, Theorems 1-2 & W3) -/

example {Node : Type} (seg : WAbovePathSeg Node) (prefixR suffixR : Node → Node)
    (root iCur : Node) (hPref : prefixR root = seg.entryIwa) (hSuff : suffixR seg.targetNs = iCur) :
    EquivReadPathSpec
      (composePathRoute prefixR seg.routeOld suffixR)
      (composePathRoute prefixR seg.routeNew suffixR)
      root iCur :=
  lemma_equiv_read_paths seg prefixR suffixR root iCur hPref hSuff

example {Node : Type} (segs : List (WAbovePathSeg Node × Bool)) (base : Node → Node)
    (root cur target : Node) (hBase : base root = cur) (hLink : wAboveChainLinked segs cur target) :
    applyWAboveChoices segs base root = target :=
  lemma_equiv_read_paths_chain segs base root cur target hBase hLink

example {Key Val : Type} [DecidableEq Key] (t : KvTree Key Val)
    (w1 w2 : KvPointWrite Key Val) (hDisj : w1.key ≠ w2.key) :
    ∀ k : Key, applyKvWrite (applyKvWrite t w1) w2 k = applyKvWrite (applyKvWrite t w2) w1 k :=
  kv_disjoint_writes_commute t w1 w2 hDisj

example {Key Val : Type} [DecidableEq Key] (t : KvTree Key Val)
    (w : KvPointWrite Key Val) (ws : List (KvPointWrite Key Val))
    (hDisjAll : ∀ u, u ∈ ws → w.key ≠ u.key) :
    ∀ k : Key, applyKvLog (applyKvWrite t w) ws k = applyKvWrite (applyKvLog t ws) w k :=
  lemma_w_non_conflict t w ws hDisjAll

example (c1 c2 : PostLockCommit) (hSer : lockSerialized c1 c2) :
    (c1.relTick < c2.acqTick → c1.ts < c2.ts) ∧
    (c2.relTick < c1.acqTick → c2.ts < c1.ts) ∧
    (c1.ts < c2.ts ∨ c2.ts < c1.ts) :=
  theorem_tso c1 c2 hSer

example {Key Val : Type} (op : RmwOperation Key Val) :
    op.observedNewestBeforeRmw + 1 = op.tRmw :=
  theorem_rw_r_age op

example {Key Val : Type} [DecidableEq Key] (t : KvTree Key Val)
    (w1 w2 : KvPointWrite Key Val) (hDisj : w1.key ≠ w2.key) (op : RmwOperation Key Val) :
    GlobalTsoAndRmwSpec
      (applyKvWrite (applyKvWrite t w1) w2)
      (applyKvWrite (applyKvWrite t w2) w1)
      op.tRmw op.observedNewestBeforeRmw :=
  global_tso_and_rmw_spec t w1 w2 hDisj op

example :
    w3PreLockInversion.w1Ts < w3PreLockInversion.w2Ts ∧
    w3PreLockInversion.w2InstallTick < w3PreLockInversion.w1InstallTick ∧
    physicalFinalVal w3PreLockInversion = 100 ∧
    tsoExpectedVal w3PreLockInversion = 200 ∧
    physicalFinalVal w3PreLockInversion ≠ tsoExpectedVal w3PreLockInversion :=
  w3_pre_lock_tc_inverts_tso

/-! ### P3: MV-RCU `ConstellationCore.Protocol` Transition System, `EpochMono`, Safe GC (W4, W5, W7) -/

example {N : Nat} (hN : 0 < N) :
    ∀ st, Reachable (mvRcuSys hN) st → InvMvRcu hN st :=
  mvRcu_inv_reachable hN

example {N : Nat} (hN : 0 < N) (i : Fin N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tvis i) :=
  mvRcu_tvis_epochMono hN i

example {N : Nat} (hN : 0 < N) :
    EpochMono (mvRcuGuardedSys hN) (mvRcuGlobalGcFloor hN) :=
  mvRcu_globalGcFloor_epochMono hN

example {N : Nat} (hN : 0 < N) (i : Fin N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tgc i) :=
  mvRcu_tgc_epochMono hN i

example {N : Nat} (hN : 0 < N) (i : Fin N) {s0 s : MvRcuState N}
    (hr : ReachableFrom (mvRcuGuardedSys hN) s0 s) :
    s0.tc ≤ s.tc ∧ s0.tp i ≤ s.tp i ∧ s0.tvis i ≤ s.tvis i ∧
    mvRcuGlobalGcFloor hN s0 ≤ mvRcuGlobalGcFloor hN s ∧ s0.tgc i ≤ s.tgc i :=
  mvRcu_no_epoch_rollback hN i hr

example {N : Nat} (hN : 0 < N) (m : PublishAckModel N) (k j : Fin N) (tw : Nat)
    (hLe : tw ≤ tvFinMin hN m.tp) :
    m.observedBy k j tw :=
  lemma_tvisi hN m k j tw hLe

example (d : DirectTraversalNode) (hNewestLe : d.newestAtTvisTs ≤ d.tvis) :
    (d.observedTs ≤ d.tvis ∧ d.observedTs = d.newestAtTvisTs) ∨ d.tvis < d.observedTs :=
  coro_version_chain d hNewestLe

example (tvisI t : Nat) : (tvisI ≤ t ∧ t ≤ tvisI) ↔ t = tvisI :=
  qsbr_only_window_singleton tvisI t

example {N : Nat} (hN : 0 < N) (st : MvRcuState N) (hr : Reachable (mvRcuSys hN) st) (i k : Fin N) :
    MvRcuVisibilityAndSafeGcSpec (st.tgc k) (st.tgc i) (st.tsa i) (st.tvis i) (st.tp i) st.tc :=
  theo_safe_gc hN st hr i k

example {N : Nat} (hN : 0 < N) (st : MvRcuState N) (hr : Reachable (mvRcuSys hN) st) (i k : Fin N) :
    (∀ tw, st.tsa i < tw → ¬ (tw ≤ st.tgc k)) ∧
    (∀ tw, st.tvis i < tw → ¬ (tw ≤ st.tgc k)) ∧
    (∀ b, b ∈ st.blockers → st.tgc k ≤ b) :=
  theo_safe_gc_no_uaf_and_blockers hN st hr i k

example :
    w4QsbrUaf.t0Tgc < w4QsbrUaf.targetReplTs ∧
    w4QsbrUaf.targetReplTs ≤ w4QsbrUaf.t1NewTgc ∧
    w4QsbrUaf.t0Tgc < w4QsbrUaf.t1NewTgc :=
  w4_qsbr_tgc_as_tsa_uaf

example :
    w5IllegalBlocker.illegalBlocker < w5IllegalBlocker.oldTsa ∧
    tvMinWithList w5IllegalBlocker.minTvis [w5IllegalBlocker.illegalBlocker] < w5IllegalBlocker.oldTsa :=
  w5_illegal_blocker_breaks_mono

example :
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl = 0 ∧
    Nat.min w7TwlStall.globalTc w7TwlStall.globalTc = w7TwlStall.globalTc ∧
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl < w7TwlStall.globalTc :=
  w7_twl_stalls_readonly_gc

/-! ### P4: Time-Travel Loads, Atomic Ranges, Program-Order Monotonicity & Barriers (Theorems 5-8, W6, W8) -/

example (chain : List VersionEntry) (tsaI tvisI tTarget : Nat)
    (hLo : tsaI ≤ tTarget) (hHi : tTarget ≤ tvisI) (hDesc : chainStrictlyDesc chain)
    (hHasBase : ∃ e, e ∈ chain ∧ e.ts ≤ tTarget) :
    ∃ ret, rcuTimeTravelLoad chain tTarget = some ret ∧
      TimeTravelExactnessSpec tsaI tvisI tTarget ret.ts (fun ts => ∃ v, ⟨ts, v⟩ ∈ chain) :=
  theo_tt chain tsaI tvisI tTarget hLo hHi hDesc hHasBase

example (chains : List (List VersionEntry)) (tsaI tvisI tTarget : Nat)
    (hLo : tsaI ≤ tTarget) (hHi : tTarget ≤ tvisI)
    (hAllDesc : ∀ ch, ch ∈ chains → chainStrictlyDesc ch)
    (hAllBase : ∀ ch, ch ∈ chains → ∃ e, e ∈ ch ∧ e.ts ≤ tTarget) :
    (rcuRangeQuery chains tTarget).length = chains.length ∧
    ∀ ch, ch ∈ chains →
      ∃ ret, rcuTimeTravelLoad ch tTarget = some ret ∧
        TimeTravelExactnessSpec tsaI tvisI tTarget ret.ts (fun ts => ∃ v, ⟨ts, v⟩ ∈ ch) :=
  theo_atomicity chains tsaI tvisI tTarget hLo hHi hAllDesc hAllBase

example (p : SameKeyPair) : p.t1 ≤ p.t2 :=
  theo_kv_monotonic p

example (b : BarrierExecution) : b.tBarrier ≤ b.tReadAfter :=
  theo_barrier b

example (p : SameKeyPair) (b : BarrierExecution) :
    KvMonoAndBarrierSpec p.t1 p.t2 b.tBarrier b.tReadAfter :=
  kv_mono_and_barrier_spec p b

example (bL bR : TvOutwardBound) (lhs rhs : RatQ) :
    OutwardBoundGateSpec bL.lo bL.hi bR.lo bR.hi lhs rhs
      (tvOutwardLeGate bL bR = TvBoundVerdict.certifiedValid)
      (tvOutwardLeGate bL bR = TvBoundVerdict.certifiedInvalid) :=
  tvOutwardLeGate_sound bL bR lhs rhs

example :
    RatQ.le w8FloatMirageVal w8SlaCap ∧
    RatQ.lt w8SlaCap w8ExactCeiling ∧
    tvCheckBoundContains w8OutwardBound w8ExactCeiling = true ∧
    tvBoundContains w8OutwardBound w8ExactCeiling ∧
    tvOutwardLeGate w8OutwardBound w8CapBound = TvBoundVerdict.unresolvedNumerical :=
  w8_float64_split_decay_mirage_caught

/-! ### P5: Compositional Safety (TV09), Dual-TCB (TV10), Pairwise W1-W8, 8 BugCerts & Capstone -/

example (vals caps : List RatQ) (h : tvCheckAllUpperBounds vals caps = true) :
    vals.length = caps.length ∧
    ∀ (i : Nat) (hv : i < vals.length) (hc : i < caps.length),
      RatQ.le vals[i] caps[i] :=
  tvCheckAllUpperBounds_sound vals caps h

example (tier1 owned vendor : Nat) : DualTcbDominanceSpec tier1 owned vendor :=
  tv10_dual_tcb_dominance tier1 owned vendor

example :
    ∀ (i j : Nat) (hi : i < tvW1ToW8Tags.length) (hj : j < tvW1ToW8Tags.length),
      i < j → tvW1ToW8Tags[i].defectId < tvW1ToW8Tags[j].defectId :=
  pairwise_w1_to_w8_strictly_distinct

example :
    (¬ ∀ x, B01.b01BuggySafe x = true) ∧
    (¬ ∀ x, B02.b02BuggySafe x = true) ∧
    (¬ ∀ x, B03.b03BuggySafe x = true) ∧
    (¬ ∀ x, B04.b04BuggySafe x = true) ∧
    (¬ ∀ x, B05.b05BuggySafe x = true) ∧
    (¬ ∀ x, B06.b06BuggySafe x = true) ∧
    (¬ ∀ x, B07.b07BuggySafe x = true) ∧
    (¬ ∀ x, B08.b08BuggySafe x = true) :=
  tv_all_eight_bugs_disproved

example :
    tvNodePageLayoutSafe tvCanonicalPageCfg = true ∧
    inCowWls w1DoublePtrWrite w1SharedCowLock ∧
    inCowWls w1SimpleWrite w1SharedCowLock ∧
    ¬ (∃ lk, inNonCowWls w1DoublePtrWrite lk ∧ inNonCowWls w1SimpleWrite lk) ∧
    w2CleanRetained.lockHeldAfterCommit ≠ w2BuggyUnlocked.lockHeldAfterCommit ∧
    physicalFinalVal w3PreLockInversion ≠ tsoExpectedVal w3PreLockInversion ∧
    w4QsbrUaf.t0Tgc < w4QsbrUaf.targetReplTs ∧
    w4QsbrUaf.targetReplTs ≤ w4QsbrUaf.t1NewTgc ∧
    tvMinWithList w5IllegalBlocker.minTvis [w5IllegalBlocker.illegalBlocker] < w5IllegalBlocker.oldTsa ∧
    w6OutOfWindowTorn.tvis < w6OutOfWindowTorn.tTarget ∧
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl < w7TwlStall.globalTc ∧
    tvOutwardLeGate w8OutwardBound w8CapBound = TvBoundVerdict.unresolvedNumerical ∧
    tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.fullRepoLoc ∧
    ¬ (tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass tvAllBugSlots = true :=
  timevaultcert_frontier_complete_pack

/-! ### Palomar `#print axioms` Pins (45 Headline Theorems, Strictly `<= {propext}`) -/

/-- info: 'TimevaultCert.Proofs.pws_node_has_cow_lock' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.pws_node_has_cow_lock

/-- info: 'TimevaultCert.Proofs.lemma_w_newest_nodes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_newest_nodes

/-- info: 'TimevaultCert.Proofs.lemma_atomic_mod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_atomic_mod

/-- info: 'TimevaultCert.Proofs.overlapping_pws_share_cow_lock' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.overlapping_pws_share_cow_lock

/-- info: 'TimevaultCert.Proofs.lemma_w_conflict_serial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_conflict_serial

/-- info: 'TimevaultCert.Proofs.tvNodePageLayoutSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvNodePageLayoutSafe_sound

/-- info: 'TimevaultCert.Proofs.stl_retry_ceiling_lt_height' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_retry_ceiling_lt_height

/-- info: 'TimevaultCert.Proofs.stl_split_decay_closed_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_closed_form

/-- info: 'TimevaultCert.Proofs.stl_split_decay_ceiling_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_ceiling_spec

/-- info: 'TimevaultCert.Proofs.stl_split_decay_lt_ceiling_div' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_lt_ceiling_div

/-- info: 'TimevaultCert.Proofs.w1_lost_write_conflict_cow_vs_noncow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w1_lost_write_conflict_cow_vs_noncow

/-- info: 'TimevaultCert.Proofs.w2_premature_unlock_breaks_retention' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w2_premature_unlock_breaks_retention

/-- info: 'TimevaultCert.Proofs.lemma_equiv_read_paths' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_equiv_read_paths

/-- info: 'TimevaultCert.Proofs.lemma_equiv_read_paths_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_equiv_read_paths_chain

/-- info: 'TimevaultCert.Proofs.kv_disjoint_writes_commute' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.kv_disjoint_writes_commute

/-- info: 'TimevaultCert.Proofs.lemma_w_non_conflict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_non_conflict

/-- info: 'TimevaultCert.Proofs.theorem_tso' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theorem_tso

/-- info: 'TimevaultCert.Proofs.theorem_rw_r_age' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theorem_rw_r_age

/-- info: 'TimevaultCert.Proofs.global_tso_and_rmw_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.global_tso_and_rmw_spec

/-- info: 'TimevaultCert.Proofs.w3_pre_lock_tc_inverts_tso' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w3_pre_lock_tc_inverts_tso

/-- info: 'TimevaultCert.Proofs.mvRcu_inv_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_inv_reachable

/-- info: 'TimevaultCert.Proofs.mvRcu_tvis_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tvis_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_globalGcFloor_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_globalGcFloor_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_tgc_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tgc_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_no_epoch_rollback' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_no_epoch_rollback

/-- info: 'TimevaultCert.Proofs.lemma_tvisi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_tvisi

/-- info: 'TimevaultCert.Proofs.coro_version_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.coro_version_chain

/-- info: 'TimevaultCert.Proofs.qsbr_only_window_singleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.qsbr_only_window_singleton

/-- info: 'TimevaultCert.Proofs.theo_safe_gc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_safe_gc

/-- info: 'TimevaultCert.Proofs.theo_safe_gc_no_uaf_and_blockers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_safe_gc_no_uaf_and_blockers

/-- info: 'TimevaultCert.Proofs.w4_qsbr_tgc_as_tsa_uaf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w4_qsbr_tgc_as_tsa_uaf

/-- info: 'TimevaultCert.Proofs.w5_illegal_blocker_breaks_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w5_illegal_blocker_breaks_mono

/-- info: 'TimevaultCert.Proofs.w7_twl_stalls_readonly_gc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w7_twl_stalls_readonly_gc

/-- info: 'TimevaultCert.Proofs.theo_tt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_tt

/-- info: 'TimevaultCert.Proofs.theo_atomicity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_atomicity

/-- info: 'TimevaultCert.Proofs.theo_kv_monotonic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_kv_monotonic

/-- info: 'TimevaultCert.Proofs.theo_barrier' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_barrier

/-- info: 'TimevaultCert.Proofs.kv_mono_and_barrier_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.kv_mono_and_barrier_spec

/-- info: 'TimevaultCert.Core.tvOutwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvOutwardLeGate_sound

/-- info: 'TimevaultCert.Proofs.w8_float64_split_decay_mirage_caught' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w8_float64_split_decay_mirage_caught

/-- info: 'TimevaultCert.Proofs.tvCheckAllUpperBounds_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvCheckAllUpperBounds_sound

/-- info: 'TimevaultCert.Proofs.tv10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tv10_dual_tcb_dominance

/-- info: 'TimevaultCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'TimevaultCert.BugInjection.tv_all_eight_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.tv_all_eight_bugs_disproved

/-- info: 'TimevaultCert.timevaultcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.timevaultcert_frontier_complete_pack
