/-
  TimevaultCert.Proofs.MvRcuAndSafeGc — Pillar 3 Proofs (`arXiv:2611.41404` Lemma 6,
  Theorems 3-4, QSBR-only insufficiency, `ConstellationCore.Protocol` `EpochMono` & W4/W5/W7).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core
import TimevaultCert.Spec.MvRcuAndSafeGc

namespace TimevaultCert.Proofs

open ConstellationCore.Protocol
open TimevaultCert.Spec
open TimevaultCert.Core

/-! ### 1. Inductive Invariant `InvMvRcu` Over `ConstellationCore.Protocol.TransSys` -/

/-- Every reachable state of `mvRcuSys` satisfies `InvMvRcu` (proved via `inv_holds_all_reachable`). -/
theorem mvRcu_inv_preserved {N : Nat} (hN : 0 < N) :
    InvPreserved (mvRcuSys hN) (InvMvRcu hN) := by
  refine ⟨?_, ?_⟩
  · intro st hInit
    rcases hInit with ⟨htc, htp, htvis, htsa, htgc, hblk⟩
    have hMinTp : tvFinMin hN st.tp = 0 :=
      Nat.le_antisymm (by have h := tvFinMin_le hN st.tp ⟨0, hN⟩; rw [htp] at h; exact h) (Nat.zero_le _)
    have hMinTvis : tvFinMin hN st.tvis = 0 :=
      Nat.le_antisymm (by have h := tvFinMin_le hN st.tvis ⟨0, hN⟩; rw [htvis] at h; exact h) (Nat.zero_le _)
    have hMinTsa : tvFinMin hN st.tsa = 0 :=
      Nat.le_antisymm (by have h := tvFinMin_le hN st.tsa ⟨0, hN⟩; rw [htsa] at h; exact h) (Nat.zero_le _)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i; rw [htp i, htc]; exact Nat.le_refl 0
    · intro i; rw [htvis i, hMinTp]; exact Nat.le_refl 0
    · intro i; rw [htsa i, hMinTvis]; exact Nat.le_refl 0
    · intro i; rw [htgc i, hMinTsa]; exact Nat.le_refl 0
    · intro b hb; rw [hblk] at hb; cases hb
  · intro st st' hInv hStep
    rcases hInv with ⟨hTpLeTc, hTvisLeMinTp, hTsaLeMinTvis, hTgcLeMinTsa, hMinTsaLeBlk⟩
    cases hStep with
    | writeCommit =>
      refine ⟨fun i => Nat.le_trans (hTpLeTc i) (Nat.le_succ st.tc),
              hTvisLeMinTp, hTsaLeMinTvis, hTgcLeMinTsa, hMinTsaLeBlk⟩
    | addLegalBlocker k b hLegal =>
      refine ⟨hTpLeTc, hTvisLeMinTp, hTsaLeMinTvis, hTgcLeMinTsa, ?_⟩
      intro x hx
      cases hx with
      | head => exact Nat.le_trans (tvFinMin_le hN st.tsa k) hLegal
      | tail _ hmem => exact hMinTsaLeBlk x hmem
    | dropBlocker bs' hSub =>
      refine ⟨hTpLeTc, hTvisLeMinTp, hTsaLeMinTvis, hTgcLeMinTsa,
              fun x hx => hMinTsaLeBlk x (hSub x hx)⟩
    | tryQuiesce i tcRead hGe hLe =>
      unfold mvRcuTryQuiesce
      dsimp only
      let tp' := tvFinUpdate st.tp i tcRead
      let tvisNew := tvFinMin hN tp'
      let tvis' := tvFinUpdate st.tvis i tvisNew
      let tsaNew := tvMinWithList (tvFinMin hN tvis') st.blockers
      let tsa' := tvFinUpdate st.tsa i tsaNew
      let tgcNew := tvFinMin hN tsa'
      have hTpMono : ∀ j, st.tp j ≤ tp' j := tvFinUpdate_le_of_le st.tp i tcRead hGe
      have hMinTpMono : tvFinMin hN st.tp ≤ tvFinMin hN tp' := tvFinMin_mono hN hTpMono
      have hTvisMono : ∀ j, st.tvis j ≤ tvis' j :=
        tvFinUpdate_le_of_le st.tvis i tvisNew (Nat.le_trans (hTvisLeMinTp i) hMinTpMono)
      have hMinTvisMono : tvFinMin hN st.tvis ≤ tvFinMin hN tvis' := tvFinMin_mono hN hTvisMono
      have hMinTsaLeMinTvis : tvFinMin hN st.tsa ≤ tvFinMin hN st.tvis :=
        Nat.le_trans (tvFinMin_le hN st.tsa ⟨0, hN⟩) (hTsaLeMinTvis ⟨0, hN⟩)
      have hMinTsaLeTsaNew : tvFinMin hN st.tsa ≤ tsaNew :=
        tvLe_minWithList (tvFinMin hN tvis') (tvFinMin hN st.tsa) st.blockers
          (Nat.le_trans hMinTsaLeMinTvis hMinTvisMono) hMinTsaLeBlk
      have hMinTsaMono : tvFinMin hN st.tsa ≤ tvFinMin hN tsa' := by
        refine tvLe_finMin hN tsa' (tvFinMin hN st.tsa) ?_
        intro j
        show tvFinMin hN st.tsa ≤ tvFinUpdate st.tsa i tsaNew j
        unfold tvFinUpdate
        split
        · exact hMinTsaLeTsaNew
        · exact tvFinMin_le hN st.tsa j
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j
        show tvFinUpdate st.tp i tcRead j ≤ st.tc
        unfold tvFinUpdate
        split
        · exact hLe
        · exact hTpLeTc j
      · intro j
        show tvFinUpdate st.tvis i tvisNew j ≤ tvisNew
        unfold tvFinUpdate
        split
        · exact Nat.le_refl tvisNew
        · exact Nat.le_trans (hTvisLeMinTp j) hMinTpMono
      · intro j
        show tvFinUpdate st.tsa i tsaNew j ≤ tvFinMin hN tvis'
        unfold tvFinUpdate
        split
        · exact tvMinWithList_le_base (tvFinMin hN tvis') st.blockers
        · exact Nat.le_trans (hTsaLeMinTvis j) hMinTvisMono
      · intro j
        show tvFinUpdate st.tgc i tgcNew j ≤ tgcNew
        unfold tvFinUpdate
        split
        · exact Nat.le_refl tgcNew
        · exact Nat.le_trans (hTgcLeMinTsa j) hMinTsaMono
      · intro b hb
        have hTsaILeB : tsa' i ≤ b := by
          show tvFinUpdate st.tsa i tsaNew i ≤ b
          rw [tvFinUpdate_self]
          exact tvMinWithList_le_mem (tvFinMin hN tvis') st.blockers b hb
        exact Nat.le_trans (tvFinMin_le hN tsa' i) hTsaILeB

theorem mvRcu_inv_reachable {N : Nat} (hN : 0 < N) :
    ∀ st, Reachable (mvRcuSys hN) st → InvMvRcu hN st :=
  inv_holds_all_reachable (mvRcuSys hN) (InvMvRcu hN) (mvRcu_inv_preserved hN)

/-! ### 2. Guarded Invariant Transition System & `ConstellationCore.Protocol.EpochMono` -/

/-- Equivalent reachable-step transition system carrying `InvMvRcu hN st` on transitions
    so `ConstellationCore.Protocol.EpochMono` holds for ALL MV-RCU watermarks. -/
def mvRcuGuardedSys {N : Nat} (hN : 0 < N) : TransSys (MvRcuState N) :=
  { init := mvRcuInit
    step := fun s s' => InvMvRcu hN s ∧ MvRcuStep hN s s' }

theorem mvRcu_reachable_iff_guarded {N : Nat} (hN : 0 < N) (st : MvRcuState N) :
    Reachable (mvRcuSys hN) st ↔ Reachable (mvRcuGuardedSys hN) st := by
  constructor
  · intro hr
    induction hr with
    | init hi => exact Reachable.init hi
    | step hrPrev hstep ih =>
      exact Reachable.step ih ⟨mvRcu_inv_reachable hN _ hrPrev, hstep⟩
  · intro hr
    induction hr with
    | init hi => exact Reachable.init hi
    | step _ hstep ih => exact Reachable.step ih hstep.2

theorem mvRcu_tc_epochMono {N : Nat} (hN : 0 < N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tc) := by
  intro s s' ⟨_, hstep⟩
  cases hstep with
  | writeCommit => exact Nat.le_succ s.tc
  | tryQuiesce _ _ _ _ => exact Nat.le_refl s.tc
  | addLegalBlocker _ _ _ => exact Nat.le_refl s.tc
  | dropBlocker _ _ => exact Nat.le_refl s.tc

theorem mvRcu_tp_epochMono {N : Nat} (hN : 0 < N) (i : Fin N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tp i) := by
  intro s s' ⟨_, hstep⟩
  cases hstep with
  | writeCommit => exact Nat.le_refl (s.tp i)
  | tryQuiesce j tcRead hGe _ => exact tvFinUpdate_le_of_le s.tp j tcRead hGe i
  | addLegalBlocker _ _ _ => exact Nat.le_refl (s.tp i)
  | dropBlocker _ _ => exact Nat.le_refl (s.tp i)

theorem mvRcu_tvis_epochMono {N : Nat} (hN : 0 < N) (i : Fin N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tvis i) := by
  intro s s' ⟨hInv, hstep⟩
  cases hstep with
  | writeCommit => exact Nat.le_refl (s.tvis i)
  | addLegalBlocker _ _ _ => exact Nat.le_refl (s.tvis i)
  | dropBlocker _ _ => exact Nat.le_refl (s.tvis i)
  | tryQuiesce j tcRead hGe _ =>
    have hMinTp : tvFinMin hN s.tp ≤ tvFinMin hN (tvFinUpdate s.tp j tcRead) :=
      tvFinMin_mono hN (tvFinUpdate_le_of_le s.tp j tcRead hGe)
    exact tvFinUpdate_le_of_le s.tvis j (tvFinMin hN (tvFinUpdate s.tp j tcRead))
      (Nat.le_trans (hInv.2.1 j) hMinTp) i

theorem mvRcu_globalGcFloor_epochMono {N : Nat} (hN : 0 < N) :
    EpochMono (mvRcuGuardedSys hN) (mvRcuGlobalGcFloor hN) := by
  intro s s' ⟨hInv, hstep⟩
  rcases hInv with ⟨_, hTvisLeMinTp, hTsaLeMinTvis, _, hMinTsaLeBlk⟩
  cases hstep with
  | writeCommit => exact Nat.le_refl _
  | addLegalBlocker _ _ _ => exact Nat.le_refl _
  | dropBlocker _ _ => exact Nat.le_refl _
  | tryQuiesce j tcRead hGe _ =>
    unfold mvRcuGlobalGcFloor mvRcuTryQuiesce
    dsimp only
    let tp' := tvFinUpdate s.tp j tcRead
    let tvis' := tvFinUpdate s.tvis j (tvFinMin hN tp')
    let tsaNew := tvMinWithList (tvFinMin hN tvis') s.blockers
    let tsa' := tvFinUpdate s.tsa j tsaNew
    have hMinTp : tvFinMin hN s.tp ≤ tvFinMin hN tp' :=
      tvFinMin_mono hN (tvFinUpdate_le_of_le s.tp j tcRead hGe)
    have hMinTvis : tvFinMin hN s.tvis ≤ tvFinMin hN tvis' :=
      tvFinMin_mono hN (tvFinUpdate_le_of_le s.tvis j (tvFinMin hN tp') (Nat.le_trans (hTvisLeMinTp j) hMinTp))
    have hMinTsaLeMinTvis : tvFinMin hN s.tsa ≤ tvFinMin hN s.tvis :=
      Nat.le_trans (tvFinMin_le hN s.tsa ⟨0, hN⟩) (hTsaLeMinTvis ⟨0, hN⟩)
    have hMinTsaLeNew : tvFinMin hN s.tsa ≤ tsaNew :=
      tvLe_minWithList (tvFinMin hN tvis') (tvFinMin hN s.tsa) s.blockers
        (Nat.le_trans hMinTsaLeMinTvis hMinTvis) hMinTsaLeBlk
    refine tvLe_finMin hN tsa' (tvFinMin hN s.tsa) ?_
    intro k
    show tvFinMin hN s.tsa ≤ tvFinUpdate s.tsa j tsaNew k
    unfold tvFinUpdate
    split
    · exact hMinTsaLeNew
    · exact tvFinMin_le hN s.tsa k

theorem mvRcu_tgc_epochMono {N : Nat} (hN : 0 < N) (i : Fin N) :
    EpochMono (mvRcuGuardedSys hN) (fun st => st.tgc i) := by
  intro s s' ⟨hInv, hstep⟩
  cases hstep with
  | writeCommit => exact Nat.le_refl (s.tgc i)
  | addLegalBlocker _ _ _ => exact Nat.le_refl (s.tgc i)
  | dropBlocker _ _ => exact Nat.le_refl (s.tgc i)
  | tryQuiesce j tcRead hGe hLe =>
    have hFloor := mvRcu_globalGcFloor_epochMono hN s (mvRcuTryQuiesce hN s j tcRead)
      ⟨hInv, MvRcuStep.tryQuiesce s j tcRead hGe hLe⟩
    exact tvFinUpdate_le_of_le s.tgc j (mvRcuGlobalGcFloor hN (mvRcuTryQuiesce hN s j tcRead))
      (Nat.le_trans (hInv.2.2.2.1 j) hFloor) i

/-- Per-thread `TSA_i` monotonicity on a `TryQuiesce(j)` step whenever every active blocker
    is at least `s.tsa j` (e.g., `MakeSnapshot` at `TC` or any blocker `≥ s.tsa j`). -/
theorem mvRcu_tsa_step_mono {N : Nat} (hN : 0 < N) (s : MvRcuState N)
    (hInv : InvMvRcu hN s) (j i : Fin N) (tcRead : Nat)
    (hGe : s.tp j ≤ tcRead) (hBlksGe : ∀ b, b ∈ s.blockers → s.tsa j ≤ b) :
    s.tsa i ≤ (mvRcuTryQuiesce hN s j tcRead).tsa i := by
  unfold mvRcuTryQuiesce
  dsimp only
  let tp' := tvFinUpdate s.tp j tcRead
  let tvis' := tvFinUpdate s.tvis j (tvFinMin hN tp')
  have hMinTp : tvFinMin hN s.tp ≤ tvFinMin hN tp' :=
    tvFinMin_mono hN (tvFinUpdate_le_of_le s.tp j tcRead hGe)
  have hMinTvis : tvFinMin hN s.tvis ≤ tvFinMin hN tvis' :=
    tvFinMin_mono hN (tvFinUpdate_le_of_le s.tvis j (tvFinMin hN tp') (Nat.le_trans (hInv.2.1 j) hMinTp))
  have hTsaLeNew : s.tsa j ≤ tvMinWithList (tvFinMin hN tvis') s.blockers :=
    tvLe_minWithList (tvFinMin hN tvis') (s.tsa j) s.blockers
      (Nat.le_trans (hInv.2.2.1 j) hMinTvis) hBlksGe
  exact tvFinUpdate_le_of_le s.tsa j (tvMinWithList (tvFinMin hN tvis') s.blockers) hTsaLeNew i

/-- Anti-rollback theorem for `TVis_i` and `TGC_i` across arbitrary multi-step executions
    (directly invoking `ConstellationCore.Protocol.epoch_mono_reachable` & `epoch_no_rollback`). -/
theorem mvRcu_no_epoch_rollback {N : Nat} (hN : 0 < N) (i : Fin N)
    {s0 s : MvRcuState N} (hr : ReachableFrom (mvRcuGuardedSys hN) s0 s) :
    s0.tc ≤ s.tc ∧ s0.tp i ≤ s.tp i ∧ s0.tvis i ≤ s.tvis i ∧
    mvRcuGlobalGcFloor hN s0 ≤ mvRcuGlobalGcFloor hN s ∧ s0.tgc i ≤ s.tgc i :=
  ⟨epoch_mono_reachable (mvRcuGuardedSys hN) (fun st => st.tc) (mvRcu_tc_epochMono hN) hr,
   epoch_mono_reachable (mvRcuGuardedSys hN) (fun st => st.tp i) (mvRcu_tp_epochMono hN i) hr,
   epoch_mono_reachable (mvRcuGuardedSys hN) (fun st => st.tvis i) (mvRcu_tvis_epochMono hN i) hr,
   epoch_mono_reachable (mvRcuGuardedSys hN) (mvRcuGlobalGcFloor hN) (mvRcu_globalGcFloor_epochMono hN) hr,
   epoch_mono_reachable (mvRcuGuardedSys hN) (fun st => st.tgc i) (mvRcu_tgc_epochMono hN i) hr⟩

/-! ### 3. Lemma 6 (`lemma_tvisi`), Theorem 3 (`coro_version_chain`), QSBR Insufficiency & Theorem 4 (`theo_safe_gc`) -/

/-- **Lemma 6 (`lemma_tvisi`):** Any thread `k` observes every write `T_W ≤ TVis_k = min_j TP_j`
    from EVERY thread `j` via acquire-release ordering in `TryQuiesce()`. -/
theorem lemma_tvisi {N : Nat} (hN : 0 < N) (m : PublishAckModel N) (k j : Fin N) (tw : Nat)
    (hLe : tw ≤ tvFinMin hN m.tp) :
    m.observedBy k j tw :=
  m.acqRelGuarantee k j tw (Nat.le_trans hLe (tvFinMin_le hN m.tp j))

/-- **Theorem 3 (`coro_version_chain`):** During direct traversal (without version-chain walk),
    any node observed by thread `i` is either the exact newest version at `TVis_i` or has `ts > TVis_i`. -/
theorem coro_version_chain (d : DirectTraversalNode) (hNewestLe : d.newestAtTvisTs ≤ d.tvis) :
    (d.observedTs ≤ d.tvis ∧ d.observedTs = d.newestAtTvisTs) ∨ d.tvis < d.observedTs := by
  cases Nat.lt_or_ge d.tvis d.observedTs with
  | inl hgt => exact Or.inr hgt
  | inr hle =>
    refine Or.inl ⟨hle, Nat.le_antisymm (d.observedValid hle) (d.visibleUpToTvis hNewestLe)⟩

/-- **QSBR-Only Insufficiency:** Without GC blockers and MV-RCU's extra `TSA` layer,
    `TSA_i = TVis_i`, collapsing the legal time-travel window `[TSA_i, TVis_i]` to `{TVis_i}`. -/
theorem qsbr_only_window_singleton (tvisI t : Nat) :
    (tvisI ≤ t ∧ t ≤ tvisI) ↔ t = tvisI := by
  constructor
  · intro ⟨h1, h2⟩; exact Nat.le_antisymm h2 h1
  · intro heq; rw [heq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **Theorem 4 (`theo_safe_gc`, discharging Tier-1 `MvRcuVisibilityAndSafeGcSpec`):**
    In every reachable state of `mvRcuSys`, the 5-timestamp invariant
    `TGC_i ≤ TSA_i ≤ TVis_i ≤ TP_i ≤ TC` holds for every thread `i`, AND for EVERY pair of
    threads `(i, k)`, `TGC_k ≤ TSA_i ≤ TVis_i`, guaranteeing zero UAF on both direct pointers
    and version-chain ancestors (any node replaced at `T_W ≤ TGC_k` has `T_W ≤ TSA_i`, so neither
    direct traversal nor `RCUTimeTravelLoad` for `T_tt ≥ TSA_i` ever dereferences its ancestor). -/
theorem theo_safe_gc {N : Nat} (hN : 0 < N) (st : MvRcuState N)
    (hr : Reachable (mvRcuSys hN) st) (i k : Fin N) :
    MvRcuVisibilityAndSafeGcSpec (st.tgc k) (st.tgc i) (st.tsa i) (st.tvis i) (st.tp i) st.tc := by
  rcases mvRcu_inv_reachable hN st hr with ⟨hTpLeTc, hTvisLeMinTp, hTsaLeMinTvis, hTgcLeMinTsa, _⟩
  have hTgcILeTsaI : st.tgc i ≤ st.tsa i := Nat.le_trans (hTgcLeMinTsa i) (tvFinMin_le hN st.tsa i)
  have hTsaILeTvisI : st.tsa i ≤ st.tvis i := Nat.le_trans (hTsaLeMinTvis i) (tvFinMin_le hN st.tvis i)
  have hTvisILeTpI : st.tvis i ≤ st.tp i := Nat.le_trans (hTvisLeMinTp i) (tvFinMin_le hN st.tp i)
  have hTgcKLeTsaI : st.tgc k ≤ st.tsa i := Nat.le_trans (hTgcLeMinTsa k) (tvFinMin_le hN st.tsa i)
  exact ⟨hTgcILeTsaI, hTsaILeTvisI, hTvisILeTpI, hTpLeTc i, hTgcKLeTsaI⟩

/-- Corollary of `theo_safe_gc`: no thread `k` can reclaim a node replaced at `T_W > TSA_i`
    (or `T_W > TVis_i`), and every active GC blocker `b ∈ TGCB` satisfies `TGC_k ≤ b`. -/
theorem theo_safe_gc_no_uaf_and_blockers {N : Nat} (hN : 0 < N) (st : MvRcuState N)
    (hr : Reachable (mvRcuSys hN) st) (i k : Fin N) :
    (∀ tw, st.tsa i < tw → ¬ (tw ≤ st.tgc k)) ∧
    (∀ tw, st.tvis i < tw → ¬ (tw ≤ st.tgc k)) ∧
    (∀ b, b ∈ st.blockers → st.tgc k ≤ b) := by
  have hSpec := theo_safe_gc hN st hr i k
  have hInv := mvRcu_inv_reachable hN st hr
  refine ⟨?_, ?_, ?_⟩
  · intro tw hgt hle
    exact Nat.not_lt_of_ge (Nat.le_trans hle hSpec.2.2.2.2) hgt
  · intro tw hgt hle
    exact Nat.not_lt_of_ge (Nat.le_trans hle (Nat.le_trans hSpec.2.2.2.2 hSpec.2.1)) hgt
  · intro b hb
    exact Nat.le_trans (hInv.2.2.2.1 k) (hInv.2.2.2.2 b hb)

/-! ### 4. Concrete Sharpness Witnesses `W4`, `W5`, `W7` -/

/-- **Witness `W4` (QSBR-only `TGC_i` used as `TSA_i` causes UAF):**
    Thread 1 advances `TGC_1 = 5 > TGC_0 = 3` and frees `targetReplTs = 4 ≤ TGC_1` while
    thread 0 traverses a version chain to `T_tt = 3 < 4`. -/
theorem w4_qsbr_tgc_as_tsa_uaf :
    w4QsbrUaf.t0Tgc < w4QsbrUaf.targetReplTs ∧
    w4QsbrUaf.targetReplTs ≤ w4QsbrUaf.t1NewTgc ∧
    w4QsbrUaf.t0Tgc < w4QsbrUaf.t1NewTgc := by
  exact ⟨by decide, by decide, by decide⟩

/-- **Witness `W5` (Illegal GC blocker `< TSA_k` breaks monotonicity):**
    Adding `illegalBlocker = 2 < oldTsa = 5` lowers `min(minTvis, 2) = 2 < 5`. -/
theorem w5_illegal_blocker_breaks_mono :
    w5IllegalBlocker.illegalBlocker < w5IllegalBlocker.oldTsa ∧
    tvMinWithList w5IllegalBlocker.minTvis [w5IllegalBlocker.illegalBlocker] < w5IllegalBlocker.oldTsa := by
  exact ⟨by decide, by decide⟩

/-- **Witness `W7` (`TWL_i` stalls GC with read-only thread):**
    Using `TWL` yields `min(100, 0) = 0`, whereas using `TC_i` yields `min(100, 100) = 100 > 0`. -/
theorem w7_twl_stalls_readonly_gc :
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl = 0 ∧
    Nat.min w7TwlStall.globalTc w7TwlStall.globalTc = w7TwlStall.globalTc ∧
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl < w7TwlStall.globalTc := by
  exact ⟨rfl, rfl, by decide⟩

end TimevaultCert.Proofs
