/-
  TimevaultCert.Proofs.StlAndCowLocking — Pillar 1 Proofs (`arXiv:2611.41404` Lemmas 1-3,
  CoW WLS, `ConstellationCore.MemLayout` page layout, STL retry & split-decay series, W1-W2).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core
import TimevaultCert.Spec.StlAndCowLocking

namespace TimevaultCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.MemLayout
open ConstellationCore.CertComb
open TimevaultCert.Spec
open TimevaultCert.Core

/-! ### 1. Lemma 1 (`lemma_w_newest_nodes`): Non-Aborted Writes Observe Newest Path Write Set -/

/-- Every node in a write's path write set owns at least one valid child lock in `inCowWls w`. -/
theorem pws_node_has_cow_lock (w : TvWriteFootprint) (n : NodeId) (hn : inPathWriteSet w n) :
    ∃ s : ChildSlot, s < w.branching ∧ inCowWls w (n, s) := by
  cases hn with
  | inl hInst =>
    refine ⟨w.installSlot, w.installSlotValid, Or.inl ⟨hInst, rfl⟩⟩
  | inr hRepl =>
    refine ⟨w.installSlot, w.installSlotValid, Or.inr ⟨hRepl, w.installSlotValid⟩⟩

/-- **Lemma 1 (`lemma_w_newest_nodes`):** Discharges Tier-1 `CowNewestNodeSpec`.
    If every replaced node permanently retains all child locks (`replacedLocksNeverFree`) and
    write `w` does not abort (acquires every lock in its expanded CoW WLS), then every node
    in `w`'s path write set is unreplaced (the newest version). -/
theorem lemma_w_newest_nodes (tr : CowLockTrace) (w : TvWriteFootprint)
    (hNonAbort : ∀ lk, inCowWls w lk → tr.lockAcquiredBy w lk) :
    CowNewestNodeSpec (inPathWriteSet w) tr.replaced := by
  intro n hn hRepl
  match pws_node_has_cow_lock w n hn with
  | ⟨s, hsLt, hsInWls⟩ =>
    have hAcq : tr.lockAcquiredBy w (n, s) := hNonAbort (n, s) hsInWls
    exact tr.replacedLocksNeverFree w n s hRepl hsLt hAcq

/-! ### 2. Lemma 2 (`lemma_atomic_mod`): Single `rcu_store` Atomic Subtree Visibility -/

/-- **Lemma 2 (`lemma_atomic_mod`):** Discharges Tier-1 `AtomicSubtreeInstallSpec`.
    A write assembles a private subtree `S` unreachable prior to its release-ordered `rcu_store`
    at `tStore`, so `0` modifications are visible for `t < tStore` and all modifications in `S`
    are atomically visible for `t ≥ tStore`. -/
theorem lemma_atomic_mod {Mod : Type} (tStore : Nat)
    (visibleAt : Nat → Mod → Prop)
    (hPrivBefore : ∀ t m, visibleAt t m → tStore ≤ t)
    (hReleaseAfter : ∀ t m, tStore ≤ t → visibleAt t m) :
    AtomicSubtreeInstallSpec visibleAt tStore := by
  refine ⟨?_, hReleaseAfter⟩
  intro t m hlt hvis
  exact Nat.not_le_of_gt hlt (hPrivBefore t m hvis)

/-! ### 3. Lemma 3 (`lemma_w_conflict_serial`): Overlapping Path Write Sets Serialize -/

/-- Under Timevault's expanded CoW WLS, any two writes with overlapping path write sets
    (per the verbatim installation-point exception) share at least one concrete lock `(n, s)`. -/
theorem overlapping_pws_share_cow_lock (w1 w2 : TvWriteFootprint)
    (hSameB : w1.branching = w2.branching)
    (hOv : pathWriteSetsOverlap w1 w2) :
    ∃ lk : LockId, inCowWls w1 lk ∧ inCowWls w2 lk := by
  match hOv with
  | ⟨n, hn1, hn2, hNotEx⟩ =>
    cases hn1 with
    | inl hInst1 =>
      cases hn2 with
      | inl hInst2 =>
        have hSlotEq : w1.installSlot = w2.installSlot := by
          cases Nat.decEq w1.installSlot w2.installSlot with
          | isTrue heq => exact heq
          | isFalse hne =>
            have hNotR1 : n ∉ w1.pathReplSet := by
              rw [hInst1]; exact w1.installNotReplaced
            have hNotR2 : n ∉ w2.pathReplSet := by
              rw [hInst2]; exact w2.installNotReplaced
            exact False.elim (hNotEx ⟨hInst1, hInst2, hne, hNotR1, hNotR2⟩)
        refine ⟨(n, w1.installSlot), Or.inl ⟨hInst1, rfl⟩, Or.inl ⟨hInst2, hSlotEq⟩⟩
      | inr hRepl2 =>
        have hSlotLt2 : w1.installSlot < w2.branching := by
          rw [← hSameB]; exact w1.installSlotValid
        refine ⟨(n, w1.installSlot), Or.inl ⟨hInst1, rfl⟩, Or.inr ⟨hRepl2, hSlotLt2⟩⟩
    | inr hRepl1 =>
      cases hn2 with
      | inl hInst2 =>
        have hSlotLt1 : w2.installSlot < w1.branching := by
          rw [hSameB]; exact w2.installSlotValid
        refine ⟨(n, w2.installSlot), Or.inr ⟨hRepl1, hSlotLt1⟩, Or.inl ⟨hInst2, rfl⟩⟩
      | inr hRepl2 =>
        have hSlotLt2 : w1.installSlot < w2.branching := by
          rw [← hSameB]; exact w1.installSlotValid
        refine ⟨(n, w1.installSlot), Or.inr ⟨hRepl1, w1.installSlotValid⟩,
                Or.inr ⟨hRepl2, hSlotLt2⟩⟩

/-- **Lemma 3 (`lemma_w_conflict_serial`):** Discharges Tier-1 `WriteConflictSerialSpec`.
    Overlapping path write sets share a CoW WLS lock; mutual exclusion on that shared lock
    strictly serializes their commit points (`s1.commitTime < s2.commitTime ∨ s2.commitTime < s1.commitTime`). -/
theorem lemma_w_conflict_serial (w1 w2 : TvWriteFootprint)
    (s1 s2 : LockSerialSchedule)
    (hSameB : w1.branching = w2.branching)
    (hOv : pathWriteSetsOverlap w1 w2)
    (hMutex : (∃ lk, inCowWls w1 lk ∧ inCowWls w2 lk) → intervalsDisjoint s1 s2) :
    WriteConflictSerialSpec (inCowWls w1) (inCowWls w2) s1.commitTime s2.commitTime := by
  have hShare := overlapping_pws_share_cow_lock w1 w2 hSameB hOv
  refine ⟨hShare, ?_⟩
  cases hMutex hShare with
  | inl h12 =>
    exact Or.inl (Nat.lt_of_le_of_lt s1.ordered.2 (Nat.lt_of_lt_of_le h12 s2.ordered.1))
  | inr h21 =>
    exact Or.inr (Nat.lt_of_le_of_lt s2.ordered.2 (Nat.lt_of_lt_of_le h21 s1.ordered.1))

/-! ### 4. `ConstellationCore.MemLayout` B+-Tree Page Layout Soundness -/

/-- Soundness of Timevault's custom page-allocator node layout over `ConstellationCore.MemLayout`:
    power-of-two alignment, header/slot span disjointness, exact slot-stride divisibility,
    and overflow-free mmap page containment (`ByteSec.noOverflowWindow`). -/
theorem tvNodePageLayoutSafe_sound (cfg : TvNodePageConfig)
    (h : tvNodePageLayoutSafe cfg = true) :
    (0 < cfg.align ∧ ∃ k, cfg.align = 2 ^ k) ∧
    spansDisjoint 0 cfg.headerBytes (alignPad cfg.headerBytes cfg.align) ∧
    alignPad cfg.headerBytes cfg.align + cfg.slotCount * cfg.slotBytes ≤ cfg.pageBytes ∧
    ((cfg.slotCount * cfg.slotBytes) / cfg.slotBytes) * cfg.slotBytes = cfg.slotCount * cfg.slotBytes ∧
    ByteSec.noOverflowWindow (cfg.baseOff + 0) cfg.pageBytes cfg.totalArenaBytes := by
  unfold tvNodePageLayoutSafe at h
  have h3 := bool_and_left h
  have hMmap := mmapSubrangeSafe_sound cfg.baseOff 0 cfg.pageBytes cfg.totalArenaBytes cfg.align
    (bool_and_right h)
  have h2 := bool_and_left h3
  have hFitPage : alignPad cfg.headerBytes cfg.align + cfg.slotCount * cfg.slotBytes ≤ cfg.pageBytes :=
    of_decide_eq_true (bool_and_right h3)
  have hAlign := alignPadFits_sound cfg.headerBytes cfg.align cfg.pageBytes (bool_and_left h2)
  have hDiv := blockDivisible_reconstruct (cfg.slotCount * cfg.slotBytes) cfg.slotBytes (bool_and_right h2)
  have hDisj : spansDisjoint 0 cfg.headerBytes (alignPad cfg.headerBytes cfg.align) := by
    have hd := adjacent_aligned_spans_disjoint 0 cfg.headerBytes cfg.align hAlign.1.1
    rw [Nat.zero_add] at hd
    exact hd
  exact ⟨hAlign.1, hDisj, hFitPage, hDiv, hMmap.2.2.2⟩

theorem tvCanonicalPageCfg_certified : tvNodePageLayoutSafe tvCanonicalPageCfg = true := by
  decide

/-! ### 5. STL Retry Ceiling `r_max < h` & Exact Cleared-Denominator `RatQ` Split-Decay Series -/

/-- STL maximum speculation retries satisfy `r_max < h` whenever `1 ≤ reqLocks ≤ h`. -/
theorem stl_retry_ceiling_lt_height (reqLocks h : Nat)
    (hPos : 0 < h) (hLe : reqLocks ≤ h) :
    stlMaxSpecRetries reqLocks < h := by
  unfold stlMaxSpecRetries
  split
  · exact hPos
  · next hgt =>
    have h1 : 1 < reqLocks := Nat.lt_of_not_ge hgt
    have hsub : reqLocks - 1 < reqLocks := Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one h1) Nat.zero_lt_one
    exact Nat.lt_of_lt_of_le hsub hLe

/-- Exact positivity of `stlDecayRatio b = 2 / b` for `0 < b`. -/
theorem stlDecayRatio_pos (b : Nat) (hb : 0 < b) :
    RatQ.lt RatQ.zero (stlDecayRatio b) := by
  unfold stlDecayRatio
  split
  · rw [tvZero_lt_iff]; exact (by decide : (0 : Int) < 2)
  · next hnot => exact False.elim (hnot hb)

/-- Exact positivity of `1 - 2 / b` for branching factor `b > 2`. -/
theorem stlOneMinusDecay_pos (b : Nat) (hb : 2 < b) :
    RatQ.lt RatQ.zero (RatQ.sub RatQ.one (stlDecayRatio b)) := by
  have hb0 : 0 < b := Nat.lt_trans (by decide : 0 < 2) hb
  unfold stlDecayRatio
  split
  · rw [tvSub_pos_iff]
    show (2 : Int) * ((1 : Nat) : Int) < (1 : Int) * (b : Int)
    rw [Int.natCast_one, Int.mul_one, Int.one_mul]
    exact Int.ofNat_lt.mpr hb
  · next hnot => exact False.elim (hnot hb0)

/-- Exact geometric split-decay closed form: `(1 - 2/b) * s(h) == alpha * (1 - (2/b)^h)`. -/
theorem stl_split_decay_closed_form (alpha : RatQ) (b h : Nat) :
    RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one (stlDecayRatio b)) (stlSplitDecaySum alpha b h))
             (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ (stlDecayRatio b) h))) :=
  tvGeoSum_telescope alpha (stlDecayRatio b) h

/-- **STL Split-Decay Ceiling (`StlSplitDecayCeilingSpec`):**
    For `alpha > 0`, `b > 2`, and `1 ≤ reqLocks ≤ h`, proves both `r_max < h` AND
    the cleared-denominator strict bound `(1 - 2/b) * s(h) < alpha` (equivalently
    `s(h) < alpha / (1 - 2/b)`) for ALL tree heights `h`. -/
theorem stl_split_decay_ceiling_spec (alpha : RatQ) (b reqLocks h : Nat)
    (hAlpha : RatQ.lt RatQ.zero alpha) (hb : 2 < b)
    (hPos : 0 < h) (hLe : reqLocks ≤ h) :
    StlSplitDecayCeilingSpec (stlMaxSpecRetries reqLocks) h
      (RatQ.sub RatQ.one (stlDecayRatio b)) (stlSplitDecaySum alpha b h) alpha := by
  have hb0 : 0 < b := Nat.lt_trans (by decide : 0 < 2) hb
  exact ⟨stl_retry_ceiling_lt_height reqLocks h hPos hLe,
         tvGeoSum_strict_bound hAlpha (stlDecayRatio_pos b hb0) h⟩

/-- Explicit rational quotient form: `s(h) < alpha / (1 - 2/b)` for `alpha > 0`, `b > 2`. -/
theorem stl_split_decay_lt_ceiling_div (alpha : RatQ) (b h : Nat)
    (hAlpha : RatQ.lt RatQ.zero alpha) (hb : 2 < b) :
    RatQ.lt (stlSplitDecaySum alpha b h) (stlSplitDecayCeiling alpha b) := by
  have hb0 : 0 < b := Nat.lt_trans (by decide : 0 < 2) hb
  have hdenPos := stlOneMinusDecay_pos b hb
  have hmul : RatQ.lt (RatQ.mul (stlSplitDecaySum alpha b h) (RatQ.sub RatQ.one (stlDecayRatio b))) alpha :=
    tvLt_congr (RatQ.mul_comm_eqv _ _) (RatQ.eqv_refl alpha)
      (tvGeoSum_strict_bound hAlpha (stlDecayRatio_pos b hb0) h)
  have hdiv := (tvLt_divPos_iff_of_pos alpha (RatQ.sub RatQ.one (stlDecayRatio b))
                  (stlSplitDecaySum alpha b h) hdenPos).mpr hmul
  exact tvLt_congr (RatQ.eqv_refl _)
    (RatQ.eqv_symm (tvDivRaw_eqv_divPos alpha (RatQ.sub RatQ.one (stlDecayRatio b)) hdenPos)) hdiv

/-! ### 6. Sharpness Witnesses `W1` (Fig. `lost_write_conflict`) & `W2` (Premature Unlock) -/

/-- **Witness `W1` (`Fig. lost_write_conflict`):** Non-CoW WLS fails to overlap on `(I=1, slot=1)`
    between double-pointer write `W1` and simple write `W2`, while Timevault's expanded CoW WLS
    overlaps on `w1SharedCowLock = (1, 1)` and forces serialization. -/
theorem w1_lost_write_conflict_cow_vs_noncow :
    pathWriteSetsOverlap w1DoublePtrWrite w1SimpleWrite ∧
    inCowWls w1DoublePtrWrite w1SharedCowLock ∧
    inCowWls w1SimpleWrite w1SharedCowLock ∧
    ¬ (∃ lk, inNonCowWls w1DoublePtrWrite lk ∧ inNonCowWls w1SimpleWrite lk) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨1, Or.inr (List.Mem.head [2]), Or.inl rfl, ?_⟩
    intro hEx
    exact Nat.noConfusion hEx.1
  · exact Or.inr ⟨List.Mem.head [2], Nat.succ_lt_succ (Nat.zero_lt_succ 2)⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · intro ⟨⟨n, s⟩, h1, h2⟩
    cases h1 with
    | inl h1a =>
      cases h2 with
      | inl h2a =>
        have h01 : (0 : Nat) = 1 := h1a.1.symm.trans h2a.1
        exact Nat.noConfusion h01
      | inr h2b =>
        have hmem : (0 : Nat) ∈ ([3] : List Nat) := by
          have hn0 : n = 0 := h1a.1
          have h3 : n ∈ ([3] : List Nat) := h2b.1
          rw [hn0] at h3
          exact h3
        cases hmem with
        | tail _ ht => cases ht
    | inr h1b =>
      cases h2 with
      | inl h2a =>
        have h01 : (0 : Nat) = 1 := h1b.2.symm.trans h2a.2
        exact Nat.noConfusion h01
      | inr h2b =>
        have h12 : n ∈ ([1, 2] : List Nat) := h1b.1
        have h3 : n ∈ ([3] : List Nat) := h2b.1
        cases h3 with
        | head =>
          cases h12 with
          | tail _ h2m =>
            cases h2m with
            | tail _ hnil => cases hnil
        | tail _ ht => cases ht

/-- **Witness `W2`:** Clean CoW retains locks on replaced nodes (`true`), whereas premature
    unlock (`false`) breaks the lock-retention precondition of Lemma 1. -/
theorem w2_premature_unlock_breaks_retention :
    w2CleanRetained.lockHeldAfterCommit = true ∧
    w2BuggyUnlocked.lockHeldAfterCommit = false ∧
    w2CleanRetained.lockHeldAfterCommit ≠ w2BuggyUnlocked.lockHeldAfterCommit := by
  exact ⟨rfl, rfl, by decide⟩

end TimevaultCert.Proofs
