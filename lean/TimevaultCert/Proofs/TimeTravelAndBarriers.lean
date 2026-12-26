/-
  TimevaultCert.Proofs.TimeTravelAndBarriers — Pillar 4 Proofs (`arXiv:2611.41404` Theorems 5-8
  & Witnesses W6, W8).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core
import TimevaultCert.Spec.TimeTravelAndBarriers

namespace TimevaultCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open TimevaultCert.Spec
open TimevaultCert.Core

/-! ### 1. Theorem 5 (`theo_tt`): Exactness & Safe Traversal of `RCUTimeTravelLoad` -/

private theorem mem_desc_chain_lt_head :
    ∀ (hd : VersionEntry) (tl : List VersionEntry),
      chainStrictlyDesc (hd :: tl) →
      ∀ e, e ∈ tl → e.ts < hd.ts
  | _, [], _, _, he => by cases he
  | hd, b :: rest, ⟨hLt, hDesc⟩, e, he => by
    cases he with
    | head => exact hLt
    | tail _ hmem =>
      exact Nat.lt_trans (mem_desc_chain_lt_head b rest hDesc e hmem) hLt

private theorem tvNatLtOfBleFalse {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  cases Nat.lt_or_ge b a with
  | inl hlt => exact hlt
  | inr hle =>
    have htrue : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
    rw [h] at htrue
    exact False.elim (Bool.noConfusion htrue)

/-- Exact functional correctness of `rcuTimeTravelLoad`: on any strictly descending version chain
    containing a base entry `ts ≤ tTarget`, `rcuTimeTravelLoad` returns the unique entry `ret ∈ chain`
    with `ret.ts ≤ tTarget` maximizing `ts` among all entries `≤ tTarget` in `chain`. -/
theorem rcuTimeTravelLoad_exact :
    ∀ (chain : List VersionEntry) (tTarget : Nat),
      chainStrictlyDesc chain →
      (∃ e, e ∈ chain ∧ e.ts ≤ tTarget) →
      ∃ ret, rcuTimeTravelLoad chain tTarget = some ret ∧
             ret ∈ chain ∧ ret.ts ≤ tTarget ∧
             (∀ e, e ∈ chain → e.ts ≤ tTarget → e.ts ≤ ret.ts)
  | [], _, _, ⟨_, hmem, _⟩ => by cases hmem
  | hd :: tl, tTarget, hDesc, hEx => by
    cases hble : Nat.ble hd.ts tTarget with
    | true =>
      have hLe : hd.ts ≤ tTarget := Nat.le_of_ble_eq_true hble
      have hLoad : rcuTimeTravelLoad (hd :: tl) tTarget = some hd := by
        show (match Nat.ble hd.ts tTarget with | true => some hd | false => rcuTimeTravelLoad tl tTarget) = some hd
        rw [hble]
      refine ⟨hd, hLoad, List.Mem.head tl, hLe, ?_⟩
      intro e he _
      cases he with
      | head => exact Nat.le_refl hd.ts
      | tail _ htl => exact Nat.le_of_lt (mem_desc_chain_lt_head hd tl hDesc e htl)
    | false =>
      have hGt : tTarget < hd.ts := tvNatLtOfBleFalse hble
      have hSubDesc : chainStrictlyDesc tl := by
        cases tl with
        | nil => trivial
        | cons _ _ => exact hDesc.2
      have hSubEx : ∃ e, e ∈ tl ∧ e.ts ≤ tTarget := by
        match hEx with
        | ⟨e, hmem, hle⟩ =>
          cases hmem with
          | head => exact False.elim (Nat.not_le_of_gt hGt hle)
          | tail _ htl => exact ⟨e, htl, hle⟩
      match rcuTimeTravelLoad_exact tl tTarget hSubDesc hSubEx with
      | ⟨ret, hLoad, hMem, hRetLe, hMax⟩ =>
        have hLoadOuter : rcuTimeTravelLoad (hd :: tl) tTarget = some ret := by
          show (match Nat.ble hd.ts tTarget with | true => some hd | false => rcuTimeTravelLoad tl tTarget) = some ret
          rw [hble]
          exact hLoad
        refine ⟨ret, hLoadOuter, List.Mem.tail hd hMem, hRetLe, ?_⟩
        intro e he hELe
        cases he with
        | head => exact False.elim (Nat.not_le_of_gt hGt hELe)
        | tail _ htl => exact hMax e htl hELe

/-- **Theorem 5 (`theo_tt`, discharging Tier-1 `TimeTravelExactnessSpec`):**
    For any legal target `T_tt ∈ [TSA_i, TVis_i]` on a strictly descending version chain containing
    a base version `≤ T_tt`, `RCUTimeTravelLoad` returns the exact newest version `≤ T_tt`. -/
theorem theo_tt (chain : List VersionEntry) (tsaI tvisI tTarget : Nat)
    (hLo : tsaI ≤ tTarget) (hHi : tTarget ≤ tvisI)
    (hDesc : chainStrictlyDesc chain)
    (hHasBase : ∃ e, e ∈ chain ∧ e.ts ≤ tTarget) :
    ∃ ret, rcuTimeTravelLoad chain tTarget = some ret ∧
      TimeTravelExactnessSpec tsaI tvisI tTarget ret.ts (fun ts => ∃ v, ⟨ts, v⟩ ∈ chain) := by
  match rcuTimeTravelLoad_exact chain tTarget hDesc hHasBase with
  | ⟨ret, hLoad, hMem, hLe, hMax⟩ =>
    refine ⟨ret, hLoad, hLo, hHi, hLe, ⟨ret.val, hMem⟩, ?_⟩
    intro ts ⟨v, hvm⟩ htsLe
    exact hMax ⟨ts, v⟩ hvm htsLe

/-! ### 2. Theorem 6 (`theo_atomicity`): Wait-Free Regular (`T_tt = TVis_i`) & Time-Travel Range Atomicity -/

/-- **Theorem 6 (`theo_atomicity`):** Every key in a range query evaluated via `rcuRangeQuery`
    at common timestamp `T_tt ∈ [TSA_i, TVis_i]` (and in particular wait-free regular range
    queries at `T_tt = TVis_i`, which is always legal since `TSA_i ≤ TVis_i`) returns the exact
    newest version at `T_tt`, guaranteeing atomic range snapshots. -/
theorem theo_atomicity (chains : List (List VersionEntry)) (tsaI tvisI tTarget : Nat)
    (hLo : tsaI ≤ tTarget) (hHi : tTarget ≤ tvisI)
    (hAllDesc : ∀ ch, ch ∈ chains → chainStrictlyDesc ch)
    (hAllBase : ∀ ch, ch ∈ chains → ∃ e, e ∈ ch ∧ e.ts ≤ tTarget) :
    (rcuRangeQuery chains tTarget).length = chains.length ∧
    ∀ ch, ch ∈ chains →
      ∃ ret, rcuTimeTravelLoad ch tTarget = some ret ∧
        TimeTravelExactnessSpec tsaI tvisI tTarget ret.ts (fun ts => ∃ v, ⟨ts, v⟩ ∈ ch) := by
  refine ⟨List.length_map _, ?_⟩
  intro ch hch
  exact theo_tt ch tsaI tvisI tTarget hLo hHi (hAllDesc ch hch) (hAllBase ch hch)

/-- Regular non-time-travel range queries at `T_tt = TVis_i` never violate `[TSA_i, TVis_i]`
    whenever `TSA_i ≤ TVis_i` (wait-free, zero retries). -/
theorem regular_range_query_wait_free (chains : List (List VersionEntry)) (tsaI tvisI : Nat)
    (hChain : tsaI ≤ tvisI)
    (hAllDesc : ∀ ch, ch ∈ chains → chainStrictlyDesc ch)
    (hAllBase : ∀ ch, ch ∈ chains → ∃ e, e ∈ ch ∧ e.ts ≤ tvisI) :
    ∀ ch, ch ∈ chains →
      ∃ ret, rcuTimeTravelLoad ch tvisI = some ret ∧
        TimeTravelExactnessSpec tsaI tvisI tvisI ret.ts (fun ts => ∃ v, ⟨ts, v⟩ ∈ ch) :=
  (theo_atomicity chains tsaI tvisI tvisI hChain (Nat.le_refl tvisI) hAllDesc hAllBase).2

/-! ### 3. Theorem 7 (`theo_kv_monotonic`) & Theorem 8 (`theo_barrier`) -/

/-- **Theorem 7 (`theo_kv_monotonic`):** Single-key program-order monotonicity `T1 ≤ T2`
    across ALL 4 operation combinations (WW, RR, RW, WR). -/
theorem theo_kv_monotonic (p : SameKeyPair) : p.t1 ≤ p.t2 := by
  cases hk1 : p.k1 with
  | write =>
    cases hk2 : p.k2 with
    | write => exact Nat.le_of_lt (p.wwSerial hk1 hk2)
    | read => exact p.wrRelease hk1 hk2
  | read =>
    cases hk2 : p.k2 with
    | read => exact p.rrCorr hk1 hk2
    | write =>
      have h := p.rwBounds hk1 hk2
      rw [h.2]
      exact Nat.le_trans h.1 (Nat.le_succ p.tcBeforeSecond)

/-- **Theorem 8 (`theo_barrier`):** Every non-time-travel read after a barrier at `T_B`
    in program order occurs at a timestamp `≥ T_B`. -/
theorem theo_barrier (b : BarrierExecution) : b.tBarrier ≤ b.tReadAfter :=
  Nat.le_trans b.tcGeBarrier (Nat.le_trans b.quiescedToBarrier b.nonTtReadGeTvis)

/-- Combined Pillar-4 capstone discharging Tier-1 `KvMonoAndBarrierSpec`. -/
theorem kv_mono_and_barrier_spec (p : SameKeyPair) (b : BarrierExecution) :
    KvMonoAndBarrierSpec p.t1 p.t2 b.tBarrier b.tReadAfter :=
  ⟨theo_kv_monotonic p, theo_barrier b⟩

/-! ### 4. Sharpness Witnesses `W6` (Out-of-Window Torn Read) & `W8` (IEEE-754 Mirage) -/

/-- **Witness `W6`:** Executing a time-travel query at `T_tt = 8 > TVis_i = 5` observes
    key `k1` at `ts = 7` while missing concurrent write `ts = 7` on key `k2` (`obs = 2 < 7`). -/
theorem w6_out_of_window_tt_torn_read :
    w6OutOfWindowTorn.tvis < w6OutOfWindowTorn.tTarget ∧
    w6OutOfWindowTorn.k1ObsTs = w6OutOfWindowTorn.k2TrueAtTargetTs ∧
    w6OutOfWindowTorn.k2ObsTs < w6OutOfWindowTorn.k2TrueAtTargetTs := by
  exact ⟨by decide, rfl, by decide⟩

/-- **Witness `W8`:** Float64 rounding produces `w8FloatMirageVal ≤ w8SlaCap` while the exact
    split-decay ceiling satisfies `w8SlaCap < w8ExactCeiling`; the fail-closed outward gate
    `tvOutwardLeGate` encloses `w8ExactCeiling` and returns `TvBoundVerdict.unresolvedNumerical`. -/
theorem w8_float64_split_decay_mirage_caught :
    RatQ.le w8FloatMirageVal w8SlaCap ∧
    RatQ.lt w8SlaCap w8ExactCeiling ∧
    tvCheckBoundContains w8OutwardBound w8ExactCeiling = true ∧
    tvBoundContains w8OutwardBound w8ExactCeiling ∧
    tvOutwardLeGate w8OutwardBound w8CapBound = TvBoundVerdict.unresolvedNumerical := by
  have hCheck : tvCheckBoundContains w8OutwardBound w8ExactCeiling = true := by decide
  exact ⟨by decide, by decide, hCheck,
         tvCheckBoundContains_sound w8OutwardBound w8ExactCeiling hCheck, by decide⟩

end TimevaultCert.Proofs
