/-
  TimevaultCert.Proofs.CompositionalSafety — Pillar 5 Proofs (TV09, TV10 Dual-TCB,
  `ConstellationCore.CertComb`, `PairwiseWitness` W1-W8 separation & `WireJson` LF hygiene).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core
import TimevaultCert.Spec.CompositionalSafety

namespace TimevaultCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open TimevaultCert.Spec
open TimevaultCert.Core

/-! ### 1. Multi-Constraint Compositional Checkers (`ConstellationCore.CertComb`) -/

theorem tvCheckAllUpperBounds_sound (vals caps : List RatQ)
    (h : tvCheckAllUpperBounds vals caps = true) :
    vals.length = caps.length ∧
    ∀ (i : Nat) (hv : i < vals.length) (hc : i < caps.length),
      RatQ.le vals[i] caps[i] := by
  have hz := checkAllZip_sound RatQ.bleRat vals caps h
  refine ⟨hz.1, fun i hv hc => (RatQ.bleRat_iff vals[i] caps[i]).mp (hz.2 i hv hc)⟩

theorem tvCheckAllMarginSeparations_sound (gap : RatQ) (pairs : List (RatQ × RatQ))
    (h : tvCheckAllMarginSeparations gap pairs = true) :
    ∀ p, p ∈ pairs → RatQ.le (RatQ.add p.1 gap) p.2 :=
  checkAllMargins_sound gap pairs h

/-! ### 2. TV09 — Compositional 5-Pillar Safety (Eliminating All 8 Defect Classes Simultaneously) -/

theorem tv09_compositional_five_pillar_safety
    (g1 g2 g3 g4 g5 g6 g7 g8 f1 f2 f3 f4 f5 f6 f7 f8 : Prop)
    (h1 : g1 → ¬ f1) (h2 : g2 → ¬ f2) (h3 : g3 → ¬ f3) (h4 : g4 → ¬ f4)
    (h5 : g5 → ¬ f5) (h6 : g6 → ¬ f6) (h7 : g7 → ¬ f7) (h8 : g8 → ¬ f8)
    (hall : g1 ∧ g2 ∧ g3 ∧ g4 ∧ g5 ∧ g6 ∧ g7 ∧ g8) :
    ¬ (f1 ∨ f2 ∨ f3 ∨ f4 ∨ f5 ∨ f6 ∨ f7 ∨ f8) := by
  intro hf
  rcases hall with ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8⟩
  rcases hf with hf1 | hf2 | hf3 | hf4 | hf5 | hf6 | hf7 | hf8
  · exact h1 hg1 hf1
  · exact h2 hg2 hf2
  · exact h3 hg3 hf3
  · exact h4 hg4 hf4
  · exact h5 hg5 hf5
  · exact h6 hg6 hf6
  · exact h7 hg7 hf7
  · exact h8 hg8 hf8

/-! ### 3. TV10 — Anti-Goodhart Dual-TCB Dominance & Gaming Witness -/

/-- TV10 (Discharging Tier-1 `DualTcbDominanceSpec`): Ex-vendor `<= 5%` strictly dominates
    inclusive `<= 5%` for any vendored canon size (including `6,392`-line `ConstellationCore v1.8.0`). -/
theorem tv10_dual_tcb_dominance (tier1 owned vendor : Nat) :
    DualTcbDominanceSpec tier1 owned vendor := by
  intro hEx
  have hAdd : 5 * owned ≤ 5 * (owned + vendor) :=
    Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor)
  exact Nat.le_trans hEx hAdd

/-- Anti-Goodhart sharpness witness: `tvTcbGamingWitness` (`tier1 = 200`, `owned = 1000`, `vendor = 6392`)
    passes inclusive `<= 5%` (`20000 <= 36960`) yet fails ex-vendor `<= 5%` (`20000 > 5000`). -/
theorem tv10_anti_goodhart_gaming_detected :
    tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.fullRepoLoc ∧
    ¬ (tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.projectOwnedLoc) := by
  exact ⟨by decide, by decide⟩

/-! ### 4. Pairwise W1-W8 Separation via `ConstellationCore.PairwiseWitness` -/

theorem pairwise_w1_to_w8_cert_ok :
    checkWitnessCert tvTagMatchesId tvStrictIdLt tvW1ToW8Tags tvW1ToW8Ids = true := by
  decide

/-- Every pair `(i < j)` among witnesses `W1..W8` has strictly distinct `defectId`,
    proved via `ConstellationCore.PairwiseWitness.witness_pairwise_lift`. -/
theorem pairwise_w1_to_w8_strictly_distinct :
    ∀ (i j : Nat) (hi : i < tvW1ToW8Tags.length) (hj : j < tvW1ToW8Tags.length),
      i < j → tvW1ToW8Tags[i].defectId < tvW1ToW8Tags[j].defectId := by
  refine witness_pairwise_lift tvTagMatchesId tvStrictIdLt
    (fun a b => a.defectId < b.defectId) tvW1ToW8Tags tvW1ToW8Ids pairwise_w1_to_w8_cert_ok ?_
  intro f1 f2 s1 s2 hv1 hv2 hp
  have h1 : f1.defectId = s1 := (of_decide_eq_true hv1).1
  have h2 : f2.defectId = s2 := (of_decide_eq_true hv2).1
  have hlt : s1 < s2 := Nat.le_of_ble_eq_true hp
  rw [h1, h2]
  exact hlt

/-! ### 5. `ConstellationCore.WireJson` LF Hygiene Certificate -/

theorem timevault_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

end TimevaultCert.Proofs
