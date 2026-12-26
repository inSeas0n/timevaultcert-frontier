/-
  TimevaultCert.Spec.CompositionalSafety — Pillar 5 Spec (TV09, TV10 Dual-TCB & W1-W8 Separation)
  Actively consumes `ConstellationCore.{CertComb, PairwiseWitness, RatQ}`.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core

namespace TimevaultCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.PairwiseWitness

/-! ### 1. Multi-Constraint Compositional Checkers (`ConstellationCore.CertComb`) -/

def tvCheckAllUpperBounds (vals caps : List RatQ) : Bool :=
  checkAllZip RatQ.bleRat vals caps

def tvCheckAllMarginSeparations (gap : RatQ) (pairs : List (RatQ × RatQ)) : Bool :=
  checkAllMargins gap pairs

/-! ### 2. TV10 — Anti-Goodhart Dual-TCB Gaming Witness (ConstellationCore v1.8.0: 6,392 raw lines) -/

structure DualTcbCount where
  tier1Loc : Nat
  projectOwnedLoc : Nat
  vendorCanonLoc : Nat

def DualTcbCount.fullRepoLoc (c : DualTcbCount) : Nat :=
  c.projectOwnedLoc + c.vendorCanonLoc

/-- Concrete gaming witness: 200-LOC Tier-1 spec in a 1,000-LOC project (`20% > 5%`) looks like
    `2.70% <= 5%` if vendored `ConstellationCore v1.8.0` (`6,392` lines) is improperly included. -/
def tvTcbGamingWitness : DualTcbCount :=
  { tier1Loc := 200
    projectOwnedLoc := 1000
    vendorCanonLoc := 6392 }

/-! ### 3. Distinctness Tags for `W1..W8` (`ConstellationCore.PairwiseWitness`) -/

structure TvDefectWitnessTag where
  defectId : Nat
  pillarId : Nat
deriving DecidableEq, Repr

def tvW1ToW8Tags : List TvDefectWitnessTag :=
  [ ⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 2⟩, ⟨4, 3⟩, ⟨5, 3⟩, ⟨6, 4⟩, ⟨7, 3⟩, ⟨8, 4⟩ ]

def tvW1ToW8Ids : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

def tvTagMatchesId (tag : TvDefectWitnessTag) (expectedId : Nat) : Bool :=
  decide (tag.defectId = expectedId ∧ 1 ≤ tag.pillarId ∧ tag.pillarId ≤ 4)

def tvStrictIdLt (a b : Nat) : Bool :=
  Nat.ble (a + 1) b

end TimevaultCert.Spec
