/-
  TimevaultCert.Spec.TimeTravelAndBarriers — Pillar 4 Models & Witnesses W6, W8 (`arXiv:2611.41404`)
  Formalizes `RCUTimeTravelLoad` (`Theorem 5`), atomic point & range queries (`Theorem 6`),
  single-key program-order monotonicity across WW/RR/RW/WR (`Theorem 7`), barrier quiescing
  (`Theorem 8`), plus `W6` out-of-window torn read and `W8` IEEE-754 split-decay mirage witnesses.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core

namespace TimevaultCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open TimevaultCert.Core

/-! ### 1. Version Chain & `RCUTimeTravelLoad` (`Theorem 5` & `Theorem 6`) -/

/-- One version entry `(ts, val)` in a Timevault node's singly-linked version chain. -/
structure VersionEntry where
  ts : Nat
  val : Nat
deriving DecidableEq, Repr

/-- Strict descending order on a version chain (head is newest, tail descends to older ancestors). -/
def chainStrictlyDesc : List VersionEntry → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b.ts < a.ts ∧ chainStrictlyDesc (b :: rest)

/-- Verbatim `RCUTimeTravelLoad()` traversal (`arXiv:2611.41404` Sec. "Time-Travel Queries"):
    walks down `ancestor_node` skipping entries with `ts > tTarget`, returning the first entry
    with `ts ≤ tTarget`. -/
def rcuTimeTravelLoad : List VersionEntry → Nat → Option VersionEntry
  | [], _ => none
  | e :: rest, tTarget =>
    match Nat.ble e.ts tTarget with
    | true => some e
    | false => rcuTimeTravelLoad rest tTarget

/-- Every ancestor link traversed by `rcuTimeTravelLoad` has child timestamp `> tTarget ≥ TSA_i`,
    so `theo_safe_gc` guarantees zero UAF during traversal. -/
def allSkippedAbove (chain : List VersionEntry) (tTarget : Nat) : Prop :=
  ∀ e, e ∈ chain → rcuTimeTravelLoad chain tTarget = some e →
    ∀ a, a ∈ chain → e.ts < a.ts → tTarget < a.ts

/-- Range snapshot over a finite list of key version chains evaluated at a common `tTarget`. -/
def rcuRangeQuery (chains : List (List VersionEntry)) (tTarget : Nat) : List (Option VersionEntry) :=
  chains.map (fun ch => rcuTimeTravelLoad ch tTarget)

/-! ### 2. Single-Key Program-Order Monotonicity (`Theorem 7`) & Barriers (`Theorem 8`) -/

inductive KvOpKind where
  | read
  | write
deriving DecidableEq, Repr

/-- Program-order pair of non-time-travel point operations on the same kv-pair. -/
structure SameKeyPair where
  k1 : KvOpKind
  k2 : KvOpKind
  t1 : Nat
  t2 : Nat
  tvis : Nat
  tcBeforeSecond : Nat
  -- Constraints guaranteed by Timevault's synchronization & C/LLVM CoRR memory model:
  wwSerial : k1 = .write → k2 = .write → t1 < t2
  rrCorr : k1 = .read → k2 = .read → t1 ≤ t2
  rwBounds : k1 = .read → k2 = .write → t1 ≤ tcBeforeSecond ∧ t2 = tcBeforeSecond + 1
  wrRelease : k1 = .write → k2 = .read → t1 ≤ t2

/-- Barrier operation state (`Theorem 8`): reads `tBPrime ≥ tBarrier` from `TC`, then loops
    `TryQuiesce()` until `tvisAfter ≥ tBPrime`; any subsequent non-TT read occurs at `tRead ≥ tvisAfter`. -/
structure BarrierExecution where
  tBarrier : Nat
  tBPrime : Nat
  tvisAfter : Nat
  tReadAfter : Nat
  tcGeBarrier : tBarrier ≤ tBPrime
  quiescedToBarrier : tBPrime ≤ tvisAfter
  nonTtReadGeTvis : tvisAfter ≤ tReadAfter

/-! ### 3. Concrete Sharpness Witnesses `W6` (Out-of-Window Torn Read) & `W8` (Float64 Mirage) -/

/-- `W6`: Thread `i` has `TVis_i = 5`, but illegally executes a time-travel range query at
    `T_tt = 8 > TVis_i = 5`. A concurrent write at `T_W = 7` modified keys `k1` and `k2`;
    key `k1` already became visible (`val = 70` at `ts = 7`) while key `k2` is not yet visible
    (`val = 20` at `ts = 2` instead of `70` at `ts = 7`), producing a torn range read! -/
structure OutOfWindowTtWitness where
  tvis : Nat
  tTarget : Nat
  k1ObsTs : Nat
  k2ObsTs : Nat
  k2TrueAtTargetTs : Nat

def w6OutOfWindowTorn : OutOfWindowTtWitness :=
  { tvis := 5
    tTarget := 8
    k1ObsTs := 7
    k2ObsTs := 2
    k2TrueAtTargetTs := 7 }

/-- `W8`: IEEE-754 float64 split-decay / retry-budget rounding mirage.
    For `alpha = 6 / 100` (`0.06`), branching factor `b = 64`, height `h = 4`, exact split-decay
    ceiling `alpha / (1 - 2/b) = (6/100) / (62/64) = 192 / 3100 = 48 / 775`.
    Suppose an SLA cap is `cap = 48 / 775 - 1 / 10^16` (just below exact ceiling `48 / 775`).
    A float64 approximation rounds downward by `2 / 10^16` to `fl_val < cap`, falsely claiming
    `fl_val <= cap` even though exact `exact_val > cap`!
    The fail-closed outward bound `[fl_val - pad, fl_val + pad]` encloses `exact_val` and returns
    `TvBoundVerdict.unresolvedNumerical`. -/
def w8ExactCeiling : RatQ := ⟨48, 775, by decide⟩
def w8SlaCap : RatQ := RatQ.sub w8ExactCeiling ⟨1, 10000000000000000, by decide⟩
def w8FloatMirageVal : RatQ := RatQ.sub w8ExactCeiling ⟨2, 10000000000000000, by decide⟩
def w8RoundPad : RatQ := ⟨4, 10000000000000000, by decide⟩

def w8OutwardBound : TvOutwardBound :=
  { lo := RatQ.sub w8FloatMirageVal w8RoundPad
    hi := RatQ.add w8FloatMirageVal w8RoundPad
    valid := by decide }

def w8CapBound : TvOutwardBound :=
  { lo := w8SlaCap
    hi := w8SlaCap
    valid := RatQ.le_refl w8SlaCap }

end TimevaultCert.Spec
