/-
  TimevaultCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
  Strictly <= 5.0% of project-owned LOC (ConstellationCoreSingle.lean v1.8.0 excluded).
  All predicates are pure declarative propositions over ConstellationCore.{RatQ, Protocol, MemLayout}
  (zero `ite` inside Props, zero calls to Tier-2 solver functions in hypotheses).
-/
import Vendor.ConstellationCoreSingle

namespace TimevaultCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

/-- P1 (Lemma 1): Every node in a non-aborted write's path write set is unreplaced (newest version). -/
def CowNewestNodeSpec {Node : Type}
    (inPws : Node → Prop) (replaced : Node → Prop) : Prop :=
  ∀ n, inPws n → ¬ replaced n

/-- P1 (Lemma 2): Atomic subtree visibility across the single `rcu_store` linearization point `tStore`. -/
def AtomicSubtreeInstallSpec {Mod : Type}
    (visibleAt : Nat → Mod → Prop) (tStore : Nat) : Prop :=
  (∀ t m, t < tStore → ¬ visibleAt t m) ∧
  (∀ t m, tStore ≤ t → visibleAt t m)

/-- P1 (Lemma 3): Overlapping path write sets share a CoW write lock and strictly serialize. -/
def WriteConflictSerialSpec {Lock : Type}
    (wls1 wls2 : Lock → Prop) (t1 t2 : Nat) : Prop :=
  (∃ lk, wls1 lk ∧ wls2 lk) ∧ (t1 < t2 ∨ t2 < t1)

/-- P1 (Sec. STL): Speculative retry bound `rMax < h` and geometric split-decay ceiling `s(h) < alpha / (1 - 2/b)`. -/
def StlSplitDecayCeilingSpec (rMax h : Nat) (decayOneMinusQ splitSum alpha : RatQ) : Prop :=
  rMax < h ∧ RatQ.lt (RatQ.mul decayOneMinusQ splitSum) alpha

/-- P2 (Lemma 4): Every concurrent `W_Above` path replacement preserves routing destination `I_cur`. -/
def EquivReadPathSpec {Node : Type} (routeBefore routeAfter : Node → Node) (root iCur : Node) : Prop :=
  routeBefore root = iCur ∧ routeAfter root = iCur

/-- P2 (Lemma 5, Thms 1-2): Disjoint-write tree commutativity, global TSO, and RMW age `T_RW - 1`. -/
def GlobalTsoAndRmwSpec {Key Val : Type}
    (after12 after21 : Key → Val) (tRmw tRead : Nat) : Prop :=
  (∀ k, after12 k = after21 k) ∧ (0 < tRmw → tRead + 1 = tRmw)

/-- P3 (Lemma 6, Thms 3-4): 5-timestamp MV-RCU chain and cross-thread safe GC floor `TGC_k <= TSA_i <= TVis_i`. -/
def MvRcuVisibilityAndSafeGcSpec (tgcK tgcI tsaI tvisI tpI tc : Nat) : Prop :=
  tgcI ≤ tsaI ∧ tsaI ≤ tvisI ∧ tvisI ≤ tpI ∧ tpI ≤ tc ∧ tgcK ≤ tsaI

/-- P4 (Thms 5-6): Time-travel load at `T_tt ∈ [TSA_i, TVis_i]` returns the exact newest version `<= T_tt`. -/
def TimeTravelExactnessSpec (tsaI tvisI tTarget retTs : Nat) (hasVersionAt : Nat → Prop) : Prop :=
  tsaI ≤ tTarget ∧ tTarget ≤ tvisI ∧
  retTs ≤ tTarget ∧ hasVersionAt retTs ∧
  (∀ ts, hasVersionAt ts → ts ≤ tTarget → ts ≤ retTs)

/-- P4 (Thms 7-8): Single-key program-order monotonicity `t1 <= t2` and post-barrier read floor `tB <= tAfter`. -/
def KvMonoAndBarrierSpec (t1 t2 tBarrier tAfter : Nat) : Prop :=
  t1 ≤ t2 ∧ tBarrier ≤ tAfter

/-- P4/P5 (B08): Fail-closed 3-way outward rational bound gate soundness. -/
def OutwardBoundGateSpec (loL hiL loR hiR lhs rhs : RatQ)
    (certValid certInvalid : Prop) : Prop :=
  (RatQ.le loL lhs ∧ RatQ.le lhs hiL) →
  (RatQ.le loR rhs ∧ RatQ.le rhs hiR) →
  (certValid → RatQ.le lhs rhs) ∧
  (certInvalid → RatQ.lt rhs lhs) ∧
  ¬ (certValid ∧ certInvalid)

/-- P5 (Anti-Goodhart Dual TCB): Ex-vendor Tier-1 `<= 5%` strictly dominates inclusive TCB. -/
def DualTcbDominanceSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end TimevaultCert.Spec
