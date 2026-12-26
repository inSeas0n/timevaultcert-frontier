/-
  TimevaultCert.BugInjection.B05_IllegalGcBlockerRollback — BugCert Disproof B05 (Theorem 4 / W5)
  Refutes inserting an illegal GC blocker `b < TSA_k`: lowers `TSA` below `oldTsa`, breaking
  `TSA` monotonicity and violating safe GC preconditions.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Core
import TimevaultCert.Spec.MvRcuAndSafeGc

namespace TimevaultCert.BugInjection.B05

open ConstellationCore.BugCert
open TimevaultCert.Core
open TimevaultCert.Spec

def wB05 : IllegalBlockerWitness := w5IllegalBlocker

/-- Clean MV-RCU rejects blockers `< oldTsa` (clamping/filtering illegal blockers so `TSA` stays monotone). -/
def b05CleanSafe (w : IllegalBlockerWitness) : Bool :=
  let cleanBlockers := if w.oldTsa ≤ w.illegalBlocker then [w.illegalBlocker] else []
  let newTsa := tvMinWithList (Nat.max w.oldTsa w.minTvis) cleanBlockers
  decide (w.oldTsa ≤ newTsa)

/-- Buggy MV-RCU accepts arbitrary blocker `w.illegalBlocker` without checking `oldTsa ≤ b`. -/
def b05BuggySafe (w : IllegalBlockerWitness) : Bool :=
  let newTsa := tvMinWithList w.minTvis [w.illegalBlocker]
  decide (w.oldTsa ≤ newTsa)

theorem b05_clean_safe_on_wB05 : b05CleanSafe wB05 = true := by decide
theorem b05_buggy_unsafe_on_wB05 : b05BuggySafe wB05 = false := by decide

theorem b05_nonvacuous_clean_ne_buggy : b05CleanSafe ≠ b05BuggySafe :=
  clean_ne_buggy_of_bool_witness b05CleanSafe b05BuggySafe wB05
    b05_clean_safe_on_wB05 b05_buggy_unsafe_on_wB05

theorem b05_buggy_not_safe : ¬ (b05BuggySafe wB05 = true) :=
  buggy_not_safe_of_bool b05BuggySafe wB05 b05_buggy_unsafe_on_wB05

theorem b05_buggy_refutes_tsa_mono : ¬ (∀ x, b05BuggySafe x = true) :=
  disproof_forall_bool b05BuggySafe wB05 b05_buggy_unsafe_on_wB05

end TimevaultCert.BugInjection.B05
