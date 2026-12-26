/-
  TimevaultCert.BugInjection.B03_PreLockTcIncrement — BugCert Disproof B03 (Theorem 1 / W3)
  Refutes acquiring global `TC` timestamp BEFORE lock acquisition: `W1` (`ts=1`) installs after
  `W2` (`ts=2`), leaving `val=100 ≠ 200` and inverting Global TSO.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.GlobalTsoAndPaths

namespace TimevaultCert.BugInjection.B03

open ConstellationCore.BugCert
open TimevaultCert.Spec

def wB03 : PreLockTsoWitness := w3PreLockInversion

/-- Clean post-lock `TC` assignment aligns installation order with timestamp order (`ts1 < ts2` -> `inst1 < inst2`). -/
def b03CleanSafe (w : PreLockTsoWitness) : Bool :=
  let cleanInst1 := if w.w1Ts < w.w2Ts then w.w1Ts else w.w2Ts + 1
  let cleanInst2 := if w.w1Ts < w.w2Ts then w.w2Ts else w.w1Ts
  let finalV := if cleanInst1 < cleanInst2 then w.w2Val else w.w1Val
  decide (finalV = tsoExpectedVal w)

/-- Buggy pre-lock `TC` assignment installs using unaligned `w1InstallTick`/`w2InstallTick`. -/
def b03BuggySafe (w : PreLockTsoWitness) : Bool :=
  decide (physicalFinalVal w = tsoExpectedVal w)

theorem b03_clean_safe_on_wB03 : b03CleanSafe wB03 = true := by decide
theorem b03_buggy_unsafe_on_wB03 : b03BuggySafe wB03 = false := by decide

theorem b03_nonvacuous_clean_ne_buggy : b03CleanSafe ≠ b03BuggySafe :=
  clean_ne_buggy_of_bool_witness b03CleanSafe b03BuggySafe wB03
    b03_clean_safe_on_wB03 b03_buggy_unsafe_on_wB03

theorem b03_buggy_not_safe : ¬ (b03BuggySafe wB03 = true) :=
  buggy_not_safe_of_bool b03BuggySafe wB03 b03_buggy_unsafe_on_wB03

theorem b03_buggy_refutes_global_tso : ¬ (∀ x, b03BuggySafe x = true) :=
  disproof_forall_bool b03BuggySafe wB03 b03_buggy_unsafe_on_wB03

end TimevaultCert.BugInjection.B03
