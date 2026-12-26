/-
  TimevaultCert.BugInjection.B01_NonCowWlsLostWrite — BugCert Disproof B01 (Fig. `lost_write_conflict`)
  Refutes traditional non-CoW WLS under CoW/RCU: double-pointer write `W1` copies internal node `I`
  without locking `L2`'s child slot, allowing concurrent simple write `W2` to be lost.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.StlAndCowLocking

namespace TimevaultCert.BugInjection.B01

open ConstellationCore.BugCert
open TimevaultCert.Spec

structure CowConflictInput where
  w1ReplacesI : Bool
  w1Slot : Nat
  w2InstallAtI : Bool
  w2Slot : Nat

def wB01 : CowConflictInput := ⟨true, 0, true, 1⟩

/-- Clean expanded CoW WLS check: `W1` replacing `I` locks ALL child slots in `I`, serializing `W2`. -/
def b01CleanSafe (x : CowConflictInput) : Bool :=
  if x.w1ReplacesI && x.w2InstallAtI then true
  else decide (x.w1Slot = x.w2Slot)

/-- Buggy non-CoW WLS check: only locks `(I, w1Slot)`, missing `(I, w2Slot)` when `w1Slot ≠ w2Slot`. -/
def b01BuggySafe (x : CowConflictInput) : Bool :=
  decide (x.w1Slot = x.w2Slot)

theorem b01_clean_safe_on_wB01 : b01CleanSafe wB01 = true := by decide
theorem b01_buggy_unsafe_on_wB01 : b01BuggySafe wB01 = false := by decide

theorem b01_nonvacuous_clean_ne_buggy : b01CleanSafe ≠ b01BuggySafe :=
  clean_ne_buggy_of_bool_witness b01CleanSafe b01BuggySafe wB01
    b01_clean_safe_on_wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_not_safe : ¬ (b01BuggySafe wB01 = true) :=
  buggy_not_safe_of_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

theorem b01_buggy_refutes_cow_wls : ¬ (∀ x, b01BuggySafe x = true) :=
  disproof_forall_bool b01BuggySafe wB01 b01_buggy_unsafe_on_wB01

end TimevaultCert.BugInjection.B01
