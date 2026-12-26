/-
  TimevaultCert.BugInjection.B06_OutOfWindowTimeTravel — BugCert Disproof B06 (Theorems 5-6 / W6)
  Refutes executing time-travel queries at `T_tt > TVis_i` without quiescing/retrying: produces
  a torn range read observing a write at `T_W = 7` on key `k1` while missing it on key `k2`.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.TimeTravelAndBarriers

namespace TimevaultCert.BugInjection.B06

open ConstellationCore.BugCert
open TimevaultCert.Spec

def wB06 : OutOfWindowTtWitness := w6OutOfWindowTorn

/-- Clean time-travel gate enforces `tTarget ≤ tvis` (retrying after `TryQuiesce()` if violated),
    guaranteeing atomic range visibility whenever executed. -/
def b06CleanSafe (w : OutOfWindowTtWitness) : Bool :=
  if w.tTarget ≤ w.tvis then decide (w.k2ObsTs = w.k2TrueAtTargetTs) else true

/-- Buggy ungated time-travel query executes even when `tTarget > tvis`, returning torn snapshot. -/
def b06BuggySafe (w : OutOfWindowTtWitness) : Bool :=
  decide (w.k2ObsTs = w.k2TrueAtTargetTs)

theorem b06_clean_safe_on_wB06 : b06CleanSafe wB06 = true := by decide
theorem b06_buggy_unsafe_on_wB06 : b06BuggySafe wB06 = false := by decide

theorem b06_nonvacuous_clean_ne_buggy : b06CleanSafe ≠ b06BuggySafe :=
  clean_ne_buggy_of_bool_witness b06CleanSafe b06BuggySafe wB06
    b06_clean_safe_on_wB06 b06_buggy_unsafe_on_wB06

theorem b06_buggy_not_safe : ¬ (b06BuggySafe wB06 = true) :=
  buggy_not_safe_of_bool b06BuggySafe wB06 b06_buggy_unsafe_on_wB06

theorem b06_buggy_refutes_tt_atomicity : ¬ (∀ x, b06BuggySafe x = true) :=
  disproof_forall_bool b06BuggySafe wB06 b06_buggy_unsafe_on_wB06

end TimevaultCert.BugInjection.B06
