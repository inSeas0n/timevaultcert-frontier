/-
  TimevaultCert.BugInjection.B08_FloatSplitDecayMirage — BugCert Disproof B08 (STL Ceiling / W8)
  Refutes naive IEEE-754 float64 SLA threshold certification of STL split-decay ceiling:
  downward rounding produces `fl_val <= cap` even though exact `exact_val > cap`; the fail-closed
  outward rational bound gate `tvOutwardLeGate` returns `UNRESOLVED_NUMERICAL` and blocks the mirage.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Core
import TimevaultCert.Spec.TimeTravelAndBarriers

namespace TimevaultCert.BugInjection.B08

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.BugCert
open TimevaultCert.Core
open TimevaultCert.Spec

structure FloatMirageInput where
  exactVal : RatQ
  floatApprox : RatQ
  slaCap : RatQ
  outwardBound : TvOutwardBound

def wB08 : FloatMirageInput :=
  { exactVal := w8ExactCeiling
    floatApprox := w8FloatMirageVal
    slaCap := w8SlaCap
    outwardBound := w8OutwardBound }

/-- Clean fail-closed outward gate: accepts ONLY when `hi <= cap`, which implies true `exactVal <= cap`. -/
def b08CleanSafe (x : FloatMirageInput) : Bool :=
  let capB : TvOutwardBound := ⟨x.slaCap, x.slaCap, RatQ.le_refl x.slaCap⟩
  if tvOutwardLeGate x.outwardBound capB == TvBoundVerdict.certifiedValid then
    RatQ.bleRat x.exactVal x.slaCap
  else
    true

/-- Buggy naive float64 check: accepts whenever `floatApprox <= slaCap` even when `exactVal > slaCap`. -/
def b08BuggySafe (x : FloatMirageInput) : Bool :=
  if RatQ.bleRat x.floatApprox x.slaCap then
    RatQ.bleRat x.exactVal x.slaCap
  else
    true

theorem b08_clean_safe_on_wB08 : b08CleanSafe wB08 = true := by decide
theorem b08_buggy_unsafe_on_wB08 : b08BuggySafe wB08 = false := by decide

theorem b08_nonvacuous_clean_ne_buggy : b08CleanSafe ≠ b08BuggySafe :=
  clean_ne_buggy_of_bool_witness b08CleanSafe b08BuggySafe wB08
    b08_clean_safe_on_wB08 b08_buggy_unsafe_on_wB08

theorem b08_buggy_not_safe : ¬ (b08BuggySafe wB08 = true) :=
  buggy_not_safe_of_bool b08BuggySafe wB08 b08_buggy_unsafe_on_wB08

theorem b08_buggy_refutes_float_ceiling : ¬ (∀ x, b08BuggySafe x = true) :=
  disproof_forall_bool b08BuggySafe wB08 b08_buggy_unsafe_on_wB08

end TimevaultCert.BugInjection.B08
