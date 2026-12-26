/-
  TimevaultCert.BugInjection.B07_TwlStallsReadOnlyGc — BugCert Disproof B07 (Sec. QSBR Impl / W7)
  Refutes recording `TP_i := TWL_i` (timestamp of thread `i`'s last write) instead of `TC_i`:
  a single read-only thread (`TWL_1 = 0`) pins `TVis = min(100, 0) = 0` and stalls GC forever.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.MvRcuAndSafeGc

namespace TimevaultCert.BugInjection.B07

open ConstellationCore.BugCert
open TimevaultCert.Spec

def wB07 : TwlStallWitness := w7TwlStall

/-- Clean `TryQuiesce()` sets `TP_i := TC_i` for every thread (including read-only threads),
    advancing `TVis = min(TC, TC) = TC > 0` whenever `TC > 0`. -/
def b07CleanSafe (w : TwlStallWitness) : Bool :=
  if 0 < w.globalTc then decide (0 < Nat.min w.globalTc w.globalTc) else true

/-- Buggy `TryQuiesce()` sets `TP_i := TWL_i`, stalling `TVis = min(writerTwl, readerTwl) = 0`. -/
def b07BuggySafe (w : TwlStallWitness) : Bool :=
  if 0 < w.globalTc then decide (0 < Nat.min w.writerTwl w.readerTwl) else true

theorem b07_clean_safe_on_wB07 : b07CleanSafe wB07 = true := by decide
theorem b07_buggy_unsafe_on_wB07 : b07BuggySafe wB07 = false := by decide

theorem b07_nonvacuous_clean_ne_buggy : b07CleanSafe ≠ b07BuggySafe :=
  clean_ne_buggy_of_bool_witness b07CleanSafe b07BuggySafe wB07
    b07_clean_safe_on_wB07 b07_buggy_unsafe_on_wB07

theorem b07_buggy_not_safe : ¬ (b07BuggySafe wB07 = true) :=
  buggy_not_safe_of_bool b07BuggySafe wB07 b07_buggy_unsafe_on_wB07

theorem b07_buggy_refutes_gc_liveness : ¬ (∀ x, b07BuggySafe x = true) :=
  disproof_forall_bool b07BuggySafe wB07 b07_buggy_unsafe_on_wB07

end TimevaultCert.BugInjection.B07
