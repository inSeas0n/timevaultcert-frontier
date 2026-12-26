/-
  neg_07_b07_twl_claimed_gc_live — Negative Control (MUST FAIL with rc=1).
  Falsely claims recording `TP_i := TWL_i` instead of `TC_i` keeps GC live with a read-only thread.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B07

theorem neg_07_false_twl_gc_live : b07BuggySafe wB07 = true := by
  decide
