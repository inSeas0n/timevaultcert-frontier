/-
  neg_06_b06_out_of_window_tt_claimed_atomic — Negative Control (MUST FAIL with rc=1).
  Falsely claims an out-of-window time-travel read (`T_tt = 8 > TVis = 5`) is atomic on `wB06`.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B06

theorem neg_06_false_out_of_window_tt_atomic : b06BuggySafe wB06 = true := by
  decide
