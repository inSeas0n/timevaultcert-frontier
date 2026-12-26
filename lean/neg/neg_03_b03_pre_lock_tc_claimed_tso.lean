/-
  neg_03_b03_pre_lock_tc_claimed_tso — Negative Control (MUST FAIL with rc=1).
  Falsely claims pre-lock `TC` increment preserves Global TSO on `wB03` (`100 = 200`).
-/
import TimevaultCert

open TimevaultCert.BugInjection.B03

theorem neg_03_false_pre_lock_tc_tso : b03BuggySafe wB03 = true := by
  decide
