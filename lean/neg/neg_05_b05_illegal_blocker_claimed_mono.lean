/-
  neg_05_b05_illegal_blocker_claimed_mono — Negative Control (MUST FAIL with rc=1).
  Falsely claims an illegal GC blocker `b = 2 < TSA = 5` preserves `TSA` monotonicity on `wB05`.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B05

theorem neg_05_false_illegal_blocker_mono : b05BuggySafe wB05 = true := by
  decide
