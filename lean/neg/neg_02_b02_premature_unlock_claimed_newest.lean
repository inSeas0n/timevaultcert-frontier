/-
  neg_02_b02_premature_unlock_claimed_newest — Negative Control (MUST FAIL with rc=1).
  Falsely claims prematurely unlocking replaced-node locks preserves newest-node safety on `wB02`.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B02

theorem neg_02_false_premature_unlock_safe : b02BuggySafe wB02 = true := by
  decide
