/-
  neg_01_b01_non_cow_wls_claimed_no_lost_write — Negative Control (MUST FAIL with rc=1).
  Falsely claims non-CoW WLS is safe on Fig. `lost_write_conflict` witness `wB01`.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B01

theorem neg_01_false_non_cow_wls_safe : b01BuggySafe wB01 = true := by
  decide
