/-
  neg_08_b08_float_mirage_claimed_certified_valid — Negative Control (MUST FAIL with rc=1).
  Falsely claims the fail-closed outward bound gate certifies the IEEE-754 float64 split-decay
  mirage `w8OutwardBound` as `certifiedValid` (it returns `unresolvedNumerical`).
-/
import TimevaultCert

open TimevaultCert.Core
open TimevaultCert.Spec

theorem neg_08_false_float_mirage_certified :
    tvOutwardLeGate w8OutwardBound w8CapBound = TvBoundVerdict.certifiedValid := by
  decide
