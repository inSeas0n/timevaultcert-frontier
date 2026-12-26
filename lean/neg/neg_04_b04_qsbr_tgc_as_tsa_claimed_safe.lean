/-
  neg_04_b04_qsbr_tgc_as_tsa_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims using QSBR-only `TGC_0` as `TSA_0` prevents version-chain UAF on `wB04`.
-/
import TimevaultCert

open TimevaultCert.BugInjection.B04

theorem neg_04_false_qsbr_tgc_as_tsa_safe : b04BuggySafe wB04 = true := by
  decide
