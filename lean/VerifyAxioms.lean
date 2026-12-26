/-
  VerifyAxioms — Exhaustive `#guard_msgs` Axiom Audit Across All Project-Owned Public Theorems
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import TimevaultCert

/-- info: 'TimevaultCert.BugInjection.tv_all_eight_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.tv_all_eight_bug_slots_verified

/-- info: 'TimevaultCert.BugInjection.tv_all_eight_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.tv_all_eight_bugs_disproved

/-- info: 'TimevaultCert.BugInjection.tv_all_eight_nonvacuous_separated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.tv_all_eight_nonvacuous_separated

/-- info: 'TimevaultCert.BugInjection.B01.b01_clean_safe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B01.b01_clean_safe_on_wB01

/-- info: 'TimevaultCert.BugInjection.B01.b01_buggy_unsafe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B01.b01_buggy_unsafe_on_wB01

/-- info: 'TimevaultCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B01.b01_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B01.b01_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B01.b01_buggy_refutes_cow_wls' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B01.b01_buggy_refutes_cow_wls

/-- info: 'TimevaultCert.BugInjection.B02.b02_clean_safe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B02.b02_clean_safe_on_wB02

/-- info: 'TimevaultCert.BugInjection.B02.b02_buggy_unsafe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B02.b02_buggy_unsafe_on_wB02

/-- info: 'TimevaultCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B02.b02_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B02.b02_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B02.b02_buggy_refutes_newest_node' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B02.b02_buggy_refutes_newest_node

/-- info: 'TimevaultCert.BugInjection.B03.b03_clean_safe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B03.b03_clean_safe_on_wB03

/-- info: 'TimevaultCert.BugInjection.B03.b03_buggy_unsafe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B03.b03_buggy_unsafe_on_wB03

/-- info: 'TimevaultCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B03.b03_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B03.b03_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B03.b03_buggy_refutes_global_tso' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B03.b03_buggy_refutes_global_tso

/-- info: 'TimevaultCert.BugInjection.B04.b04_clean_safe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B04.b04_clean_safe_on_wB04

/-- info: 'TimevaultCert.BugInjection.B04.b04_buggy_unsafe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B04.b04_buggy_unsafe_on_wB04

/-- info: 'TimevaultCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B04.b04_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B04.b04_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B04.b04_buggy_refutes_safe_gc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B04.b04_buggy_refutes_safe_gc

/-- info: 'TimevaultCert.BugInjection.B05.b05_clean_safe_on_wB05' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B05.b05_clean_safe_on_wB05

/-- info: 'TimevaultCert.BugInjection.B05.b05_buggy_unsafe_on_wB05' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B05.b05_buggy_unsafe_on_wB05

/-- info: 'TimevaultCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B05.b05_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B05.b05_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B05.b05_buggy_refutes_tsa_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B05.b05_buggy_refutes_tsa_mono

/-- info: 'TimevaultCert.BugInjection.B06.b06_clean_safe_on_wB06' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B06.b06_clean_safe_on_wB06

/-- info: 'TimevaultCert.BugInjection.B06.b06_buggy_unsafe_on_wB06' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B06.b06_buggy_unsafe_on_wB06

/-- info: 'TimevaultCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B06.b06_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B06.b06_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B06.b06_buggy_refutes_tt_atomicity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B06.b06_buggy_refutes_tt_atomicity

/-- info: 'TimevaultCert.BugInjection.B07.b07_clean_safe_on_wB07' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B07.b07_clean_safe_on_wB07

/-- info: 'TimevaultCert.BugInjection.B07.b07_buggy_unsafe_on_wB07' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B07.b07_buggy_unsafe_on_wB07

/-- info: 'TimevaultCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B07.b07_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B07.b07_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B07.b07_buggy_refutes_gc_liveness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B07.b07_buggy_refutes_gc_liveness

/-- info: 'TimevaultCert.BugInjection.B08.b08_clean_safe_on_wB08' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B08.b08_clean_safe_on_wB08

/-- info: 'TimevaultCert.BugInjection.B08.b08_buggy_unsafe_on_wB08' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B08.b08_buggy_unsafe_on_wB08

/-- info: 'TimevaultCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy

/-- info: 'TimevaultCert.BugInjection.B08.b08_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B08.b08_buggy_not_safe

/-- info: 'TimevaultCert.BugInjection.B08.b08_buggy_refutes_float_ceiling' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.BugInjection.B08.b08_buggy_refutes_float_ceiling

/-- info: 'TimevaultCert.Core.tvZero_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvZero_lt_iff

/-- info: 'TimevaultCert.Core.tvOfNat_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvOfNat_pos

/-- info: 'TimevaultCert.Core.tvOfNat_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvOfNat_nonneg

/-- info: 'TimevaultCert.Core.tvBleRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvBleRat_false_iff

/-- info: 'TimevaultCert.Core.tvBltRat_false_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvBltRat_false_iff

/-- info: 'TimevaultCert.Core.tvNot_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvNot_le_of_lt

/-- info: 'TimevaultCert.Core.tvLt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLt_trans

/-- info: 'TimevaultCert.Core.tvLe_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLe_congr

/-- info: 'TimevaultCert.Core.tvLt_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLt_congr

/-- info: 'TimevaultCert.Core.tvLt_or_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLt_or_ge

/-- info: 'TimevaultCert.Core.tvNeg_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvNeg_eqv_congr

/-- info: 'TimevaultCert.Core.tvAdd_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvAdd_eqv_congr

/-- info: 'TimevaultCert.Core.tvSub_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvSub_eqv_congr

/-- info: 'TimevaultCert.Core.tvMul_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_eqv_congr

/-- info: 'TimevaultCert.Core.tvAdd_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvAdd_zero_eqv

/-- info: 'TimevaultCert.Core.tvZero_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvZero_add_eqv

/-- info: 'TimevaultCert.Core.tvAdd_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvAdd_assoc_eqv

/-- info: 'TimevaultCert.Core.tvAdd_neg_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvAdd_neg_self_eqv

/-- info: 'TimevaultCert.Core.tvSub_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvSub_self_eqv

/-- info: 'TimevaultCert.Core.tvMul_one_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_one_eqv

/-- info: 'TimevaultCert.Core.tvOne_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvOne_mul_eqv

/-- info: 'TimevaultCert.Core.tvMul_zero_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_zero_eqv

/-- info: 'TimevaultCert.Core.tvZero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvZero_mul_eqv

/-- info: 'TimevaultCert.Core.tvMul_assoc_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_assoc_eqv

/-- info: 'TimevaultCert.Core.tvMul_neg_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_neg_eqv

/-- info: 'TimevaultCert.Core.tvNeg_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvNeg_mul_eqv

/-- info: 'TimevaultCert.Core.tvMul_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_add_eqv

/-- info: 'TimevaultCert.Core.tvAdd_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvAdd_mul_eqv

/-- info: 'TimevaultCert.Core.tvMul_sub_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_sub_eqv

/-- info: 'TimevaultCert.Core.tvSub_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvSub_mul_eqv

/-- info: 'TimevaultCert.Core.tvSub_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvSub_pos_iff

/-- info: 'TimevaultCert.Core.tvSub_lt_self_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvSub_lt_self_of_pos

/-- info: 'TimevaultCert.Core.tvMul_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_pos

/-- info: 'TimevaultCert.Core.tvMul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_lt_mul_of_pos_left

/-- info: 'TimevaultCert.Core.tvMul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMul_lt_mul_of_pos_right

/-- info: 'TimevaultCert.Core.tvDivPos_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvDivPos_mul_cancel

/-- info: 'TimevaultCert.Core.tvDivRaw_eqv_divPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvDivRaw_eqv_divPos

/-- info: 'TimevaultCert.Core.tvDivRaw_mul_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvDivRaw_mul_cancel

/-- info: 'TimevaultCert.Core.tvLt_divPos_iff_of_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLt_divPos_iff_of_pos

/-- info: 'TimevaultCert.Core.tvPowQ_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvPowQ_pos

/-- info: 'TimevaultCert.Core.tvGeoSum_telescope' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvGeoSum_telescope

/-- info: 'TimevaultCert.Core.tvGeoSum_strict_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvGeoSum_strict_bound

/-- info: 'TimevaultCert.Core.tvFinMin_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvFinMin_le

/-- info: 'TimevaultCert.Core.tvLe_finMin' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLe_finMin

/-- info: 'TimevaultCert.Core.tvFinMin_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvFinMin_mono

/-- info: 'TimevaultCert.Core.tvFinUpdate_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvFinUpdate_self

/-- info: 'TimevaultCert.Core.tvFinUpdate_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvFinUpdate_other

/-- info: 'TimevaultCert.Core.tvFinUpdate_le_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvFinUpdate_le_of_le

/-- info: 'TimevaultCert.Core.tvMinWithList_le_base' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMinWithList_le_base

/-- info: 'TimevaultCert.Core.tvMinWithList_le_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvMinWithList_le_mem

/-- info: 'TimevaultCert.Core.tvLe_minWithList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvLe_minWithList

/-- info: 'TimevaultCert.Core.tvCheckBoundContains_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvCheckBoundContains_sound

/-- info: 'TimevaultCert.Core.tvOutwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Core.tvOutwardLeGate_sound

/-- info: 'TimevaultCert.Proofs.tvCheckAllUpperBounds_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvCheckAllUpperBounds_sound

/-- info: 'TimevaultCert.Proofs.tvCheckAllMarginSeparations_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvCheckAllMarginSeparations_sound

/-- info: 'TimevaultCert.Proofs.tv09_compositional_five_pillar_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tv09_compositional_five_pillar_safety

/-- info: 'TimevaultCert.Proofs.tv10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tv10_dual_tcb_dominance

/-- info: 'TimevaultCert.Proofs.tv10_anti_goodhart_gaming_detected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tv10_anti_goodhart_gaming_detected

/-- info: 'TimevaultCert.Proofs.pairwise_w1_to_w8_cert_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.pairwise_w1_to_w8_cert_ok

/-- info: 'TimevaultCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'TimevaultCert.Proofs.timevault_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.timevault_wire_json_lf_hygiene

/-- info: 'TimevaultCert.Proofs.lemma_equiv_read_paths' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_equiv_read_paths

/-- info: 'TimevaultCert.Proofs.lemma_equiv_read_paths_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_equiv_read_paths_chain

/-- info: 'TimevaultCert.Proofs.kv_disjoint_writes_commute' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.kv_disjoint_writes_commute

/-- info: 'TimevaultCert.Proofs.lemma_w_non_conflict' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_non_conflict

/-- info: 'TimevaultCert.Proofs.theorem_tso' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theorem_tso

/-- info: 'TimevaultCert.Proofs.theorem_rw_r_age' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theorem_rw_r_age

/-- info: 'TimevaultCert.Proofs.global_tso_and_rmw_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.global_tso_and_rmw_spec

/-- info: 'TimevaultCert.Proofs.w3_pre_lock_tc_inverts_tso' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w3_pre_lock_tc_inverts_tso

/-- info: 'TimevaultCert.Proofs.mvRcu_inv_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_inv_preserved

/-- info: 'TimevaultCert.Proofs.mvRcu_inv_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_inv_reachable

/-- info: 'TimevaultCert.Proofs.mvRcu_reachable_iff_guarded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_reachable_iff_guarded

/-- info: 'TimevaultCert.Proofs.mvRcu_tc_epochMono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tc_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_tp_epochMono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tp_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_tvis_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tvis_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_globalGcFloor_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_globalGcFloor_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_tgc_epochMono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tgc_epochMono

/-- info: 'TimevaultCert.Proofs.mvRcu_tsa_step_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_tsa_step_mono

/-- info: 'TimevaultCert.Proofs.mvRcu_no_epoch_rollback' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.mvRcu_no_epoch_rollback

/-- info: 'TimevaultCert.Proofs.lemma_tvisi' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_tvisi

/-- info: 'TimevaultCert.Proofs.coro_version_chain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.coro_version_chain

/-- info: 'TimevaultCert.Proofs.qsbr_only_window_singleton' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.qsbr_only_window_singleton

/-- info: 'TimevaultCert.Proofs.theo_safe_gc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_safe_gc

/-- info: 'TimevaultCert.Proofs.theo_safe_gc_no_uaf_and_blockers' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_safe_gc_no_uaf_and_blockers

/-- info: 'TimevaultCert.Proofs.w4_qsbr_tgc_as_tsa_uaf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w4_qsbr_tgc_as_tsa_uaf

/-- info: 'TimevaultCert.Proofs.w5_illegal_blocker_breaks_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w5_illegal_blocker_breaks_mono

/-- info: 'TimevaultCert.Proofs.w7_twl_stalls_readonly_gc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w7_twl_stalls_readonly_gc

/-- info: 'TimevaultCert.Proofs.pws_node_has_cow_lock' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.pws_node_has_cow_lock

/-- info: 'TimevaultCert.Proofs.lemma_w_newest_nodes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_newest_nodes

/-- info: 'TimevaultCert.Proofs.lemma_atomic_mod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_atomic_mod

/-- info: 'TimevaultCert.Proofs.overlapping_pws_share_cow_lock' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.overlapping_pws_share_cow_lock

/-- info: 'TimevaultCert.Proofs.lemma_w_conflict_serial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.lemma_w_conflict_serial

/-- info: 'TimevaultCert.Proofs.tvNodePageLayoutSafe_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvNodePageLayoutSafe_sound

/-- info: 'TimevaultCert.Proofs.tvCanonicalPageCfg_certified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.tvCanonicalPageCfg_certified

/-- info: 'TimevaultCert.Proofs.stl_retry_ceiling_lt_height' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_retry_ceiling_lt_height

/-- info: 'TimevaultCert.Proofs.stlDecayRatio_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stlDecayRatio_pos

/-- info: 'TimevaultCert.Proofs.stlOneMinusDecay_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stlOneMinusDecay_pos

/-- info: 'TimevaultCert.Proofs.stl_split_decay_closed_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_closed_form

/-- info: 'TimevaultCert.Proofs.stl_split_decay_ceiling_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_ceiling_spec

/-- info: 'TimevaultCert.Proofs.stl_split_decay_lt_ceiling_div' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.stl_split_decay_lt_ceiling_div

/-- info: 'TimevaultCert.Proofs.w1_lost_write_conflict_cow_vs_noncow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w1_lost_write_conflict_cow_vs_noncow

/-- info: 'TimevaultCert.Proofs.w2_premature_unlock_breaks_retention' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w2_premature_unlock_breaks_retention

/-- info: 'TimevaultCert.Proofs.rcuTimeTravelLoad_exact' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.rcuTimeTravelLoad_exact

/-- info: 'TimevaultCert.Proofs.theo_tt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_tt

/-- info: 'TimevaultCert.Proofs.theo_atomicity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_atomicity

/-- info: 'TimevaultCert.Proofs.regular_range_query_wait_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.regular_range_query_wait_free

/-- info: 'TimevaultCert.Proofs.theo_kv_monotonic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_kv_monotonic

/-- info: 'TimevaultCert.Proofs.theo_barrier' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.theo_barrier

/-- info: 'TimevaultCert.Proofs.kv_mono_and_barrier_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.kv_mono_and_barrier_spec

/-- info: 'TimevaultCert.Proofs.w6_out_of_window_tt_torn_read' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w6_out_of_window_tt_torn_read

/-- info: 'TimevaultCert.Proofs.w8_float64_split_decay_mirage_caught' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.Proofs.w8_float64_split_decay_mirage_caught

/-- info: 'TimevaultCert.wire_json_lf_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.wire_json_lf_safe

/-- info: 'TimevaultCert.timevaultcert_frontier_complete_pack' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TimevaultCert.timevaultcert_frontier_complete_pack
