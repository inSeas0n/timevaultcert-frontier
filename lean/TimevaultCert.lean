/-
  TimevaultCert — Root Aggregator & Unified 5-Pillar + 8-BugCert Capstone (`arXiv:2611.41404`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core
import TimevaultCert.Spec.StlAndCowLocking
import TimevaultCert.Spec.GlobalTsoAndPaths
import TimevaultCert.Spec.MvRcuAndSafeGc
import TimevaultCert.Spec.TimeTravelAndBarriers
import TimevaultCert.Spec.CompositionalSafety
import TimevaultCert.Proofs.StlAndCowLocking
import TimevaultCert.Proofs.GlobalTsoAndPaths
import TimevaultCert.Proofs.MvRcuAndSafeGc
import TimevaultCert.Proofs.TimeTravelAndBarriers
import TimevaultCert.Proofs.CompositionalSafety
import TimevaultCert.BugInjection.All

namespace TimevaultCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open TimevaultCert.Spec
open TimevaultCert.Core
open TimevaultCert.Proofs
open TimevaultCert.BugInjection

/-- Re-exported `ConstellationCore.WireJson` LF-hygiene certificate. -/
theorem wire_json_lf_safe (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  timevault_wire_json_lf_hygiene cs

/-- Unified 5-pillar + 8-witness + Dual-TCB + 8-BugCert frontier capstone for `arXiv:2611.41404`. -/
theorem timevaultcert_frontier_complete_pack :
    tvNodePageLayoutSafe tvCanonicalPageCfg = true ∧
    inCowWls w1DoublePtrWrite w1SharedCowLock ∧
    inCowWls w1SimpleWrite w1SharedCowLock ∧
    ¬ (∃ lk, inNonCowWls w1DoublePtrWrite lk ∧ inNonCowWls w1SimpleWrite lk) ∧
    w2CleanRetained.lockHeldAfterCommit ≠ w2BuggyUnlocked.lockHeldAfterCommit ∧
    physicalFinalVal w3PreLockInversion ≠ tsoExpectedVal w3PreLockInversion ∧
    w4QsbrUaf.t0Tgc < w4QsbrUaf.targetReplTs ∧
    w4QsbrUaf.targetReplTs ≤ w4QsbrUaf.t1NewTgc ∧
    tvMinWithList w5IllegalBlocker.minTvis [w5IllegalBlocker.illegalBlocker] < w5IllegalBlocker.oldTsa ∧
    w6OutOfWindowTorn.tvis < w6OutOfWindowTorn.tTarget ∧
    Nat.min w7TwlStall.writerTwl w7TwlStall.readerTwl < w7TwlStall.globalTc ∧
    tvOutwardLeGate w8OutwardBound w8CapBound = TvBoundVerdict.unresolvedNumerical ∧
    tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.fullRepoLoc ∧
    ¬ (tvTcbGamingWitness.tier1Loc * 100 ≤ 5 * tvTcbGamingWitness.projectOwnedLoc) ∧
    allSlotsPass tvAllBugSlots = true :=
  ⟨tvCanonicalPageCfg_certified,
   w1_lost_write_conflict_cow_vs_noncow.2.1,
   w1_lost_write_conflict_cow_vs_noncow.2.2.1,
   w1_lost_write_conflict_cow_vs_noncow.2.2.2,
   w2_premature_unlock_breaks_retention.2.2,
   w3_pre_lock_tc_inverts_tso.2.2.2.2,
   w4_qsbr_tgc_as_tsa_uaf.1,
   w4_qsbr_tgc_as_tsa_uaf.2.1,
   w5_illegal_blocker_breaks_mono.2,
   w6_out_of_window_tt_torn_read.1,
   w7_twl_stalls_readonly_gc.2.2,
   w8_float64_split_decay_mirage_caught.2.2.2.2,
   tv10_anti_goodhart_gaming_detected.1,
   tv10_anti_goodhart_gaming_detected.2,
   tv_all_eight_bug_slots_verified.1⟩

end TimevaultCert
