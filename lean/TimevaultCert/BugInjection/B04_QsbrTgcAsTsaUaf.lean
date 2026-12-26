/-
  TimevaultCert.BugInjection.B04_QsbrTgcAsTsaUaf — BugCert Disproof B04 (Sec. QSBR Insufficiency / W4)
  Refutes using QSBR-only `TGC_i` as safe version-chain threshold `TSA_i`: another thread `j`
  advances `TGC_j > TGC_i` and frees a node replaced at `T_W ∈ (TGC_i, TGC_j]` while thread `i`
  walks the version chain (Use-After-Free).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.MvRcuAndSafeGc

namespace TimevaultCert.BugInjection.B04

open ConstellationCore.BugCert
open TimevaultCert.Spec

def wB04 : QsbrUafWitness := w4QsbrUaf

/-- Clean MV-RCU / QSBR-safe threshold uses `TSA_0 = TVis_0` (or `min({TVis_j} ∪ TGCB)`):
    thread 0 refuses version-chain walk below `TSA_0`, so `targetReplTs = 4 < 5` is never dereferenced. -/
def b04CleanSafe (w : QsbrUafWitness) : Bool :=
  decide (¬ (w.t0Tvis < w.targetReplTs ∧ w.targetReplTs ≤ w.t1NewTgc))

/-- Buggy QSBR-only reuse of `TGC_0` as `TSA_0`: allows version-chain dereference of `targetReplTs > TGC_0`
    even while thread 1 frees `targetReplTs ≤ TGC_1` (UAF!). -/
def b04BuggySafe (w : QsbrUafWitness) : Bool :=
  decide (¬ (w.t0Tgc < w.targetReplTs ∧ w.targetReplTs ≤ w.t1NewTgc))

theorem b04_clean_safe_on_wB04 : b04CleanSafe wB04 = true := by decide
theorem b04_buggy_unsafe_on_wB04 : b04BuggySafe wB04 = false := by decide

theorem b04_nonvacuous_clean_ne_buggy : b04CleanSafe ≠ b04BuggySafe :=
  clean_ne_buggy_of_bool_witness b04CleanSafe b04BuggySafe wB04
    b04_clean_safe_on_wB04 b04_buggy_unsafe_on_wB04

theorem b04_buggy_not_safe : ¬ (b04BuggySafe wB04 = true) :=
  buggy_not_safe_of_bool b04BuggySafe wB04 b04_buggy_unsafe_on_wB04

theorem b04_buggy_refutes_safe_gc : ¬ (∀ x, b04BuggySafe x = true) :=
  disproof_forall_bool b04BuggySafe wB04 b04_buggy_unsafe_on_wB04

end TimevaultCert.BugInjection.B04
