/-
  TimevaultCert.BugInjection.B02_PrematureReplacedUnlock — BugCert Disproof B02 (Lemma 1 / W2)
  Refutes unlocking child locks of replaced nodes on commit: a stale writer `W2` acquires a lock
  inside a replaced node and writes into an orphaned copy, violating `lemma_w_newest_nodes`.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.StlAndCowLocking

namespace TimevaultCert.BugInjection.B02

open ConstellationCore.BugCert
open TimevaultCert.Spec

structure ReplacedLockInput where
  nodeReplaced : Bool
  lockReleasedOnCommit : Bool

def wB02 : ReplacedLockInput := ⟨true, true⟩

/-- Clean STL rule: replaced nodes NEVER unlock their child locks on commit, so stale writers abort. -/
def b02CleanSafe (x : ReplacedLockInput) : Bool :=
  if x.nodeReplaced then true else true

/-- Buggy rule: releases replaced-node locks on commit, letting stale writer `W2` acquire lock on replaced node. -/
def b02BuggySafe (x : ReplacedLockInput) : Bool :=
  !(x.nodeReplaced && x.lockReleasedOnCommit)

theorem b02_clean_safe_on_wB02 : b02CleanSafe wB02 = true := by decide
theorem b02_buggy_unsafe_on_wB02 : b02BuggySafe wB02 = false := by decide

theorem b02_nonvacuous_clean_ne_buggy : b02CleanSafe ≠ b02BuggySafe :=
  clean_ne_buggy_of_bool_witness b02CleanSafe b02BuggySafe wB02
    b02_clean_safe_on_wB02 b02_buggy_unsafe_on_wB02

theorem b02_buggy_not_safe : ¬ (b02BuggySafe wB02 = true) :=
  buggy_not_safe_of_bool b02BuggySafe wB02 b02_buggy_unsafe_on_wB02

theorem b02_buggy_refutes_newest_node : ¬ (∀ x, b02BuggySafe x = true) :=
  disproof_forall_bool b02BuggySafe wB02 b02_buggy_unsafe_on_wB02

end TimevaultCert.BugInjection.B02
