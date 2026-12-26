/-
  TimevaultCert.Spec.StlAndCowLocking — Pillar 1 Models & Concrete Witnesses (W1, W2)
  Formalizes B+-tree path sets, expanded CoW Write Lock Set (WLS), `ConstellationCore.MemLayout`
  page/slot layout safety, STL retry ceiling `r_max < h`, and exact `RatQ` geometric split-decay
  series `s(h) = ∑_{n=0}^{h-1} alpha * (2/b)^n < alpha / (1 - 2/b)` (`arXiv:2611.41404`).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core

namespace TimevaultCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.MemLayout
open TimevaultCert.Core

/-! ### 1. B+-Tree Node / Lock Identifiers & Write Operations -/

abbrev NodeId := Nat
abbrev ChildSlot := Nat
abbrev LockId := NodeId × ChildSlot

/-- Abstract B+-tree write footprint following `arXiv:2611.41404` Sec. "Definitions" & "Write Lock Set". -/
structure TvWriteFootprint where
  branching : Nat
  installNode : NodeId
  installSlot : ChildSlot
  installSlotValid : installSlot < branching
  pathReplSet : List NodeId
  pathReadSet : List NodeId
  installNotReplaced : installNode ∉ pathReplSet

/-- Path Write Set = `{installNode} ∪ pathReplSet`. -/
def inPathWriteSet (w : TvWriteFootprint) (n : NodeId) : Prop :=
  n = w.installNode ∨ n ∈ w.pathReplSet

/-- Expanded CoW Write Lock Set (WLS): installation-point child lock plus ALL child locks in every replaced node. -/
def inCowWls (w : TvWriteFootprint) (lk : LockId) : Prop :=
  (lk.1 = w.installNode ∧ lk.2 = w.installSlot) ∨
  (lk.1 ∈ w.pathReplSet ∧ lk.2 < w.branching)

/-- Traditional non-CoW WLS: locks only the single child slot on the write path in each node. -/
def inNonCowWls (w : TvWriteFootprint) (lk : LockId) : Prop :=
  (lk.1 = w.installNode ∧ lk.2 = w.installSlot) ∨
  (lk.1 ∈ w.pathReplSet ∧ lk.2 = w.installSlot)

/-- Verbatim Overlapping Path Write Sets definition (`arXiv:2611.41404` Sec. "Definitions"):
    two path write sets overlap unless the ONLY shared node is their common installation node
    with distinct installation slots (and neither replaces that node). -/
def pathWriteSetsOverlap (w1 w2 : TvWriteFootprint) : Prop :=
  ∃ n : NodeId, inPathWriteSet w1 n ∧ inPathWriteSet w2 n ∧
    ¬ (n = w1.installNode ∧ n = w2.installNode ∧ w1.installSlot ≠ w2.installSlot ∧
       n ∉ w1.pathReplSet ∧ n ∉ w2.pathReplSet)

/-- Lock-retention execution trace predicate for Lemma 1 (`lemma_w_newest_nodes`):
    every replaced node had all its child locks permanently retained (never unlocked on commit),
    so no later writer can acquire any lock in a replaced node. -/
structure CowLockTrace where
  replaced : NodeId → Prop
  lockAcquiredBy : TvWriteFootprint → LockId → Prop
  replacedLocksNeverFree : ∀ w n s, replaced n → s < w.branching → ¬ lockAcquiredBy w (n, s)
  nonAbortedHasAllWls : ∀ w, (∀ lk, inCowWls w lk → lockAcquiredBy w lk) →
    ∀ lk, inCowWls w lk → lockAcquiredBy w lk

/-- Linearized lock-interval serialization state for Lemma 3 (`lemma_w_conflict_serial`). -/
structure LockSerialSchedule where
  acqTime : Nat
  commitTime : Nat
  relTime : Nat
  ordered : acqTime ≤ commitTime ∧ commitTime ≤ relTime

def intervalsDisjoint (s1 s2 : LockSerialSchedule) : Prop :=
  s1.relTime < s2.acqTime ∨ s2.relTime < s1.acqTime

/-! ### 2. `ConstellationCore.MemLayout` B+-Tree Page & Slot-Span Certification -/

/-- B+-tree page layout parameters (header + child pointers + kv arena aligned on cache-line/page boundaries). -/
structure TvNodePageConfig where
  headerBytes : Nat
  slotCount : Nat
  slotBytes : Nat
  align : Nat
  pageBytes : Nat
  baseOff : Nat
  totalArenaBytes : Nat

/-- Executable `ConstellationCore.MemLayout` certification gate for Timevault's custom page allocator. -/
def tvNodePageLayoutSafe (cfg : TvNodePageConfig) : Bool :=
  alignPadFits cfg.headerBytes cfg.align cfg.pageBytes &&
  blockDivisible (cfg.slotCount * cfg.slotBytes) cfg.slotBytes &&
  decide (alignPad cfg.headerBytes cfg.align + cfg.slotCount * cfg.slotBytes ≤ cfg.pageBytes) &&
  mmapSubrangeSafe cfg.baseOff 0 cfg.pageBytes cfg.totalArenaBytes cfg.align

/-! ### 3. Speculative Traversal Locking (STL) Retry & Geometric Split-Decay Series -/

/-- Exact rational internal-node split-decay ratio `2 / b` for branching factor `b > 0`. -/
def stlDecayRatio (b : Nat) : RatQ :=
  if h : 0 < b then ⟨2, b, h⟩ else RatQ.zero

/-- Exact rational geometric split-decay series `s(h) = ∑_{n=0}^{h-1} alpha * (2/b)^n`. -/
def stlSplitDecaySum (alpha : RatQ) (b h : Nat) : RatQ :=
  tvGeoSum alpha (stlDecayRatio b) h

/-- Exact rational asymptotic ceiling `alpha / (1 - 2/b)` for `b > 2`. -/
def stlSplitDecayCeiling (alpha : RatQ) (b : Nat) : RatQ :=
  tvDivRaw alpha (RatQ.sub RatQ.one (stlDecayRatio b))

/-- STL retry counter model: starts at `assumed = 1`, increments by at least `1` on each failure
    while `assumed < reqLocks <= h`. -/
def stlMaxSpecRetries (reqLocks : Nat) : Nat :=
  if reqLocks ≤ 1 then 0 else reqLocks - 1

/-! ### 4. Concrete Sharpness Witnesses `W1` (Fig. `lost_write_conflict`) & `W2` (Premature Unlock) -/

/-- Fig. `lost_write_conflict`: `W1` is a double-pointer write splitting `L1` and replacing internal node `I`
    (installing `I'` into root `R` at slot `0`); `W2` is a simple write installing `L2'` into `I` at slot `1`. -/
def w1DoublePtrWrite : TvWriteFootprint :=
  { branching := 4
    installNode := 0       -- root R
    installSlot := 0
    installSlotValid := Nat.zero_lt_succ 3
    pathReplSet := [1, 2]  -- internal node I (= 1) and leaf L1 (= 2)
    pathReadSet := []
    installNotReplaced := by
      intro hm
      cases hm with
      | tail _ h2 =>
        cases h2 with
        | tail _ h3 => cases h3 }

def w1SimpleWrite : TvWriteFootprint :=
  { branching := 4
    installNode := 1       -- internal node I (= 1)
    installSlot := 1       -- slot for L2
    installSlotValid := Nat.succ_lt_succ (Nat.zero_lt_succ 2)
    pathReplSet := [3]     -- leaf L2 (= 3)
    pathReadSet := [0]
    installNotReplaced := by
      intro hm
      cases hm with
      | tail _ h2 => cases h2 }

/-- Shared CoW lock `(I=1, slot=1)` caught by Timevault's expanded CoW WLS (missed by non-CoW WLS). -/
def w1SharedCowLock : LockId := (1, 1)

/-- Concrete `W2` witness: node `I = 1` was replaced by `W1` at commit `t = 5`; premature unlock
    sets `lockHeldAfterCommit = false`, permitting stale writer `W2` to overwrite replaced node `I`. -/
structure PrematureUnlockWitness where
  replacedNode : NodeId
  commitTs : Nat
  lockHeldAfterCommit : Bool

def w2CleanRetained : PrematureUnlockWitness := ⟨1, 5, true⟩
def w2BuggyUnlocked : PrematureUnlockWitness := ⟨1, 5, false⟩

/-- Canonical 4 KiB / 64 B aligned Timevault page configuration for golden vectors & proofs. -/
def tvCanonicalPageCfg : TvNodePageConfig :=
  { headerBytes := 48
    slotCount := 64
    slotBytes := 16
    align := 64
    pageBytes := 4096
    baseOff := 4096
    totalArenaBytes := 65536 }

end TimevaultCert.Spec
