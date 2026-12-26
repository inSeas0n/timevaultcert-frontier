/-
  TimevaultCert.Spec.GlobalTsoAndPaths — Pillar 2 Models & Witness W3 (`arXiv:2611.41404`)
  Formalizes `W_Above` equivalent read-path segment replacement (`Lemma 4`), non-conflicting
  write commutativity (`Lemma 5`), post-lock atomic `TC` global TSO (`Theorem 1`), and RMW
  read-age `T_RW - 1` (`Theorem 2`), plus `W3` pre-lock `TC` increment inversion witness.
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Spec.StlAndCowLocking

namespace TimevaultCert.Spec

/-! ### 1. `Lemma 4`: Concurrent `W_Above` Equivalent Path-Segment Model -/

/-- A path-segment replacement by a write `w_above ∈ W_Above`: replaces `I_WA -> LS -> NS`
    with `P'`, leaving the link into `NS` intact so routing to `NS` and hence `I_cur` is preserved. -/
structure WAbovePathSeg (Node : Type) where
  entryIwa : Node
  targetNs : Node
  routeOld : Node → Node
  routeNew : Node → Node
  oldHitsNs : routeOld entryIwa = targetNs
  newHitsNs : routeNew entryIwa = targetNs

/-- Composing a prefix route `R -> I_WA`, a segment `I_WA -> NS`, and suffix `NS -> I_cur`. -/
def composePathRoute {Node : Type} (prefixR seg suffixR : Node → Node) : Node → Node :=
  fun root => suffixR (seg (prefixR root))

/-- Arbitrary sequence of observed concurrent `W_Above` segment choices (`false` = old `P`, `true` = new `P'`). -/
def applyWAboveChoices {Node : Type} :
    List (WAbovePathSeg Node × Bool) → (Node → Node) → (Node → Node)
  | [], base => base
  | (seg, useNew) :: rest, base =>
    let step := if useNew then seg.routeNew else seg.routeOld
    applyWAboveChoices rest (fun n => step (base n))

/-! ### 2. `Lemma 5` & `Theorem 1`: Key-Value Tree State & Non-Conflicting Writes -/

/-- Abstract key-value tree mapping keys to optional values. -/
abbrev KvTree (Key Val : Type) := Key → Option Val

/-- Single-key point write operation (insert/update/delete). -/
structure KvPointWrite (Key Val : Type) where
  key : Key
  newVal : Option Val
  ts : Nat

/-- Apply a single-key point write to a key-value tree. -/
def applyKvWrite {Key Val : Type} [DecidableEq Key]
    (t : KvTree Key Val) (w : KvPointWrite Key Val) : KvTree Key Val :=
  fun k => if k = w.key then w.newVal else t k

/-- Apply a sequential log of writes in order. -/
def applyKvLog {Key Val : Type} [DecidableEq Key]
    (t : KvTree Key Val) : List (KvPointWrite Key Val) → KvTree Key Val
  | [] => t
  | w :: ws => applyKvLog (applyKvWrite t w) ws

/-- Post-lock atomic `TC` timestamp assignment model (`Theorem 1`):
    every committed write acquires `ts = tc + 1` STRICTLY inside its lock critical section. -/
structure PostLockCommit where
  key : Nat
  val : Nat
  acqTick : Nat
  ts : Nat
  relTick : Nat
  tsAfterAcq : acqTick < ts
  tsBeforeRel : ts < relTick

/-- Two committed writes to the same key are lock-serialized (`rel1 < acq2` or `rel2 < acq1`). -/
def lockSerialized (c1 c2 : PostLockCommit) : Prop :=
  c1.relTick < c2.acqTick ∨ c2.relTick < c1.acqTick

/-! ### 3. `Theorem 2`: RMW Operation Read-Age Model -/

/-- A committed write log indexed by consecutive global TSO timestamps `1, 2, ..., T_RW`. -/
structure RmwOperation (Key Val : Type) where
  key : Key
  tRmw : Nat
  tRmwPos : 0 < tRmw
  observedNewestBeforeRmw : Nat
  newestIsPrev : observedNewestBeforeRmw = tRmw - 1

/-! ### 4. Concrete Sharpness Witness `W3`: Pre-Lock `TC` Increment TSO Inversion -/

/-- Concrete `W3` scenario: `W1` increments `TC` to `1` BEFORE acquiring locks, stalls;
    `W2` increments `TC` to `2`, locks, installs `val = 200`; `W1` then locks and installs `val = 100`.
    The timestamp order `1 < 2` dictates final value `200`, but memory holds `100` (TSO violation). -/
structure PreLockTsoWitness where
  w1Ts : Nat
  w2Ts : Nat
  w1InstallTick : Nat
  w2InstallTick : Nat
  w1Val : Nat
  w2Val : Nat

def w3PreLockInversion : PreLockTsoWitness :=
  { w1Ts := 1
    w2Ts := 2
    w1InstallTick := 20
    w2InstallTick := 10
    w1Val := 100
    w2Val := 200 }

/-- Final stored value is the one installed at the larger installation tick. -/
def physicalFinalVal (w : PreLockTsoWitness) : Nat :=
  if w.w1InstallTick < w.w2InstallTick then w.w2Val else w.w1Val

/-- Legal TSO final value is the one with the larger TSO timestamp. -/
def tsoExpectedVal (w : PreLockTsoWitness) : Nat :=
  if w.w1Ts < w.w2Ts then w.w2Val else w.w1Val

end TimevaultCert.Spec
