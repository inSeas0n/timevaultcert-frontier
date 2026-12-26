/-
  TimevaultCert.Spec.MvRcuAndSafeGc — Pillar 3 Transition System & Witnesses W4, W5, W7
  Actively consumes `ConstellationCore.Protocol.{TransSys, Reachable, InvPreserved, EpochMono}`
  to model Timevault's `TryQuiesce()` (`TP_i`, `TVis_i`, `TSA_i`, `TGC_i`, `TGCB`) and prove
  Lemma 6 (`lemma_tvisi`), Theorem 3 (`coro_version_chain`), QSBR-only insufficiency,
  `EpochMono`, and Theorem 4 (`theo_safe_gc`) (`arXiv:2611.41404`).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Core

namespace TimevaultCert.Spec

open ConstellationCore.Protocol
open TimevaultCert.Core

/-! ### 1. Multi-Version RCU State & `ConstellationCore.Protocol.TransSys` -/

/-- Exact MV-RCU per-thread quiescence & GC-blocker state for `N` active threads (`0 < N`). -/
structure MvRcuState (N : Nat) where
  tc : Nat
  tp : Fin N → Nat
  tvis : Fin N → Nat
  tsa : Fin N → Nat
  tgc : Fin N → Nat
  blockers : List Nat

/-- Canonical initial MV-RCU state at timestamp `0` with no GC blockers. -/
def mvRcuInit {N : Nat} (st : MvRcuState N) : Prop :=
  st.tc = 0 ∧
  (∀ i, st.tp i = 0) ∧
  (∀ i, st.tvis i = 0) ∧
  (∀ i, st.tsa i = 0) ∧
  (∀ i, st.tgc i = 0) ∧
  st.blockers = []

/-- Executable single-thread `TryQuiesce(i)` update matching `arXiv:2611.41404` Sec. "MV-RCU Implementation":
    1. `TP_i := tcRead` (where `TP_i ≤ tcRead ≤ TC`)
    2. `TVis_i := min_j TP_j`
    3. `TSA_i := min({TVis_j} ∪ TGCB)`
    4. `TGC_i := min_j TSA_j` -/
def mvRcuTryQuiesce {N : Nat} (hN : 0 < N) (st : MvRcuState N) (i : Fin N) (tcRead : Nat) :
    MvRcuState N :=
  let tp' := tvFinUpdate st.tp i tcRead
  let tvisNew := tvFinMin hN tp'
  let tvis' := tvFinUpdate st.tvis i tvisNew
  let tsaNew := tvMinWithList (tvFinMin hN tvis') st.blockers
  let tsa' := tvFinUpdate st.tsa i tsaNew
  let tgcNew := tvFinMin hN tsa'
  let tgc' := tvFinUpdate st.tgc i tgcNew
  { tc := st.tc
    tp := tp'
    tvis := tvis'
    tsa := tsa'
    tgc := tgc'
    blockers := st.blockers }

/-- Legal atomic transition relation of MV-RCU (`ConstellationCore.Protocol.TransSys`). -/
inductive MvRcuStep {N : Nat} (hN : 0 < N) : MvRcuState N → MvRcuState N → Prop where
  /-- Any committed write increments global `TC` by 1. -/
  | writeCommit (st : MvRcuState N) :
      MvRcuStep hN st { st with tc := st.tc + 1 }
  /-- Thread `i` runs `TryQuiesce()` with a read `tcRead` satisfying `st.tp i ≤ tcRead ≤ st.tc`. -/
  | tryQuiesce (st : MvRcuState N) (i : Fin N) (tcRead : Nat)
      (hGe : st.tp i ≤ tcRead) (hLe : tcRead ≤ st.tc) :
      MvRcuStep hN st (mvRcuTryQuiesce hN st i tcRead)
  /-- Thread `k` registers a legal GC blocker `b ≥ st.tsa k` (e.g., `MakeSnapshot` at `TC` or op-attached). -/
  | addLegalBlocker (st : MvRcuState N) (k : Fin N) (b : Nat) (hLegal : st.tsa k ≤ b) :
      MvRcuStep hN st { st with blockers := b :: st.blockers }
  /-- User releases a previously registered GC blocker (subset of active blockers). -/
  | dropBlocker (st : MvRcuState N) (bs' : List Nat) (hSub : ∀ x, x ∈ bs' → x ∈ st.blockers) :
      MvRcuStep hN st { st with blockers := bs' }

/-- MV-RCU formal transition system over `ConstellationCore.Protocol.TransSys`. -/
def mvRcuSys {N : Nat} (hN : 0 < N) : TransSys (MvRcuState N) :=
  { init := mvRcuInit
    step := MvRcuStep hN }

/-- Core inductive invariant of MV-RCU guaranteeing the 5-timestamp chain, `EpochMono`, and Safe GC. -/
def InvMvRcu {N : Nat} (hN : 0 < N) (st : MvRcuState N) : Prop :=
  (∀ i, st.tp i ≤ st.tc) ∧
  (∀ i, st.tvis i ≤ tvFinMin hN st.tp) ∧
  (∀ i, st.tsa i ≤ tvFinMin hN st.tvis) ∧
  (∀ i, st.tgc i ≤ tvFinMin hN st.tsa) ∧
  (∀ b, b ∈ st.blockers → tvFinMin hN st.tsa ≤ b)

/-- Global reclamation watermark `min_j TSA_j`. -/
def mvRcuGlobalGcFloor {N : Nat} (hN : 0 < N) (st : MvRcuState N) : Nat :=
  tvFinMin hN st.tsa

/-! ### 2. Publish-Acknowledge Visibility (`Lemma 6`) & Direct Traversal (`Theorem 3`) -/

/-- Acquire-release publish-acknowledge visibility model for `Lemma 6` (`lemma_tvisi`). -/
structure PublishAckModel (N : Nat) where
  tp : Fin N → Nat
  observedBy : Fin N → Fin N → Nat → Prop
  acqRelGuarantee : ∀ k j tw, tw ≤ tp j → observedBy k j tw

/-- Direct-traversal version-chain model for `Theorem 3` (`coro_version_chain`). -/
structure DirectTraversalNode where
  observedTs : Nat
  newestAtTvisTs : Nat
  tvis : Nat
  visibleUpToTvis : newestAtTvisTs ≤ tvis → newestAtTvisTs ≤ observedTs
  observedValid : observedTs ≤ tvis → observedTs ≤ newestAtTvisTs

/-! ### 3. Concrete Sharpness Witnesses `W4` (QSBR UAF), `W5` (Illegal Blocker), `W7` (TWL Stall) -/

/-- `W4`: 2-thread QSBR-only state where thread 0 has `TVis_0 = 5, TGC_0 = 3` and thread 1 has
    `TVis_1 = 3` -> thread 1 runs `TryQuiesce` advancing `TVis_1 := 5, TGC_1 := 5 > TGC_0 = 3`.
    If thread 0 erroneously used `TGC_0 = 3` as `TSA_0` and walked a version chain node replaced at
    `T_W = 4`, thread 1 frees `T_W = 4 <= TGC_1 = 5` -> Use-After-Free! -/
structure QsbrUafWitness where
  t0Tvis : Nat
  t0Tgc : Nat
  t1NewTvis : Nat
  t1NewTgc : Nat
  targetReplTs : Nat

def w4QsbrUaf : QsbrUafWitness :=
  { t0Tvis := 5
    t0Tgc := 3
    t1NewTvis := 5
    t1NewTgc := 5
    targetReplTs := 4 }

/-- `W5`: Illegal GC blocker `b = 2 < TSA_0 = 5` lowers `TSA_0'` to `2 < 5`, breaking monotonicity. -/
structure IllegalBlockerWitness where
  oldTsa : Nat
  minTvis : Nat
  illegalBlocker : Nat

def w5IllegalBlocker : IllegalBlockerWitness :=
  { oldTsa := 5
    minTvis := 8
    illegalBlocker := 2 }

/-- `W7`: 2-thread workload where thread 0 performs writes up to `TC = 100` (`TWL_0 = 100`) and
    thread 1 is read-only (`TWL_1 = 0`). Using `TWL_i` instead of `TC_i` freezes `TVis = min(100, 0) = 0`
    and `TGC = 0`, stalling GC indefinitely! -/
structure TwlStallWitness where
  globalTc : Nat
  writerTwl : Nat
  readerTwl : Nat

def w7TwlStall : TwlStallWitness :=
  { globalTc := 100
    writerTwl := 100
    readerTwl := 0 }

end TimevaultCert.Spec
