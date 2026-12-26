/-
  TimevaultCert.Proofs.GlobalTsoAndPaths — Pillar 2 Proofs (`arXiv:2611.41404` Lemmas 4-5,
  Theorems 1-2 & Witness W3).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, axioms <= {propext}).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec
import TimevaultCert.Spec.GlobalTsoAndPaths

namespace TimevaultCert.Proofs

open TimevaultCert.Spec

/-! ### 1. Lemma 4 (`lemma_equiv_read_paths`): `W_Above` Routing Invariance -/

/-- **Lemma 4 (Single `W_Above` split, discharging Tier-1 `EquivReadPathSpec`):**
    Whether `W_cur` observes the original segment `P` (`I_WA -> LS -> NS`) or the atomically
    replaced segment `P'` (`I_WA -> ... -> NS`), traversal reaches the exact same `I_cur`. -/
theorem lemma_equiv_read_paths {Node : Type}
    (seg : WAbovePathSeg Node) (prefixR suffixR : Node → Node) (root iCur : Node)
    (hPref : prefixR root = seg.entryIwa)
    (hSuff : suffixR seg.targetNs = iCur) :
    EquivReadPathSpec
      (composePathRoute prefixR seg.routeOld suffixR)
      (composePathRoute prefixR seg.routeNew suffixR)
      root iCur := by
  unfold EquivReadPathSpec composePathRoute
  rw [hPref, seg.oldHitsNs, seg.newHitsNs, hSuff]
  exact ⟨rfl, rfl⟩

/-- Chained segment compatibility predicate for `k` concurrent `W_Above` path segments
    connecting `startNode` through `I_WA_0 -> NS_0 -> I_WA_1 -> NS_1 -> ... -> endNode`. -/
def wAboveChainLinked {Node : Type} :
    List (WAbovePathSeg Node × Bool) → Node → Node → Prop
  | [], startNode, endNode => startNode = endNode
  | (seg, _) :: rest, startNode, endNode =>
    startNode = seg.entryIwa ∧ wAboveChainLinked rest seg.targetNs endNode

/-- **Lemma 4 (Multi-segment concurrent `W_Above` composition):**
    For an arbitrary chain of `k` concurrent `W_Above` segments where each segment's entry
    matches the previous target, ANY boolean combination `{P_j, P'_j}` of observed segments
    routes from `root` to the exact same final `target` (and hence `I_cur`). -/
theorem lemma_equiv_read_paths_chain {Node : Type} :
    ∀ (segs : List (WAbovePathSeg Node × Bool)) (base : Node → Node) (root cur target : Node),
      base root = cur →
      wAboveChainLinked segs cur target →
      applyWAboveChoices segs base root = target
  | [], base, root, cur, target, hBase, hLink => by
    show base root = target
    rw [hBase, hLink]
  | (seg, useNew) :: rest, base, root, cur, target, hBase, ⟨hEntry, hRest⟩ => by
    have hStep : (if useNew then seg.routeNew else seg.routeOld) (base root) = seg.targetNs := by
      rw [hBase, hEntry]
      cases useNew with
      | false => exact seg.oldHitsNs
      | true => exact seg.newHitsNs
    exact lemma_equiv_read_paths_chain rest
      (fun n => (if useNew then seg.routeNew else seg.routeOld) (base n))
      root seg.targetNs target hStep hRest

/-! ### 2. Lemma 5 (`lemma_w_non_conflict`): Disjoint Path Write Sets Commute -/

/-- Pairwise key-disjoint writes commute to identical lookup values on every key `k`. -/
theorem kv_disjoint_writes_commute {Key Val : Type} [DecidableEq Key]
    (t : KvTree Key Val) (w1 w2 : KvPointWrite Key Val) (hDisj : w1.key ≠ w2.key) :
    ∀ k : Key, applyKvWrite (applyKvWrite t w1) w2 k = applyKvWrite (applyKvWrite t w2) w1 k := by
  intro k
  unfold applyKvWrite
  split
  · next hk2 =>
    split
    · next hk1 => exact False.elim (hDisj (hk1.symm.trans hk2))
    · rfl
  · next hk2 =>
    split
    · rfl
    · rfl

/-- **Lemma 5 (`lemma_w_non_conflict`):** Disjoint write `w` commutes past an entire list `ws`
    of writes to distinct keys, yielding an observationally identical tree for all keys `k`. -/
theorem lemma_w_non_conflict {Key Val : Type} [DecidableEq Key]
    (t : KvTree Key Val) (w : KvPointWrite Key Val) (ws : List (KvPointWrite Key Val))
    (hDisjAll : ∀ u, u ∈ ws → w.key ≠ u.key) :
    ∀ k : Key, applyKvLog (applyKvWrite t w) ws k = applyKvWrite (applyKvLog t ws) w k := by
  induction ws generalizing t with
  | nil =>
    intro k; rfl
  | cons u rest ih =>
    intro k
    have hwu : w.key ≠ u.key := hDisjAll u (List.Mem.head rest)
    have hrest : ∀ v, v ∈ rest → w.key ≠ v.key := fun v hv => hDisjAll v (List.Mem.tail u hv)
    have hswap : ∀ x : Key, applyKvWrite (applyKvWrite t w) u x = applyKvWrite (applyKvWrite t u) w x :=
      kv_disjoint_writes_commute t w u hwu
    -- Induction on `rest` preserves pointwise tree equivalence
    have hlog_ext : ∀ (t1 t2 : KvTree Key Val) (ls : List (KvPointWrite Key Val)),
        (∀ x, t1 x = t2 x) → ∀ x, applyKvLog t1 ls x = applyKvLog t2 ls x := by
      intro t1 t2 ls
      induction ls generalizing t1 t2 with
      | nil => intro heq x; exact heq x
      | cons z zs ihz =>
        intro heq x
        refine ihz (applyKvWrite t1 z) (applyKvWrite t2 z) ?_ x
        intro y
        unfold applyKvWrite
        split
        · rfl
        · exact heq y
    have hstep1 : applyKvLog (applyKvWrite (applyKvWrite t w) u) rest k =
                  applyKvLog (applyKvWrite (applyKvWrite t u) w) rest k :=
      hlog_ext _ _ rest hswap k
    exact hstep1.trans (ih (applyKvWrite t u) hrest k)

/-! ### 3. Theorem 1 (`theorem_tso`): Post-Lock Atomic `TC` Enforces Global TSO -/

/-- **Theorem 1 (`theorem_tso`):** Because every write acquires its timestamp `ts` strictly
    inside its lock critical section (`acqTick < ts < relTick`), lock serialization of
    conflicting writes implies exact agreement between lock order and timestamp order
    (`rel1 < acq2 → ts1 < ts2` and `rel2 < acq1 → ts2 < ts1`), and timestamps are strictly distinct. -/
theorem theorem_tso (c1 c2 : PostLockCommit) (hSer : lockSerialized c1 c2) :
    (c1.relTick < c2.acqTick → c1.ts < c2.ts) ∧
    (c2.relTick < c1.acqTick → c2.ts < c1.ts) ∧
    (c1.ts < c2.ts ∨ c2.ts < c1.ts) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h12
    exact Nat.lt_trans c1.tsBeforeRel (Nat.lt_trans h12 c2.tsAfterAcq)
  · intro h21
    exact Nat.lt_trans c2.tsBeforeRel (Nat.lt_trans h21 c1.tsAfterAcq)
  · cases hSer with
    | inl h12 => exact Or.inl (Nat.lt_trans c1.tsBeforeRel (Nat.lt_trans h12 c2.tsAfterAcq))
    | inr h21 => exact Or.inr (Nat.lt_trans c2.tsBeforeRel (Nat.lt_trans h21 c1.tsAfterAcq))

/-! ### 4. Theorem 2 (`theorem_rw_r_age`): RMW Read Occurs at Exact `T_RW - 1` -/

/-- **Theorem 2 (`theorem_rw_r_age`):** Every RMW operation at `T_RW > 0` observes the newest
    leaf (Lemma 1), so its read component occurs at exact timestamp `T_RW - 1`. -/
theorem theorem_rw_r_age {Key Val : Type} (op : RmwOperation Key Val) :
    op.observedNewestBeforeRmw + 1 = op.tRmw := by
  rw [op.newestIsPrev]
  exact Nat.sub_add_cancel op.tRmwPos

/-- Combined Pillar-2 capstone discharging Tier-1 `GlobalTsoAndRmwSpec`. -/
theorem global_tso_and_rmw_spec {Key Val : Type} [DecidableEq Key]
    (t : KvTree Key Val) (w1 w2 : KvPointWrite Key Val) (hDisj : w1.key ≠ w2.key)
    (op : RmwOperation Key Val) :
    GlobalTsoAndRmwSpec
      (applyKvWrite (applyKvWrite t w1) w2)
      (applyKvWrite (applyKvWrite t w2) w1)
      op.tRmw op.observedNewestBeforeRmw := by
  refine ⟨kv_disjoint_writes_commute t w1 w2 hDisj, fun _ => theorem_rw_r_age op⟩

/-! ### 5. Sharpness Witness `W3`: Pre-Lock `TC` Increment Inverts Global TSO -/

/-- **Witness `W3`:** Grabbing `TC` before locking lets `W1` (`ts=1`) install AFTER `W2` (`ts=2`),
    leaving `physicalFinalVal = 100 ≠ 200 = tsoExpectedVal` and violating global TSO. -/
theorem w3_pre_lock_tc_inverts_tso :
    w3PreLockInversion.w1Ts < w3PreLockInversion.w2Ts ∧
    w3PreLockInversion.w2InstallTick < w3PreLockInversion.w1InstallTick ∧
    physicalFinalVal w3PreLockInversion = 100 ∧
    tsoExpectedVal w3PreLockInversion = 200 ∧
    physicalFinalVal w3PreLockInversion ≠ tsoExpectedVal w3PreLockInversion := by
  exact ⟨by decide, by decide, rfl, rfl, by decide⟩

end TimevaultCert.Proofs
