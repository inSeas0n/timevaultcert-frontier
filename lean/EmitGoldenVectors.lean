/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Golden-Vector Generator
  Emits 128 balanced exact-rational / exact-integer golden vectors across 8 families (16 each)
  using `ConstellationCore.WireJson` (0 CRLF, `tv*` helpers, 0 duplicate candidates):
    1. cow_wls_conflicts        (16 vectors: expanded CoW WLS vs non-CoW WLS & W1/W2)
    2. memlayout_page_cert      (16 vectors: `ConstellationCore.MemLayout` page/slot certification)
    3. stl_split_decay_series   (16 vectors: STL retry `r_max < h` & geometric split-decay `RatQ`)
    4. global_tso_and_rmw       (16 vectors: disjoint commutativity, post-lock TSO, RMW age, W3)
    5. mvrcu_quiesce_steps      (16 vectors: multi-thread `TryQuiesce()` & 5-chain Safe GC)
    6. qsbr_blocker_liveness    (16 vectors: QSBR UAF W4, illegal blocker W5, TWL stall W7)
    7. time_travel_and_barriers (16 vectors: `RCUTimeTravelLoad`, ranges, W6, kv-mono, barriers)
    8. outward_bound_gate       (16 vectors: 3-way outward bound gate & W8 float64 mirage)

  CLI: `lake exe emit_golden_vectors --stdout`
-/
import TimevaultCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.MemLayout
open ConstellationCore.WireJson
open TimevaultCert.Core
open TimevaultCert.Spec

/-! ### 1. Canonical Reduced Rational & JSON Helpers (`ConstellationCore.WireJson`) -/

private def tvMkRat (num : Int) (den : Nat) : RatQ :=
  if h : 0 < den then ⟨num, den, h⟩ else RatQ.ofInt num

private def tvReduceRat (q : RatQ) : RatQ :=
  if q.num == 0 then RatQ.zero
  else
    let g := Nat.gcd q.num.natAbs q.den
    if g == 0 then q
    else
      let d' := Nat.div q.den g
      if h : 0 < d' then ⟨q.num / (g : Int), d', h⟩ else q

private def tvJRat (q : RatQ) : String :=
  let r := tvReduceRat q
  jArr [jInt r.num, jNat r.den]

private def tvMkSafeBound (lo hi : RatQ) : TvOutwardBound :=
  match h : RatQ.bleRat lo hi with
  | true => ⟨lo, hi, (RatQ.bleRat_iff lo hi).mp h⟩
  | false => ⟨hi, lo, RatQ.le_of_lt ((tvBleRat_false_iff lo hi).mp h)⟩

private def tvVerdictStr : TvBoundVerdict → String
  | TvBoundVerdict.certifiedValid => "CERTIFIED_VALID"
  | TvBoundVerdict.certifiedInvalid => "CERTIFIED_INVALID"
  | TvBoundVerdict.unresolvedNumerical => "UNRESOLVED_NUMERICAL"

/-! ### 2. Family 1: `cow_wls_conflicts` (16 vectors: expanded CoW WLS vs non-CoW WLS) -/

private def pwsOverlapBool (inst1 slot1 : Nat) (repl1 : List Nat)
    (inst2 slot2 : Nat) (repl2 : List Nat) : Bool :=
  let pws1 := inst1 :: repl1
  let pws2 := inst2 :: repl2
  let shared := pws1.filter (fun n => pws2.contains n)
  shared.any (fun n =>
    !(n == inst1 && n == inst2 && slot1 != slot2 && !repl1.contains n && !repl2.contains n))

private def cowWlsOverlapBool (b inst1 slot1 : Nat) (repl1 : List Nat)
    (inst2 slot2 : Nat) (repl2 : List Nat) : Bool :=
  let hit12 := (inst1 == inst2 && slot1 == slot2) ||
               (repl1.contains inst2 && slot2 < b) ||
               (repl2.contains inst1 && slot1 < b) ||
               (repl1.any (fun n => repl2.contains n) && 0 < b)
  hit12

private def nonCowWlsOverlapBool (inst1 slot1 : Nat) (repl1 : List Nat)
    (inst2 slot2 : Nat) (repl2 : List Nat) : Bool :=
  let hitInst := inst1 == inst2 && slot1 == slot2
  let hitR1I2 := repl1.contains inst2 && slot1 == slot2
  let hitR2I1 := repl2.contains inst1 && slot2 == slot1
  let hitRR := repl1.any (fun n => repl2.contains n) && slot1 == slot2
  hitInst || hitR1I2 || hitR2I1 || hitRR

private def emitCowWls (vid : String) (b inst1 slot1 : Nat) (repl1 : List Nat)
    (inst2 slot2 : Nat) (repl2 : List Nat) : String :=
  let pwsOv := pwsOverlapBool inst1 slot1 repl1 inst2 slot2 repl2
  let cowOv := cowWlsOverlapBool b inst1 slot1 repl1 inst2 slot2 repl2
  let nonCowOv := nonCowWlsOverlapBool inst1 slot1 repl1 inst2 slot2 repl2
  let w1Locks := 1 + repl1.length * b
  let w2Locks := 1 + repl2.length * b
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "cow_wls_conflicts"),
    jField "kind" (jStr "cow_wls"),
    jField "branching" (jNat b),
    jField "inst1" (jNat inst1),
    jField "slot1" (jNat slot1),
    jField "repl1" (jNatList repl1),
    jField "inst2" (jNat inst2),
    jField "slot2" (jNat slot2),
    jField "repl2" (jNatList repl2),
    jField "pws_overlap" (jBool pwsOv),
    jField "cow_wls_overlap" (jBool cowOv),
    jField "non_cow_wls_overlap" (jBool nonCowOv),
    jField "w1_cow_lock_count" (jNat w1Locks),
    jField "w2_cow_lock_count" (jNat w2Locks)
  ]

private def buildFamily1 : List String := [
  emitCowWls "f1_w1_lost_write_fig" 4 0 0 [1, 2] 1 1 [3],
  emitCowWls "f1_same_inst_diff_slot" 8 1 0 [2] 1 3 [4],
  emitCowWls "f1_same_inst_same_slot" 8 1 2 [5] 1 2 [5],
  emitCowWls "f1_disjoint_subtrees" 16 10 1 [11] 20 2 [21],
  emitCowWls "f1_deep_split_vs_simple" 16 0 0 [1, 2, 3] 2 7 [9],
  emitCowWls "f1_deep_split_below_ns" 16 0 0 [1, 2] 5 4 [6],
  emitCowWls "f1_root_split_vs_root_simple" 4 0 0 [1, 2] 0 3 [4],
  emitCowWls "f1_two_repl_overlap_diff_slot" 8 0 0 [1, 2] 0 1 [1, 3],
  emitCowWls "f1_reverse_double_vs_simple" 8 2 5 [7] 0 1 [2, 6],
  emitCowWls "f1_wide_b64_lost_write" 64 0 0 [10, 20] 10 33 [30],
  emitCowWls "f1_wide_b64_disjoint_slots" 64 10 12 [21] 10 45 [22],
  emitCowWls "f1_same_leaf_contention" 32 5 9 [12] 5 9 [12],
  emitCowWls "f1_cascading_h4_conflict" 16 0 0 [1, 2, 3, 4] 3 15 [8],
  emitCowWls "f1_cascading_h4_disjoint" 16 0 0 [1, 2] 7 11 [8, 9],
  emitCowWls "f1_single_repl_same_slot" 4 0 2 [1] 1 2 [3],
  emitCowWls "f1_b128_parallel_leaves" 128 3 0 [100] 3 127 [200]
]

/-! ### 3. Family 2: `memlayout_page_cert` (16 vectors: `ConstellationCore.MemLayout`) -/

private def emitMemLayout (vid : String) (hdr slots sbytes align page base arena : Nat) : String :=
  let cfg : TvNodePageConfig :=
    { headerBytes := hdr
      slotCount := slots
      slotBytes := sbytes
      align := align
      pageBytes := page
      baseOff := base
      totalArenaBytes := arena }
  let padHdr := alignPad hdr align
  let slotArea := slots * sbytes
  let totalUsed := padHdr + slotArea
  let safe := tvNodePageLayoutSafe cfg
  let pow2 := isPow2Nat align
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "memlayout_page_cert"),
    jField "kind" (jStr "memlayout"),
    jField "header_bytes" (jNat hdr),
    jField "slot_count" (jNat slots),
    jField "slot_bytes" (jNat sbytes),
    jField "align" (jNat align),
    jField "page_bytes" (jNat page),
    jField "base_off" (jNat base),
    jField "total_arena_bytes" (jNat arena),
    jField "padded_header" (jNat padHdr),
    jField "slot_area_bytes" (jNat slotArea),
    jField "total_used_bytes" (jNat totalUsed),
    jField "align_is_pow2" (jBool pow2),
    jField "layout_safe" (jBool safe)
  ]

private def buildFamily2 : List String := [
  emitMemLayout "f2_ml_0_canonical_4k" 48 64 16 64 4096 4096 65536,
  emitMemLayout "f2_ml_1_exact_4k_fill" 64 252 16 64 4096 0 4096,
  emitMemLayout "f2_ml_2_page_8k" 96 200 32 64 8192 8192 131072,
  emitMemLayout "f2_ml_3_page_16k" 128 400 32 128 16384 32768 262144,
  emitMemLayout "f2_ml_4_align_8" 24 30 8 8 512 512 4096,
  emitMemLayout "f2_ml_5_align_4096" 100 100 16 4096 8192 4096 65536,
  emitMemLayout "f2_ml_6_bad_non_pow2" 48 64 16 48 4096 4096 65536,
  emitMemLayout "f2_ml_7_bad_zero_align" 48 64 16 0 4096 4096 65536,
  emitMemLayout "f2_ml_8_bad_slot_overflow" 64 253 16 64 4096 0 4096,
  emitMemLayout "f2_ml_9_bad_base_unaligned" 48 64 16 64 4096 100 65536,
  emitMemLayout "f2_ml_10_bad_arena_oob" 48 64 16 64 4096 65536 65536,
  emitMemLayout "f2_ml_11_bad_zero_slot_bytes" 48 64 0 64 4096 4096 65536,
  emitMemLayout "f2_ml_12_hdr_unaligned_padded" 50 64 16 64 4096 4096 65536,
  emitMemLayout "f2_ml_13_small_256b" 16 14 16 16 256 256 2048,
  emitMemLayout "f2_ml_14_align_1" 17 10 12 1 200 15 500,
  emitMemLayout "f2_ml_15_hdr_exceeds_page" 4097 1 16 64 4096 0 8192
]

/-! ### 4. Family 3: `stl_split_decay_series` (16 vectors: exact `RatQ` STL geometric bound) -/

private def emitStlSeries (vid : String) (alpha : RatQ) (b h reqLocks : Nat) : String :=
  let q := stlDecayRatio b
  let oneMinusQ := RatQ.sub RatQ.one q
  let sH := stlSplitDecaySum alpha b h
  let ceil := stlSplitDecayCeiling alpha b
  let lhsCleared := RatQ.mul oneMinusQ sH
  let rhsClosed := RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ q h))
  let gap := RatQ.sub ceil sH
  let rMax := stlMaxSpecRetries reqLocks
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "stl_split_decay_series"),
    jField "kind" (jStr "stl_series"),
    jField "alpha" (tvJRat alpha),
    jField "b" (jNat b),
    jField "h" (jNat h),
    jField "req_locks" (jNat reqLocks),
    jField "decay_q" (tvJRat q),
    jField "s_h" (tvJRat sH),
    jField "ceiling" (tvJRat ceil),
    jField "cleared_lhs" (tvJRat lhsCleared),
    jField "closed_rhs" (tvJRat rhsClosed),
    jField "strict_gap" (tvJRat gap),
    jField "r_max" (jNat rMax),
    jField "strict_below_ceiling" (jBool (RatQ.bltRat sH ceil)),
    jField "r_max_lt_h" (jBool (decide (rMax < h)))
  ]

private def buildFamily3 : List String := [
  emitStlSeries "f3_stl_0_paper_alpha06_b64_h4" (tvMkRat 6 100) 64 4 2,
  emitStlSeries "f3_stl_1_paper_alpha06_b64_h1" (tvMkRat 6 100) 64 1 1,
  emitStlSeries "f3_stl_2_paper_alpha06_b64_h6" (tvMkRat 6 100) 64 6 6,
  emitStlSeries "f3_stl_3_b4_h3" (tvMkRat 1 10) 4 3 3,
  emitStlSeries "f3_stl_4_b4_h5" (tvMkRat 1 10) 4 5 4,
  emitStlSeries "f3_stl_5_b3_tight_h4" (tvMkRat 1 20) 3 4 2,
  emitStlSeries "f3_stl_6_b8_h4" (tvMkRat 3 50) 8 4 3,
  emitStlSeries "f3_stl_7_b16_h5" (tvMkRat 1 16) 16 5 1,
  emitStlSeries "f3_stl_8_b32_h4" (tvMkRat 7 100) 32 4 4,
  emitStlSeries "f3_stl_9_b128_h4" (tvMkRat 6 100) 128 4 2,
  emitStlSeries "f3_stl_10_b256_h3" (tvMkRat 1 100) 256 3 3,
  emitStlSeries "f3_stl_11_high_alpha_b10" (tvMkRat 1 2) 10 4 4,
  emitStlSeries "f3_stl_12_b6_h6" (tvMkRat 1 8) 6 6 5,
  emitStlSeries "f3_stl_13_b20_h2" (tvMkRat 3 100) 20 2 1,
  emitStlSeries "f3_stl_14_b100_h3" (tvMkRat 9 200) 100 3 2,
  emitStlSeries "f3_stl_15_b5_h5" (tvMkRat 1 5) 5 5 5
]

/-! ### 5. Family 4: `global_tso_and_rmw` (16 vectors: Lemmas 4-5, Thms 1-2 & W3) -/

private def emitTsoRmw (vid : String) (k1 v1 t1 inst1 k2 v2 t2 inst2 tRmw : Nat) : String :=
  let disjoint := k1 != k2
  let tsoVal := if t1 < t2 then v2 else v1
  let physVal := if inst1 < inst2 then v2 else v1
  let tsoAligned := disjoint || (tsoVal == physVal)
  let rmwReadAge := tRmw - 1
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "global_tso_and_rmw"),
    jField "kind" (jStr "tso_rmw"),
    jField "k1" (jNat k1),
    jField "v1" (jNat v1),
    jField "t1" (jNat t1),
    jField "inst1" (jNat inst1),
    jField "k2" (jNat k2),
    jField "v2" (jNat v2),
    jField "t2" (jNat t2),
    jField "inst2" (jNat inst2),
    jField "t_rmw" (jNat tRmw),
    jField "keys_disjoint" (jBool disjoint),
    jField "tso_expected_val" (jNat tsoVal),
    jField "physical_final_val" (jNat physVal),
    jField "tso_aligned" (jBool tsoAligned),
    jField "rmw_read_age" (jNat rmwReadAge)
  ]

private def buildFamily4 : List String := [
  emitTsoRmw "f4_w3_prelock_inversion" 7 100 1 20 7 200 2 10 3,
  emitTsoRmw "f4_tso_1_postlock_ok" 7 100 1 10 7 200 2 20 3,
  emitTsoRmw "f4_tso_2_disjoint_commute" 7 100 1 20 9 200 2 10 5,
  emitTsoRmw "f4_tso_3_reverse_postlock" 4 50 5 55 4 90 2 25 6,
  emitTsoRmw "f4_tso_4_reverse_inversion" 4 50 5 25 4 90 2 55 6,
  emitTsoRmw "f4_tso_5_rmw_first" 1 11 1 2 2 22 2 3 1,
  emitTsoRmw "f4_tso_6_rmw_high" 10 500 99 100 10 600 100 101 101,
  emitTsoRmw "f4_tso_7_same_val_inversion" 3 42 1 9 3 42 2 4 10,
  emitTsoRmw "f4_tso_8_disjoint_zero" 0 1 10 30 1 2 20 15 21,
  emitTsoRmw "f4_tso_9_conflict_seq" 8 80 11 12 8 81 12 13 13,
  emitTsoRmw "f4_tso_10_conflict_gap" 8 80 11 100 8 81 50 55 51,
  emitTsoRmw "f4_tso_11_disjoint_large" 1000 1 500 900 2000 2 501 600 502,
  emitTsoRmw "f4_tso_12_rmw_age_42" 5 10 40 41 6 20 41 42 42,
  emitTsoRmw "f4_tso_13_same_key_v0" 9 0 3 10 9 7 4 20 5,
  emitTsoRmw "f4_tso_14_same_key_inv2" 9 0 3 20 9 7 4 10 5,
  emitTsoRmw "f4_tso_15_chain_rmw" 12 999 77 78 13 888 78 79 79
]

/-! ### 6. Family 5: `mvrcu_quiesce_steps` (16 vectors: `TryQuiesce()` & 5-chain Safe GC) -/

private def listMinNat (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | x :: xs => xs.foldl Nat.min x

private def listSetAt (xs : List Nat) (idx val : Nat) : List Nat :=
  (xs.zip (List.range xs.length)).map (fun p => if p.2 == idx then val else p.1)

private def emitMvRcuStep (vid : String) (tc : Nat) (tp tvis tsa tgc blockers : List Nat)
    (tid tcRead : Nat) : String :=
  let tp' := listSetAt tp tid tcRead
  let tvisNew := listMinNat tcRead tp'
  let tvis' := listSetAt tvis tid tvisNew
  let minTvis' := listMinNat tvisNew tvis'
  let tsaNew := tvMinWithList minTvis' blockers
  let tsa' := listSetAt tsa tid tsaNew
  let tgcNew := listMinNat tsaNew tsa'
  let tgc' := listSetAt tgc tid tgcNew
  let chainOk := (tgcNew ≤ tsaNew) && (tsaNew ≤ tvisNew) && (tvisNew ≤ tcRead) && (tcRead ≤ tc)
  let safeCross := tsa'.all (fun a => tgcNew ≤ a)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "mvrcu_quiesce_steps"),
    jField "kind" (jStr "mvrcu_step"),
    jField "tc" (jNat tc),
    jField "tp_in" (jNatList tp),
    jField "tvis_in" (jNatList tvis),
    jField "tsa_in" (jNatList tsa),
    jField "tgc_in" (jNatList tgc),
    jField "blockers" (jNatList blockers),
    jField "tid" (jNat tid),
    jField "tc_read" (jNat tcRead),
    jField "tp_out" (jNatList tp'),
    jField "tvis_out" (jNatList tvis'),
    jField "tsa_out" (jNatList tsa'),
    jField "tgc_out" (jNatList tgc'),
    jField "tvis_new" (jNat tvisNew),
    jField "tsa_new" (jNat tsaNew),
    jField "tgc_new" (jNat tgcNew),
    jField "chain_ok" (jBool chainOk),
    jField "safe_cross_gc" (jBool safeCross)
  ]

private def buildFamily5 : List String := [
  emitMvRcuStep "f5_mv_0_init_t0" 5 [0, 0] [0, 0] [0, 0] [0, 0] [] 0 5,
  emitMvRcuStep "f5_mv_1_second_t1" 5 [5, 0] [0, 0] [0, 0] [0, 0] [] 1 5,
  emitMvRcuStep "f5_mv_2_with_blocker" 10 [8, 9] [8, 6] [6, 6] [6, 6] [7] 0 10,
  emitMvRcuStep "f5_mv_3_two_blockers" 20 [15, 18, 12] [12, 12, 10] [10, 10, 10] [10, 10, 10] [11, 14] 2 20,
  emitMvRcuStep "f5_mv_4_drop_blocker" 25 [20, 22, 20] [20, 20, 18] [11, 11, 11] [11, 11, 11] [] 0 25,
  emitMvRcuStep "f5_mv_5_4threads_lag" 30 [30, 25, 10, 28] [10, 10, 10, 10] [10, 10, 10, 10] [10, 10, 10, 10] [15] 2 26,
  emitMvRcuStep "f5_mv_6_4threads_advance" 30 [30, 25, 26, 28] [10, 10, 25, 10] [10, 10, 10, 10] [10, 10, 10, 10] [15] 0 30,
  emitMvRcuStep "f5_mv_7_stale_tc_read" 50 [20, 40] [20, 20] [20, 20] [20, 20] [] 0 35,
  emitMvRcuStep "f5_mv_8_single_thread" 12 [4] [4] [4] [4] [6] 0 12,
  emitMvRcuStep "f5_mv_9_single_no_blk" 12 [4] [4] [4] [4] [] 0 12,
  emitMvRcuStep "f5_mv_10_equal_blocker" 15 [15, 15] [15, 15] [10, 10] [10, 10] [15] 0 15,
  emitMvRcuStep "f5_mv_11_high_blocker" 15 [15, 15] [15, 15] [10, 10] [10, 10] [20] 1 15,
  emitMvRcuStep "f5_mv_12_3t_pin_low" 40 [40, 40, 40] [40, 40, 40] [12, 12, 12] [12, 12, 12] [12, 30] 1 40,
  emitMvRcuStep "f5_mv_13_3t_release_pin" 40 [40, 40, 40] [40, 40, 40] [12, 30, 12] [12, 12, 12] [30] 2 40,
  emitMvRcuStep "f5_mv_14_zero_tc" 0 [0, 0, 0] [0, 0, 0] [0, 0, 0] [0, 0, 0] [] 1 0,
  emitMvRcuStep "f5_mv_15_tight_4t" 100 [90, 95, 92, 88] [88, 88, 88, 80] [80, 80, 80, 80] [80, 80, 80, 80] [85] 3 98
]

/-! ### 7. Family 6: `qsbr_blocker_liveness` (16 vectors: W4 UAF, W5 illegal blocker, W7 TWL stall) -/

private def emitQsbrLiveness (vid : String) (t0Tvis t0Tgc t1Tgc replTs oldTsa minTvis blk : Nat)
    (globalTc writerTwl readerTwl : Nat) : String :=
  let uafOccurs := (t0Tgc < replTs) && (replTs ≤ t1Tgc)
  let mvrcuSafe := !(t0Tvis < replTs && replTs ≤ t1Tgc)
  let newTsaRaw := tvMinWithList minTvis [blk]
  let blockerLegal := oldTsa ≤ blk
  let tsaRolledBack := newTsaRaw < oldTsa
  let twlTvis := Nat.min writerTwl readerTwl
  let tcTvis := globalTc
  let twlStalled := (0 < globalTc) && (twlTvis == 0)
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "qsbr_blocker_liveness"),
    jField "kind" (jStr "qsbr_liveness"),
    jField "t0_tvis" (jNat t0Tvis),
    jField "t0_tgc" (jNat t0Tgc),
    jField "t1_tgc" (jNat t1Tgc),
    jField "repl_ts" (jNat replTs),
    jField "old_tsa" (jNat oldTsa),
    jField "min_tvis" (jNat minTvis),
    jField "blocker" (jNat blk),
    jField "global_tc" (jNat globalTc),
    jField "writer_twl" (jNat writerTwl),
    jField "reader_twl" (jNat readerTwl),
    jField "qsbr_uaf_occurs" (jBool uafOccurs),
    jField "mvrcu_safe" (jBool mvrcuSafe),
    jField "new_tsa_raw" (jNat newTsaRaw),
    jField "blocker_legal" (jBool blockerLegal),
    jField "tsa_rolled_back" (jBool tsaRolledBack),
    jField "twl_tvis" (jNat twlTvis),
    jField "tc_tvis" (jNat tcTvis),
    jField "twl_stalled" (jBool twlStalled)
  ]

private def buildFamily6 : List String := [
  emitQsbrLiveness "f6_w4_w5_w7_canonical" 5 3 5 4 5 8 2 100 100 0,
  emitQsbrLiveness "f6_ql_1_all_clean" 5 3 5 3 5 8 6 100 100 90,
  emitQsbrLiveness "f6_ql_2_uaf_boundary" 10 4 10 10 6 12 7 50 50 50,
  emitQsbrLiveness "f6_ql_3_uaf_just_above_tgc" 10 4 10 5 6 12 6 50 50 50,
  emitQsbrLiveness "f6_ql_4_no_uaf_at_tgc" 10 4 10 4 6 12 10 50 50 50,
  emitQsbrLiveness "f6_ql_5_illegal_blk_zero" 8 5 8 6 5 10 0 20 20 10,
  emitQsbrLiveness "f6_ql_6_illegal_blk_by_one" 8 5 8 6 5 10 4 20 20 10,
  emitQsbrLiveness "f6_ql_7_legal_blk_exact" 8 5 8 5 5 10 5 20 20 10,
  emitQsbrLiveness "f6_ql_8_legal_blk_above_tvis" 8 5 8 5 5 10 15 20 20 10,
  emitQsbrLiveness "f6_ql_9_twl_ro_stall_1" 4 2 4 2 4 6 5 1 1 0,
  emitQsbrLiveness "f6_ql_10_twl_ro_stall_10k" 4 2 4 2 4 6 5 10000 10000 0,
  emitQsbrLiveness "f6_ql_11_twl_both_zero" 0 0 0 0 0 0 0 0 0 0,
  emitQsbrLiveness "f6_ql_12_twl_active_both" 12 8 12 8 8 14 9 80 75 60,
  emitQsbrLiveness "f6_ql_13_qsbr_equal_tgc" 6 6 6 6 6 6 6 30 30 30,
  emitQsbrLiveness "f6_ql_14_high_gap_uaf" 100 10 100 55 20 120 19 500 500 0,
  emitQsbrLiveness "f6_ql_15_mvrcu_pinned" 50 20 20 25 20 50 20 200 200 180
]

/-! ### 8. Family 7: `time_travel_and_barriers` (16 vectors: Thms 5-8 & W6) -/

private def emitTtBarrier (vid : String) (chainPairs : List (Nat × Nat))
    (tsa tvis tTarget tBarrier tBPrime tvisAfter tReadAfter : Nat) : String :=
  let chain := chainPairs.map (fun p => VersionEntry.mk p.1 p.2)
  let inWindow := (tsa ≤ tTarget) && (tTarget ≤ tvis)
  let resOpt := rcuTimeTravelLoad chain tTarget
  let retTs := match resOpt with | some e => e.ts | none => 0
  let retVal := match resOpt with | some e => e.val | none => 0
  let found := resOpt.isSome
  let barrierOk := (tBarrier ≤ tBPrime) && (tBPrime ≤ tvisAfter) && (tvisAfter ≤ tReadAfter)
  let readGeBarrier := tBarrier ≤ tReadAfter
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "time_travel_and_barriers"),
    jField "kind" (jStr "tt_barrier"),
    jField "chain_ts" (jNatList (chainPairs.map Prod.fst)),
    jField "chain_vals" (jNatList (chainPairs.map Prod.snd)),
    jField "tsa" (jNat tsa),
    jField "tvis" (jNat tvis),
    jField "t_target" (jNat tTarget),
    jField "t_barrier" (jNat tBarrier),
    jField "t_b_prime" (jNat tBPrime),
    jField "tvis_after" (jNat tvisAfter),
    jField "t_read_after" (jNat tReadAfter),
    jField "in_legal_window" (jBool inWindow),
    jField "found" (jBool found),
    jField "ret_ts" (jNat retTs),
    jField "ret_val" (jNat retVal),
    jField "barrier_valid" (jBool barrierOk),
    jField "read_ge_barrier" (jBool readGeBarrier)
  ]

private def buildFamily7 : List String := [
  emitTtBarrier "f7_tt_0_newest_hit" [(10, 100), (6, 60), (2, 20), (0, 1)] 2 10 10 8 9 10 12,
  emitTtBarrier "f7_tt_1_mid_hit" [(10, 100), (6, 60), (2, 20), (0, 1)] 2 10 7 5 5 6 6,
  emitTtBarrier "f7_tt_2_exact_mid" [(10, 100), (6, 60), (2, 20), (0, 1)] 2 10 6 5 6 7 9,
  emitTtBarrier "f7_tt_3_exact_tsa" [(10, 100), (6, 60), (2, 20), (0, 1)] 2 10 2 2 2 2 2,
  emitTtBarrier "f7_tt_4_base_zero" [(10, 100), (6, 60), (2, 20), (0, 1)] 0 10 1 0 1 2 5,
  emitTtBarrier "f7_tt_5_w6_out_of_window" [(10, 100), (7, 70), (2, 20), (0, 1)] 2 5 8 5 6 8 8,
  emitTtBarrier "f7_tt_6_below_tsa" [(10, 100), (6, 60), (2, 20), (0, 1)] 4 10 2 4 4 5 5,
  emitTtBarrier "f7_tt_7_single_base" [(0, 42)] 0 5 5 3 4 5 7,
  emitTtBarrier "f7_tt_8_regular_range_tvis" [(15, 150), (12, 120), (9, 90), (0, 0)] 5 12 12 10 10 12 15,
  emitTtBarrier "f7_tt_9_skip_above_tvis" [(25, 250), (18, 180), (11, 110), (0, 5)] 5 15 15 12 15 15 15,
  emitTtBarrier "f7_tt_10_empty_chain" [] 0 10 5 5 5 5 5,
  emitTtBarrier "f7_tt_11_deep_chain" [(50, 500), (40, 400), (30, 300), (20, 200), (10, 100), (0, 10)] 10 45 25 20 22 25 30,
  emitTtBarrier "f7_tt_12_barrier_tight" [(20, 200), (10, 100), (0, 1)] 5 20 15 20 20 20 20,
  emitTtBarrier "f7_tt_13_barrier_gap" [(20, 200), (10, 100), (0, 1)] 5 20 10 10 15 18 25,
  emitTtBarrier "f7_tt_14_no_match_above_target" [(10, 100), (5, 50)] 1 10 3 1 2 3 4,
  emitTtBarrier "f7_tt_15_singleton_window" [(8, 88), (4, 44), (0, 4)] 6 6 6 6 6 6 9
]

/-! ### 9. Family 8: `outward_bound_gate` (16 vectors: fail-closed 3-way gate & W8 mirage) -/

private def emitOutwardGate (vid : String) (lLo lHi rLo rHi pad : RatQ) : String :=
  let bL := tvMkSafeBound lLo lHi
  let bR := tvMkSafeBound rLo rHi
  let wLo := RatQ.sub bL.lo pad
  let wHi := RatQ.add bL.hi pad
  let bW := tvMkSafeBound wLo wHi
  let vRaw := tvOutwardLeGate bL bR
  let vWide := tvOutwardLeGate bW bR
  let width := RatQ.sub bW.hi bW.lo
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr "outward_bound_gate"),
    jField "kind" (jStr "outward_gate"),
    jField "lhs_lo" (tvJRat lLo),
    jField "lhs_hi" (tvJRat lHi),
    jField "rhs_lo" (tvJRat rLo),
    jField "rhs_hi" (tvJRat rHi),
    jField "pad" (tvJRat pad),
    jField "verdict_raw" (jStr (tvVerdictStr vRaw)),
    jField "verdict_widened" (jStr (tvVerdictStr vWide)),
    jField "widened_width" (tvJRat width)
  ]

private def buildFamily8 : List String := [
  emitOutwardGate "f8_w8_float64_mirage" w8FloatMirageVal w8FloatMirageVal w8SlaCap w8SlaCap w8RoundPad,
  emitOutwardGate "f8_og_1_strict_valid" (tvMkRat 6 100) (tvMkRat 61 1000) (tvMkRat 7 100) (tvMkRat 7 100) (tvMkRat 1 1000),
  emitOutwardGate "f8_og_2_exact_tie" (tvMkRat 48 775) (tvMkRat 48 775) (tvMkRat 48 775) (tvMkRat 48 775) RatQ.zero,
  emitOutwardGate "f8_og_3_tie_padded_unresolved" (tvMkRat 48 775) (tvMkRat 48 775) (tvMkRat 48 775) (tvMkRat 48 775) (tvMkRat 1 1000000),
  emitOutwardGate "f8_og_4_strict_invalid" (tvMkRat 1 10) (tvMkRat 11 100) (tvMkRat 8 100) (tvMkRat 8 100) (tvMkRat 1 100),
  emitOutwardGate "f8_og_5_invalid_padded_unresolved" (tvMkRat 81 1000) (tvMkRat 82 1000) (tvMkRat 80 1000) (tvMkRat 80 1000) (tvMkRat 2 1000),
  emitOutwardGate "f8_og_6_overlap_unresolved" (tvMkRat 5 100) (tvMkRat 9 100) (tvMkRat 7 100) (tvMkRat 7 100) RatQ.zero,
  emitOutwardGate "f8_og_7_tiny_ulp_mirage" (tvMkRat 999999999 1000000000) (tvMkRat 999999999 1000000000) RatQ.one RatQ.one (tvMkRat 2 1000000000),
  emitOutwardGate "f8_og_8_tiny_ulp_safe" (tvMkRat 999999990 1000000000) (tvMkRat 999999995 1000000000) RatQ.one RatQ.one (tvMkRat 4 1000000000),
  emitOutwardGate "f8_og_9_tiny_ulp_invalid" (tvMkRat 1000000005 1000000000) (tvMkRat 1000000010 1000000000) RatQ.one RatQ.one (tvMkRat 4 1000000000),
  emitOutwardGate "f8_og_10_b4_s3_below_ceil" (tvMkRat 7 40) (tvMkRat 7 40) (tvMkRat 1 5) (tvMkRat 1 5) (tvMkRat 1 1000),
  emitOutwardGate "f8_og_11_b4_s3_above_low_cap" (tvMkRat 7 40) (tvMkRat 7 40) (tvMkRat 1 10) (tvMkRat 1 10) (tvMkRat 1 1000),
  emitOutwardGate "f8_og_12_nested_unresolved" (tvMkRat 1 10) (tvMkRat 9 10) (tvMkRat 4 10) (tvMkRat 5 10) (tvMkRat 1 100),
  emitOutwardGate "f8_og_13_zero_valid" RatQ.zero RatQ.zero RatQ.zero (tvMkRat 1 1000) RatQ.zero,
  emitOutwardGate "f8_og_14_neg_valid" (tvMkRat (-5) 1) (tvMkRat (-1) 1) RatQ.zero RatQ.one (tvMkRat 1 2),
  emitOutwardGate "f8_og_15_both_wide_valid" (tvMkRat 1 5) (tvMkRat 1 4) (tvMkRat 3 10) (tvMkRat 7 20) (tvMkRat 1 40)
]

private def tvRenderGoldenVectorsJson : String :=
  let allVecs : List String :=
    buildFamily1 ++ buildFamily2 ++ buildFamily3 ++ buildFamily4 ++
    buildFamily5 ++ buildFamily6 ++ buildFamily7 ++ buildFamily8
  let lines := allVecs.map fun v => "    " ++ v
  let vecsBlock := "[\n" ++ String.intercalate ",\n" lines ++ "\n  ]"
  "{\n" ++
  "  \"schema_version\": \"timevaultcert.golden_vectors.v1\",\n" ++
  "  \"paper_arxiv\": \"2611.41404\",\n" ++
  "  \"total_vectors\": " ++ toString allVecs.length ++ ",\n" ++
  "  \"families\": 8,\n" ++
  "  \"vectors_per_family\": 16,\n" ++
  "  \"vectors\": " ++ vecsBlock ++ "\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := tvRenderGoldenVectorsJson
  if args.contains "--stdout" then
    IO.print payload
  else
    let outPath : System.FilePath := "../artifacts/golden_vectors.json"
    IO.FS.writeFile outPath payload
    IO.println s!"Wrote {outPath} ({payload.length} chars)"
