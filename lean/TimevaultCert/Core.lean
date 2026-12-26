/-
  TimevaultCert.Core — Project-Owned Exact RatQ Algebra, Geometric Split-Decay Series,
  Finite Minimum Monotonicity & Outward Rational Bound Gate (`tv*` prefix, 0 duplicate candidates).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import Vendor.ConstellationCoreSingle
import TimevaultCert.Spec.SecuritySpec

namespace TimevaultCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open TimevaultCert.Spec

/-! ### 1. Exact `tv*` Rational Constructors, Powers & Order Lemmas -/

def tvFrac (p : Int) (q : Nat) (hq : 0 < q) : RatQ := ⟨p, q, hq⟩

def tvTwo : RatQ := RatQ.ofInt 2

def tvPowQ (a : RatQ) : Nat → RatQ
  | 0 => RatQ.one
  | k + 1 => RatQ.mul a (tvPowQ a k)

/-- Exact raw rational division (returns `0` on zero denominator; exact inverse when `b > 0`). -/
def tvDivRaw (a b : RatQ) : RatQ :=
  if hpos : (0 : Int) < b.num then
    ⟨a.num * (b.den : Int), a.den * b.num.toNat,
      Nat.mul_pos a.den_pos (RatQ.int_toNat_pos_of_pos hpos)⟩
  else if hneg : b.num < (0 : Int) then
    ⟨-(a.num * (b.den : Int)), a.den * (-b.num).toNat,
      Nat.mul_pos a.den_pos (RatQ.int_toNat_pos_of_pos (Int.neg_pos_of_neg hneg))⟩
  else
    RatQ.zero

theorem tvZero_lt_iff (a : RatQ) : RatQ.lt RatQ.zero a ↔ (0 : Int) < a.num := by
  constructor
  · exact RatQ.pos_num_of_zero_lt
  · intro h
    show (0 : Int) * (a.den : Int) < a.num * ((1 : Nat) : Int)
    rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
    exact h

theorem tvOfNat_pos (n : Nat) (h : 0 < n) : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
  rw [tvZero_lt_iff]
  exact Int.ofNat_lt.mpr h

theorem tvOfNat_nonneg (n : Nat) : RatQ.le RatQ.zero (RatQ.ofNat n) := by
  rw [RatQ.zero_le_iff]
  exact Int.natCast_nonneg n

theorem tvBleRat_false_iff (a b : RatQ) : RatQ.bleRat a b = false ↔ RatQ.lt b a := by
  unfold RatQ.bleRat
  constructor
  · intro h
    exact Int.lt_of_not_ge (of_decide_eq_false h)
  · intro h
    exact decide_eq_false (Int.not_le.mpr h)

theorem tvBltRat_false_iff (a b : RatQ) : RatQ.bltRat a b = false ↔ RatQ.le b a := by
  unfold RatQ.bltRat
  constructor
  · intro h
    exact Int.le_of_not_gt (of_decide_eq_false h)
  · intro h
    exact decide_eq_false (Int.not_lt.mpr h)

theorem tvNot_le_of_lt {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.le b a :=
  Int.not_le.mpr h

theorem tvLt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) : RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_lt hbc)

theorem tvLe_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') (h : RatQ.le a b) : RatQ.le a' b' :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_trans h (RatQ.le_of_eqv hb))

theorem tvLt_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') (h : RatQ.lt a b) : RatQ.lt a' b' :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.lt_of_lt_of_le h (RatQ.le_of_eqv hb))

theorem tvLt_or_ge (a b : RatQ) : RatQ.lt a b ∨ RatQ.le b a := by
  cases h : RatQ.bleRat b a with
  | true => exact Or.inr ((RatQ.bleRat_iff b a).mp h)
  | false => exact Or.inl ((tvBleRat_false_iff b a).mp h)

/-! ### 2. `RatQ` Ring Identities -/

theorem tvNeg_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem tvAdd_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.add a b) (RatQ.add a' b') :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv ha) (RatQ.le_of_eqv hb))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_of_eqv (RatQ.eqv_symm hb)))

theorem tvSub_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.sub a b) (RatQ.sub a' b') :=
  tvAdd_eqv_congr ha (tvNeg_eqv_congr hb)

theorem tvMul_eqv_congr {a a' b b' : RatQ}
    (ha : RatQ.eqv a a') (hb : RatQ.eqv b b') :
    RatQ.eqv (RatQ.mul a b) (RatQ.mul a' b') := by
  show (a.num * b.num) * ((a'.den * b'.den : Nat) : Int) =
       (a'.num * b'.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num b.num (a'.den : Int) (b'.den : Int)]
  rw [RatQ.int_mul4 a'.num b'.num (a.den : Int) (b.den : Int)]
  rw [ha, hb]

theorem tvAdd_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem tvZero_add_eqv (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (tvAdd_zero_eqv a)

theorem tvAdd_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  have hd : ((a.den * (b.den * c.den) : Nat) : Int) = (((a.den * b.den) * c.den : Nat) : Int) := by
    rw [Nat.mul_assoc]
  rw [hd]
  apply congrArg (fun x => x * (((a.den * b.den) * c.den : Nat) : Int))
  rw [Int.add_mul, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [Int.mul_assoc b.num (a.den : Int) (c.den : Int), Int.mul_comm (a.den : Int) (c.den : Int),
      ← Int.mul_assoc b.num (c.den : Int) (a.den : Int)]
  rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num (b.den : Int) (a.den : Int)]
  rw [Int.add_assoc]

theorem tvAdd_neg_self_eqv (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem tvSub_self_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  tvAdd_neg_self_eqv a

theorem tvMul_one_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem tvOne_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (tvMul_one_eqv a)

theorem tvMul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem tvZero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (tvMul_zero_eqv a)

theorem tvMul_assoc_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem tvMul_neg_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem tvNeg_mul_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem tvMul_add_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
        (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
        ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have hL :
      (a.num * (b.num * (c.den : Int))) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      ((a.num * b.num) * ((a.den : Int) * (c.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => (a.num * b.num) * x)
    rw [Int.mul_comm (c.den : Int) (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))]
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) ((a.den : Int) * (b.den : Int)) (c.den : Int)]
    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have hR :
      (a.num * (c.num * (b.den : Int))) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      ((a.num * c.num) * ((a.den : Int) * (b.den : Int))) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun x => (a.num * c.num) * x)
    rw [Int.mul_comm (b.den : Int)]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int)) (b.den : Int)]
    apply congrArg (fun x => ((a.den : Int) * (b.den : Int)) * x)
    rw [Int.mul_assoc (a.den : Int) (c.den : Int) (b.den : Int), Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [hL, hR]

theorem tvAdd_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  refine RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.add a b) c) ?_
  refine RatQ.eqv_trans (tvMul_add_eqv c a b) ?_
  exact tvAdd_eqv_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)

theorem tvMul_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (tvMul_add_eqv a b (RatQ.neg c))
    (tvAdd_eqv_congr (RatQ.eqv_refl _) (tvMul_neg_eqv a c))

theorem tvSub_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (tvAdd_mul_eqv a (RatQ.neg b) c)
    (tvAdd_eqv_congr (RatQ.eqv_refl _) (tvNeg_mul_eqv b c))

theorem tvSub_pos_iff (a b : RatQ) : RatQ.lt RatQ.zero (RatQ.sub a b) ↔ RatQ.lt b a := by
  rw [tvZero_lt_iff]
  show (0 : Int) < a.num * (b.den : Int) + (-b.num) * (a.den : Int) ↔
       b.num * (a.den : Int) < a.num * (b.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_pos

theorem tvSub_lt_self_of_pos {a p : RatQ} (hp : RatQ.lt RatQ.zero p) :
    RatQ.lt (RatQ.sub a p) a := by
  have h : RatQ.lt RatQ.zero (RatQ.sub a (RatQ.sub a p)) := by
    have heqv : RatQ.eqv (RatQ.sub a (RatQ.sub a p)) p := by
      unfold RatQ.sub
      show (a.num * ((a.den * p.den : Nat) : Int) +
            (-(a.num * (p.den : Int) + (-p.num) * (a.den : Int))) * (a.den : Int)) * (p.den : Int) =
           p.num * ((a.den * (a.den * p.den) : Nat) : Int)
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.neg_add, Int.neg_mul, Int.neg_neg]
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
      have h1 : a.num * ((a.den : Int) * (p.den : Int)) * (p.den : Int) =
                a.num * (p.den : Int) * (a.den : Int) * (p.den : Int) := by
        apply congrArg (fun x => x * (p.den : Int))
        rw [Int.mul_comm (a.den : Int) (p.den : Int), ← Int.mul_assoc]
      rw [h1, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      rw [Int.mul_assoc p.num (a.den : Int) (a.den : Int)]
      rw [Int.mul_assoc p.num ((a.den : Int) * (a.den : Int)) (p.den : Int)]
      apply congrArg (fun x => p.num * x)
      rw [Int.mul_assoc (a.den : Int) (a.den : Int) (p.den : Int)]
    exact tvLt_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm heqv) hp
  exact (tvSub_pos_iff a (RatQ.sub a p)).mp h

theorem tvMul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  rw [tvZero_lt_iff] at ha hb ⊢
  exact RatQ.int_mul_pos ha hb

theorem tvMul_lt_mul_of_pos_left {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have hsub : RatQ.lt RatQ.zero (RatQ.sub b a) := (tvSub_pos_iff b a).mpr h
  have hprod : RatQ.lt RatQ.zero (RatQ.mul c (RatQ.sub b a)) := tvMul_pos hc hsub
  have hprod2 : RatQ.lt RatQ.zero (RatQ.sub (RatQ.mul c b) (RatQ.mul c a)) :=
    tvLt_congr (RatQ.eqv_refl _) (tvMul_sub_eqv c b a) hprod
  exact (tvSub_pos_iff (RatQ.mul c b) (RatQ.mul c a)).mp hprod2

theorem tvMul_lt_mul_of_pos_right {a b c : RatQ} (h : RatQ.lt a b) (hc : RatQ.lt RatQ.zero c) :
    RatQ.lt (RatQ.mul a c) (RatQ.mul b c) :=
  tvLt_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b) (tvMul_lt_mul_of_pos_left h hc)

theorem tvDivPos_mul_cancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have hto : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbpos)
  show ((a.num * (b.den : Int)) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hto]
  rw [Int.mul_assoc a.num (b.den : Int) b.num]
  rw [Int.mul_assoc a.num ((b.den : Int) * b.num) (a.den : Int)]
  apply congrArg (fun x => a.num * x)
  rw [Int.mul_comm ((b.den : Int) * b.num) (a.den : Int)]
  rw [Int.mul_comm (b.den : Int) b.num, ← Int.mul_assoc (a.den : Int) b.num (b.den : Int)]

theorem tvDivRaw_eqv_divPos (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (tvDivRaw a b) (RatQ.divPos a b hb) := by
  have hpos : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  unfold tvDivRaw RatQ.divPos
  split
  · exact RatQ.eqv_refl _
  · next hnot => exact False.elim (hnot hpos)

theorem tvDivRaw_mul_cancel {a b : RatQ} (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (tvDivRaw a b) b) a :=
  RatQ.eqv_trans (tvMul_eqv_congr (tvDivRaw_eqv_divPos a b hb) (RatQ.eqv_refl b))
    (tvDivPos_mul_cancel a b hb)

theorem tvLt_divPos_iff_of_pos (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt c (RatQ.divPos a b hb) ↔ RatQ.lt (RatQ.mul c b) a := by
  constructor
  · intro h
    have h1 := tvMul_lt_mul_of_pos_right h hb
    exact tvLt_congr (RatQ.eqv_refl _) (tvDivPos_mul_cancel a b hb) h1
  · intro h
    cases tvLt_or_ge c (RatQ.divPos a b hb) with
    | inl hlt => exact hlt
    | inr hge =>
      have hmul := RatQ.mul_le_mul_of_nonneg_right hge (RatQ.le_of_lt hb)
      have haLe : RatQ.le a (RatQ.mul c b) :=
        tvLe_congr (tvDivPos_mul_cancel a b hb) (RatQ.eqv_refl _) hmul
      exact False.elim (tvNot_le_of_lt h haLe)

theorem tvPowQ_pos {a : RatQ} (ha : RatQ.lt RatQ.zero a) :
    ∀ k : Nat, RatQ.lt RatQ.zero (tvPowQ a k)
  | 0 => (tvZero_lt_iff RatQ.one).mpr (by decide)
  | k + 1 => tvMul_pos ha (tvPowQ_pos ha k)

/-! ### 3. Exact Geometric Series `s(h) = ∑_{n=0}^{h-1} alpha * q^n` -/

/-- Exact rational geometric sum `∑_{n=0}^{h-1} alpha * q^n`. -/
def tvGeoSum (alpha q : RatQ) : Nat → RatQ
  | 0 => RatQ.zero
  | h + 1 => RatQ.add (tvGeoSum alpha q h) (RatQ.mul alpha (tvPowQ q h))

/-- Telescoping identity `(1 - q) * ∑_{n=0}^{h-1} alpha * q^n == alpha * (1 - q^h)`. -/
theorem tvGeoSum_telescope (alpha q : RatQ) :
    ∀ h : Nat, RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one q) (tvGeoSum alpha q h))
                        (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ q h)))
  | 0 => by
    have hl : RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one q) RatQ.zero) RatQ.zero := tvMul_zero_eqv _
    have hr : RatQ.eqv (RatQ.mul alpha (RatQ.sub RatQ.one RatQ.one)) RatQ.zero :=
      RatQ.eqv_trans (tvMul_eqv_congr (RatQ.eqv_refl alpha) (tvSub_self_eqv RatQ.one)) (tvMul_zero_eqv alpha)
    exact RatQ.eqv_trans hl (RatQ.eqv_symm hr)
  | h + 1 => by
    have ih := tvGeoSum_telescope alpha q h
    let term := RatQ.mul alpha (tvPowQ q h)
    have hsplit : RatQ.eqv
        (RatQ.mul (RatQ.sub RatQ.one q) (RatQ.add (tvGeoSum alpha q h) term))
        (RatQ.add (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ q h)))
                  (RatQ.mul (RatQ.sub RatQ.one q) term)) :=
      RatQ.eqv_trans (tvMul_add_eqv (RatQ.sub RatQ.one q) (tvGeoSum alpha q h) term)
        (tvAdd_eqv_congr ih (RatQ.eqv_refl _))
    have hterm : RatQ.eqv (RatQ.mul (RatQ.sub RatQ.one q) term)
                          (RatQ.mul alpha (RatQ.sub (tvPowQ q h) (tvPowQ q (h + 1)))) := by
      have h1 := tvSub_mul_eqv RatQ.one q term
      have h2 := tvSub_eqv_congr (tvOne_mul_eqv term) (RatQ.eqv_refl (RatQ.mul q term))
      have h3 : RatQ.eqv (RatQ.mul q (RatQ.mul alpha (tvPowQ q h)))
                         (RatQ.mul alpha (RatQ.mul q (tvPowQ q h))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (tvMul_assoc_eqv q alpha (tvPowQ q h)))
          (RatQ.eqv_trans (tvMul_eqv_congr (RatQ.mul_comm_eqv q alpha) (RatQ.eqv_refl _))
            (tvMul_assoc_eqv alpha q (tvPowQ q h)))
      exact RatQ.eqv_trans h1
        (RatQ.eqv_trans h2
          (RatQ.eqv_trans (tvSub_eqv_congr (RatQ.eqv_refl _) h3)
            (RatQ.eqv_symm (tvMul_sub_eqv alpha (tvPowQ q h) (tvPowQ q (h + 1))))))
    have hcombine : RatQ.eqv
        (RatQ.add (RatQ.sub RatQ.one (tvPowQ q h)) (RatQ.sub (tvPowQ q h) (tvPowQ q (h + 1))))
        (RatQ.sub RatQ.one (tvPowQ q (h + 1))) := by
      unfold RatQ.sub
      refine RatQ.eqv_trans (tvAdd_assoc_eqv RatQ.one (RatQ.neg (tvPowQ q h)) _) ?_
      refine RatQ.eqv_trans (tvAdd_eqv_congr (RatQ.eqv_refl RatQ.one)
        (RatQ.eqv_trans (RatQ.eqv_symm (tvAdd_assoc_eqv (RatQ.neg (tvPowQ q h)) (tvPowQ q h) _))
          (RatQ.eqv_trans (tvAdd_eqv_congr
            (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg (tvPowQ q h)) (tvPowQ q h)) (tvAdd_neg_self_eqv _))
            (RatQ.eqv_refl _))
            (tvZero_add_eqv _)))) ?_
      exact RatQ.eqv_refl _
    exact RatQ.eqv_trans hsplit
      (RatQ.eqv_trans (tvAdd_eqv_congr (RatQ.eqv_refl _) hterm)
        (RatQ.eqv_trans (RatQ.eqv_symm (tvMul_add_eqv alpha _ _))
          (tvMul_eqv_congr (RatQ.eqv_refl alpha) hcombine)))

/-- Strict geometric series ceiling: for `alpha > 0` and `q > 0`, `(1 - q) * s(h) < alpha`. -/
theorem tvGeoSum_strict_bound {alpha q : RatQ}
    (hAlpha : RatQ.lt RatQ.zero alpha) (hqPos : RatQ.lt RatQ.zero q) (h : Nat) :
    RatQ.lt (RatQ.mul (RatQ.sub RatQ.one q) (tvGeoSum alpha q h)) alpha := by
  have hpowPos : RatQ.lt RatQ.zero (tvPowQ q h) := tvPowQ_pos hqPos h
  have hsubLt : RatQ.lt (RatQ.sub RatQ.one (tvPowQ q h)) RatQ.one := tvSub_lt_self_of_pos hpowPos
  have hmulLt : RatQ.lt (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ q h))) (RatQ.mul alpha RatQ.one) :=
    tvMul_lt_mul_of_pos_left hsubLt hAlpha
  have hrhs : RatQ.lt (RatQ.mul alpha (RatQ.sub RatQ.one (tvPowQ q h))) alpha :=
    tvLt_congr (RatQ.eqv_refl _) (tvMul_one_eqv alpha) hmulLt
  exact tvLt_congr (RatQ.eqv_symm (tvGeoSum_telescope alpha q h)) (RatQ.eqv_refl alpha) hrhs

/-! ### 4. Finite Array Minimum & List-Blocker Minimum (`tvFinMin`, `tvMinWithList`) -/

/-- Exact minimum over a nonempty `Fin N → Nat` array. -/
def tvFinMin : {N : Nat} → (0 < N) → (Fin N → Nat) → Nat
  | 0, h, _ => False.elim (Nat.not_lt_zero 0 h)
  | 1, _, f => f ⟨0, Nat.zero_lt_one⟩
  | n + 2, _, f =>
    Nat.min (tvFinMin (Nat.zero_lt_succ n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)

theorem tvFinMin_le : ∀ {N : Nat} (hN : 0 < N) (f : Fin N → Nat) (j : Fin N),
    tvFinMin hN f ≤ f j
  | 0, hN, _, _ => False.elim (Nat.not_lt_zero 0 hN)
  | 1, _, f, j => by
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
      cases j with
      | mk v hv =>
        cases v with
        | zero => rfl
        | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hv))
    rw [hj]
    exact Nat.le_refl _
  | n + 2, _, f, j => by
    show Nat.min (tvFinMin (Nat.zero_lt_succ n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                 (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) ≤ f j
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with
    | inl hlt =>
      have ih := tvFinMin_le (Nat.zero_lt_succ n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨j.val, hlt⟩
      exact Nat.le_trans (Nat.min_le_left _ _) ih
    | inr heq =>
      have hj : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := Fin.eq_of_val_eq heq
      rw [hj]
      exact Nat.min_le_right _ _

theorem tvLe_finMin : ∀ {N : Nat} (hN : 0 < N) (f : Fin N → Nat) (c : Nat),
    (∀ j : Fin N, c ≤ f j) → c ≤ tvFinMin hN f
  | 0, hN, _, _, _ => False.elim (Nat.not_lt_zero 0 hN)
  | 1, _, f, _, hall => hall ⟨0, Nat.zero_lt_one⟩
  | n + 2, _, f, c, hall => by
    show c ≤ Nat.min (tvFinMin (Nat.zero_lt_succ n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
    exact Nat.le_min.mpr
      ⟨tvLe_finMin (Nat.zero_lt_succ n) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) c
        (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
       hall ⟨n + 1, Nat.lt_succ_self (n + 1)⟩⟩

theorem tvFinMin_mono {N : Nat} (hN : 0 < N) {f g : Fin N → Nat}
    (h : ∀ j : Fin N, f j ≤ g j) : tvFinMin hN f ≤ tvFinMin hN g :=
  tvLe_finMin hN g (tvFinMin hN f) (fun j => Nat.le_trans (tvFinMin_le hN f j) (h j))

/-- Pointwise array update at index `i`. -/
def tvFinUpdate {N : Nat} (f : Fin N → Nat) (i : Fin N) (v : Nat) : Fin N → Nat :=
  fun j => if j = i then v else f j

theorem tvFinUpdate_self {N : Nat} (f : Fin N → Nat) (i : Fin N) (v : Nat) :
    tvFinUpdate f i v i = v := by
  unfold tvFinUpdate
  simp

theorem tvFinUpdate_other {N : Nat} (f : Fin N → Nat) {i j : Fin N} (hne : j ≠ i) (v : Nat) :
    tvFinUpdate f i v j = f j := by
  unfold tvFinUpdate
  simp [hne]

theorem tvFinUpdate_le_of_le {N : Nat} (f : Fin N → Nat) (i : Fin N) (v : Nat)
    (h : f i ≤ v) (j : Fin N) : f j ≤ tvFinUpdate f i v j := by
  unfold tvFinUpdate
  split
  · next heq =>
    rw [heq]
    exact h
  · exact Nat.le_refl (f j)

/-- Exact minimum of a base timestamp `base` and all active GC blockers `bs`. -/
def tvMinWithList (base : Nat) : List Nat → Nat
  | [] => base
  | b :: rest => Nat.min b (tvMinWithList base rest)

theorem tvMinWithList_le_base (base : Nat) : ∀ bs : List Nat, tvMinWithList base bs ≤ base
  | [] => Nat.le_refl base
  | _ :: rest => Nat.le_trans (Nat.min_le_right _ _) (tvMinWithList_le_base base rest)

theorem tvMinWithList_le_mem (base : Nat) : ∀ (bs : List Nat) (x : Nat), x ∈ bs →
    tvMinWithList base bs ≤ x
  | [], _, hx => by cases hx
  | b :: rest, x, hx => by
    cases hx with
    | head => exact Nat.min_le_left b _
    | tail _ hmem => exact Nat.le_trans (Nat.min_le_right b _) (tvMinWithList_le_mem base rest x hmem)

theorem tvLe_minWithList (base c : Nat) : ∀ bs : List Nat,
    c ≤ base → (∀ x, x ∈ bs → c ≤ x) → c ≤ tvMinWithList base bs
  | [], hbase, _ => hbase
  | b :: rest, hbase, hall =>
    Nat.le_min.mpr
      ⟨hall b (List.Mem.head rest),
       tvLe_minWithList base c rest hbase (fun x hx => hall x (List.Mem.tail b hx))⟩

/-! ### 5. Fail-Closed 3-Way Outward Rational Bound Gate (`tvOutwardLeGate`) -/

inductive TvBoundVerdict where
  | certifiedValid
  | certifiedInvalid
  | unresolvedNumerical
deriving DecidableEq, Repr

/-- Exact outward rational enclosure `[lo, hi]` with constructive validity `lo <= hi`. -/
structure TvOutwardBound where
  lo : RatQ
  hi : RatQ
  valid : RatQ.le lo hi

def tvBoundContains (b : TvOutwardBound) (x : RatQ) : Prop :=
  RatQ.le b.lo x ∧ RatQ.le x b.hi

def tvCheckBoundContains (b : TvOutwardBound) (x : RatQ) : Bool :=
  RatQ.bleRat b.lo x && RatQ.bleRat x b.hi

/-- Fail-closed 3-way comparison gate for `lhs <= rhs` given outward enclosures. -/
def tvOutwardLeGate (bL bR : TvOutwardBound) : TvBoundVerdict :=
  if RatQ.bleRat bL.hi bR.lo then TvBoundVerdict.certifiedValid
  else if RatQ.bltRat bR.hi bL.lo then TvBoundVerdict.certifiedInvalid
  else TvBoundVerdict.unresolvedNumerical

theorem tvCheckBoundContains_sound (b : TvOutwardBound) (x : RatQ)
    (h : tvCheckBoundContains b x = true) : tvBoundContains b x :=
  ⟨(RatQ.bleRat_iff b.lo x).mp (bool_and_left h),
   (RatQ.bleRat_iff x b.hi).mp (bool_and_right h)⟩

/-- Soundness of the fail-closed 3-way outward bound gate (discharging Tier-1 `OutwardBoundGateSpec`). -/
theorem tvOutwardLeGate_sound (bL bR : TvOutwardBound) (lhs rhs : RatQ) :
    OutwardBoundGateSpec bL.lo bL.hi bR.lo bR.hi lhs rhs
      (tvOutwardLeGate bL bR = TvBoundVerdict.certifiedValid)
      (tvOutwardLeGate bL bR = TvBoundVerdict.certifiedInvalid) := by
  intro hL hR
  refine ⟨?_, ?_, ?_⟩
  · intro hVal
    unfold tvOutwardLeGate at hVal
    cases h1 : RatQ.bleRat bL.hi bR.lo with
    | true =>
      exact RatQ.le_trans hL.2 (RatQ.le_trans ((RatQ.bleRat_iff bL.hi bR.lo).mp h1) hR.1)
    | false =>
      rw [h1] at hVal
      cases h2 : RatQ.bltRat bR.hi bL.lo <;> rw [h2] at hVal <;> exact TvBoundVerdict.noConfusion hVal
  · intro hInv
    unfold tvOutwardLeGate at hInv
    cases h1 : RatQ.bleRat bL.hi bR.lo with
    | true =>
      rw [h1] at hInv
      exact TvBoundVerdict.noConfusion hInv
    | false =>
      rw [h1] at hInv
      cases h2 : RatQ.bltRat bR.hi bL.lo with
      | true =>
        exact RatQ.lt_of_le_of_lt hR.2 (RatQ.lt_of_lt_of_le ((RatQ.bltRat_iff bR.hi bL.lo).mp h2) hL.1)
      | false =>
        rw [h2] at hInv
        exact TvBoundVerdict.noConfusion hInv
  · intro hBoth
    have heq := hBoth.1.symm.trans hBoth.2
    exact TvBoundVerdict.noConfusion heq

end TimevaultCert.Core
