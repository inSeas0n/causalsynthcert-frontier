/-
  CausalSynthCert.RatQBridge — Constructive Exact Rational Ring, Order & Sum Algebra
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Extends `ConstellationCore.RatQ` and `ConstellationCore.LinAlg` without shadowing canon symbols.
-/
import Vendor.ConstellationCoreSingle

namespace CausalSynthCert.RatQBridge

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-! ### Core `Int` Ring Helpers (Zero Choice) -/

theorem csIntAddSwap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

theorem csIntSubSub (a b c : Int) : (a - b) - c = a - (b + c) := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]

theorem csIntAddSubCancel (a b : Int) : (a - b) + b = a := by
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero]

theorem csIntSubAddCancel (a b : Int) : a + (b - a) = b := by
  rw [Int.add_comm, csIntAddSubCancel]

theorem csIntNegMulRight (a b : Int) : a * (-b) = -(a * b) := Int.mul_neg a b

theorem csIntNegMulLeft (a b : Int) : (-a) * b = -(a * b) := Int.neg_mul a b

/-! ### `RatQ` Equivalence, Congruence & Ring Laws -/

theorem csRatEqvOfEq {a b : RatQ} (h : a = b) : RatQ.eqv a b := by
  rw [h]
  exact RatQ.eqv_refl b

theorem csRatAddCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2) :
    RatQ.eqv (RatQ.add a1 b1) (RatQ.add a2 b2) := by
  show (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
       (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    rw [int_mul4 a1.num (b1.den : Int) (a2.den : Int) (b2.den : Int), ha,
        Int.mul_comm (b1.den : Int) (b2.den : Int),
        ← int_mul4 a2.num (b2.den : Int) (a1.den : Int) (b1.den : Int)]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    rw [Int.mul_comm (a2.den : Int) (b2.den : Int),
        int_mul4 b1.num (a1.den : Int) (b2.den : Int) (a2.den : Int), hb,
        Int.mul_comm (a1.den : Int) (a2.den : Int),
        ← int_mul4 b2.num (a2.den : Int) (b1.den : Int) (a1.den : Int),
        Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [h1, h2]

theorem csRatNegCongr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem csRatSubCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2) :
    RatQ.eqv (RatQ.sub a1 b1) (RatQ.sub a2 b2) :=
  csRatAddCongr ha (csRatNegCongr hb)

theorem csRatMulCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2) :
    RatQ.eqv (RatQ.mul a1 b1) (RatQ.mul a2 b2) := by
  show (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
       (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul,
      int_mul4 a1.num b1.num (a2.den : Int) (b2.den : Int), ha, hb,
      ← int_mul4 a2.num b2.num (a1.den : Int) (b1.den : Int)]

theorem csRatSqCongr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.sq a) (RatQ.sq b) :=
  csRatMulCongr h h

theorem csRatAddZero (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem csRatZeroAdd (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (csRatAddZero a)

theorem csRatNegZero : RatQ.eqv (RatQ.neg RatQ.zero) RatQ.zero := by
  show (-0 : Int) * ((1 : Nat) : Int) = 0 * ((1 : Nat) : Int)
  rw [Int.neg_zero]

theorem csRatNegNeg (a : RatQ) : RatQ.eqv (RatQ.neg (RatQ.neg a)) a := by
  show (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem csRatNegAdd (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem csRatSubZero (a : RatQ) : RatQ.eqv (RatQ.sub a RatQ.zero) a := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl a) csRatNegZero) (csRatAddZero a)

theorem csRatZeroSub (a : RatQ) : RatQ.eqv (RatQ.sub RatQ.zero a) (RatQ.neg a) := by
  unfold RatQ.sub
  exact csRatZeroAdd (RatQ.neg a)

theorem csRatMulOne (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem csRatOneMul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (csRatMulOne a)

theorem csRatMulZero (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem csRatZeroMul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (csRatMulZero a)

theorem csRatAddAssoc (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        ((a.den * b.den * c.den : Nat) : Int)
  have hden : a.den * (b.den * c.den) = a.den * b.den * c.den := (Nat.mul_assoc a.den b.den c.den).symm
  rw [hden]
  apply congrArg (fun x => x * ((a.den * b.den * c.den : Nat) : Int))
  rw [Int.add_mul, Int.add_mul, Int.natCast_mul, Int.natCast_mul,
      Int.mul_assoc a.num (b.den : Int) (c.den : Int),
      Int.mul_assoc b.num (a.den : Int) (c.den : Int),
      Int.mul_comm (a.den : Int) (c.den : Int),
      ← Int.mul_assoc b.num (c.den : Int) (a.den : Int),
      Int.mul_comm (a.den : Int) (b.den : Int),
      ← Int.mul_assoc c.num (b.den : Int) (a.den : Int),
      Int.add_assoc]

theorem csRatAddLeftComm (a b c : RatQ) :
    RatQ.eqv (RatQ.add a (RatQ.add b c)) (RatQ.add b (RatQ.add a c)) := by
  have h1 := RatQ.eqv_symm (csRatAddAssoc a b c)
  have h2 := csRatAddCongr (RatQ.add_comm_eqv a b) (RatQ.eqv_refl c)
  have h3 := csRatAddAssoc b a c
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csRatAddSwap (a b c d : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
             (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
  have h1 := csRatAddAssoc a b (RatQ.add c d)
  have h2 := csRatAddCongr (RatQ.eqv_refl a) (csRatAddLeftComm b c d)
  have h3 := RatQ.eqv_symm (csRatAddAssoc a c (RatQ.add b d))
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csRatMulAssoc (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * ((a.den * b.den * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem csRatMulLeftComm (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.mul b c)) (RatQ.mul b (RatQ.mul a c)) := by
  have h1 := RatQ.eqv_symm (csRatMulAssoc a b c)
  have h2 := csRatMulCongr (RatQ.mul_comm_eqv a b) (RatQ.eqv_refl c)
  have h3 := csRatMulAssoc b a c
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csRatMulAdd (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
         (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
        (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => a.num * b.num * x)
    calc (c.den : Int) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int)))
        = ((a.den : Int) * (c.den : Int)) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
          rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int)),
              Int.mul_left_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
      _ = ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          apply congrArg (fun x => ((a.den : Int) * (c.den : Int)) * x)
          rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)),
              Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have h2 : a.num * (c.num * (b.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun x => a.num * c.num * x)
    rw [Int.mul_left_comm (b.den : Int) ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun x => ((a.den : Int) * (b.den : Int)) * x)
    rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
  rw [h1, h2]

theorem csRatAddMul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) := by
  have h1 := RatQ.mul_comm_eqv (RatQ.add a b) c
  have h2 := csRatMulAdd c a b
  have h3 := csRatAddCongr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csRatMulNegRight (a b : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem csRatMulNegLeft (a b : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  have h1 := RatQ.mul_comm_eqv (RatQ.neg a) b
  have h2 := csRatMulNegRight b a
  have h3 := csRatNegCongr (RatQ.mul_comm_eqv b a)
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csRatMulSub (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (csRatMulAdd a b (RatQ.neg c))
    (csRatAddCongr (RatQ.eqv_refl _) (csRatMulNegRight a c))

theorem csRatSubMul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (csRatAddMul a (RatQ.neg b) c)
    (csRatAddCongr (RatQ.eqv_refl _) (csRatMulNegLeft b c))

theorem csRatSubSelf (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem csRatAddSubCancel (a b : RatQ) : RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  unfold RatQ.sub
  have h1 := csRatAddAssoc a (RatQ.neg b) b
  have h2 : RatQ.eqv (RatQ.add (RatQ.neg b) b) RatQ.zero :=
    RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (csRatSubSelf b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl a) h2) (csRatAddZero a))

theorem csRatSubAddCancel (a b : RatQ) : RatQ.eqv (RatQ.sub (RatQ.add a b) b) a := by
  unfold RatQ.sub
  have h1 := csRatAddAssoc a b (RatQ.neg b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl a) (csRatSubSelf b)) (csRatAddZero a))

theorem csRatSubSplit (a b c : RatQ) :
    RatQ.eqv (RatQ.sub a c) (RatQ.add (RatQ.sub a b) (RatQ.sub b c)) := by
  unfold RatQ.sub
  have h1 := RatQ.eqv_symm (csRatAddAssoc (RatQ.add a (RatQ.neg b)) b (RatQ.neg c))
  have h2 := csRatAddSubCancel a b
  exact RatQ.eqv_symm (RatQ.eqv_trans h1 (csRatAddCongr h2 (RatQ.eqv_refl (RatQ.neg c))))

theorem csRatSubSub (a b c : RatQ) :
    RatQ.eqv (RatQ.sub (RatQ.sub a b) c) (RatQ.sub a (RatQ.add b c)) := by
  unfold RatQ.sub
  have h1 := csRatAddAssoc a (RatQ.neg b) (RatQ.neg c)
  have h2 := csRatAddCongr (RatQ.eqv_refl a) (RatQ.eqv_symm (csRatNegAdd b c))
  exact RatQ.eqv_trans h1 h2

theorem csRatSubEqvZeroIff (a b : RatQ) :
    RatQ.eqv (RatQ.sub a b) RatQ.zero ↔ RatQ.eqv a b := by
  constructor
  · intro h
    have h' : (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((1 : Nat) : Int) =
              0 * ((a.den * b.den : Nat) : Int) := h
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, ← Int.sub_eq_add_neg] at h'
    exact Int.sub_eq_zero.mp h'
  · intro h
    show (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((1 : Nat) : Int) =
         0 * ((a.den * b.den : Nat) : Int)
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.neg_mul, h, Int.add_right_neg]

/-! ### `RatQ` Order & Positive Division Laws -/

theorem csRatLtIrrefl (a : RatQ) : ¬ RatQ.lt a a := Int.lt_irrefl _

theorem csRatLtAsymm {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.lt b a := Int.lt_asymm h

theorem csRatLeOfLt {a b : RatQ} (h : RatQ.lt a b) : RatQ.le a b := Int.le_of_lt h

theorem csRatNotLtOfLe {a b : RatQ} (h : RatQ.le a b) : ¬ RatQ.lt b a := Int.not_lt.mpr h

theorem csRatNeEqvOfLt {a b : RatQ} (h : RatQ.lt a b) : ¬ RatQ.eqv a b := by
  intro heq
  exact Int.ne_of_lt h heq

theorem csRatLeCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2)
    (h : RatQ.le a1 b1) : RatQ.le a2 b2 :=
  RatQ.le_trans (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.le_trans h (RatQ.le_of_eqv hb))

theorem csRatLtCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2)
    (h : RatQ.lt a1 b1) : RatQ.lt a2 b2 :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm ha)) (RatQ.lt_of_lt_of_le h (RatQ.le_of_eqv hb))

theorem csRatAddLtAddLeft {a b c : RatQ} (h : RatQ.lt a b) :
    RatQ.lt (RatQ.add c a) (RatQ.add c b) := by
  show (c.num * (a.den : Int) + a.num * (c.den : Int)) * ((c.den * b.den : Nat) : Int) <
       (c.num * (b.den : Int) + b.num * (c.den : Int)) * ((c.den * a.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    rw [int_mul4 c.num (a.den : Int) (c.den : Int) (b.den : Int),
        Int.mul_comm (a.den : Int) (b.den : Int),
        ← int_mul4 c.num (b.den : Int) (c.den : Int) (a.den : Int)]
  rw [h1]
  apply Int.add_lt_add_left
  have hc2 : (0 : Int) < (c.den : Int) * (c.den : Int) :=
    int_mul_pos (den_int_pos c) (den_int_pos c)
  have hm := Int.mul_lt_mul_of_pos_right h hc2
  have hl : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    rw [Int.mul_comm (c.den : Int) (b.den : Int),
        int_mul4 a.num (c.den : Int) (b.den : Int) (c.den : Int)]
  have hr : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
    rw [Int.mul_comm (c.den : Int) (a.den : Int),
        int_mul4 b.num (c.den : Int) (a.den : Int) (c.den : Int)]
  rw [hl, hr]
  exact hm

theorem csRatAddLtAddLe {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.lt c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) := by
  have h1 : RatQ.lt (RatQ.add a c) (RatQ.add a d) := csRatAddLtAddLeft hcd
  have h2 : RatQ.le (RatQ.add a d) (RatQ.add b d) := RatQ.add_le_add hab (RatQ.le_refl d)
  exact RatQ.lt_of_lt_of_le h1 h2

theorem csRatMulPos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact int_mul_pos (pos_num_of_zero_lt ha) (pos_num_of_zero_lt hb)

theorem csRatMulEqvZeroCancelLeft {a b : RatQ} (ha : RatQ.lt RatQ.zero a)
    (h : RatQ.eqv (RatQ.mul a b) RatQ.zero) : RatQ.eqv b RatQ.zero := by
  have han : (0 : Int) < a.num := pos_num_of_zero_lt ha
  have h' : (a.num * b.num) * ((1 : Nat) : Int) = 0 * ((a.den * b.den : Nat) : Int) := h
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h'
  have hb0 : b.num = 0 := by
    cases Int.mul_eq_zero.mp h' with
    | inl ha0 => exact False.elim ((Int.ne_of_gt han) ha0)
    | inr hb0 => exact hb0
  show b.num * ((1 : Nat) : Int) = 0 * (b.den : Int)
  rw [hb0, Int.zero_mul, Int.zero_mul]

theorem csRatSqPosOfNeZero {a : RatQ} (ha : ¬ RatQ.eqv a RatQ.zero) :
    RatQ.lt RatQ.zero (RatQ.sq a) := by
  have hne : a.num ≠ 0 := by
    intro h0
    apply ha
    show a.num * ((1 : Nat) : Int) = 0 * (a.den : Int)
    rw [h0, Int.zero_mul, Int.zero_mul]
  show (0 : Int) * ((a.den * a.den : Nat) : Int) < (a.num * a.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  cases Int.lt_trichotomy a.num 0 with
  | inl hlt =>
    have hpos : (0 : Int) < -a.num := Int.neg_pos_of_neg hlt
    have hmul : (0 : Int) < (-a.num) * (-a.num) := int_mul_pos hpos hpos
    rw [Int.neg_mul_neg] at hmul
    exact hmul
  | inr hge =>
    cases hge with
    | inl heq => exact False.elim (hne heq)
    | inr hgt => exact int_mul_pos hgt hgt

theorem csRatDivPosMulEqv (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hbnum : (0 : Int) < b.num := pos_num_of_zero_lt hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * (b.den : Int) * b.num) * (a.den : Int) =
       a.num * (((a.den * b.num.toNat) * b.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, htoNat]
  rw [Int.mul_assoc a.num (b.den : Int) b.num,
      Int.mul_assoc a.num ((b.den : Int) * b.num) (a.den : Int)]
  apply congrArg (fun x => a.num * x)
  rw [Int.mul_comm ((b.den : Int) * b.num) (a.den : Int),
      Int.mul_comm (b.den : Int) b.num,
      ← Int.mul_assoc (a.den : Int) b.num (b.den : Int)]

theorem csRatMulDivPosCancel (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos (RatQ.mul a b) b hb) a := by
  have hbnum : (0 : Int) < b.num := pos_num_of_zero_lt hb
  have htoNat : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  show (a.num * b.num * (b.den : Int)) * (a.den : Int) =
       a.num * (((a.den * b.den) * b.num.toNat : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, htoNat]
  rw [Int.mul_assoc a.num b.num (b.den : Int),
      Int.mul_assoc a.num (b.num * (b.den : Int)) (a.den : Int)]
  apply congrArg (fun x => a.num * x)
  rw [Int.mul_comm (b.num * (b.den : Int)) (a.den : Int),
      ← Int.mul_assoc (a.den : Int) b.num (b.den : Int),
      Int.mul_comm (a.den : Int) b.num,
      Int.mul_assoc b.num (a.den : Int) (b.den : Int),
      Int.mul_comm b.num ((a.den : Int) * (b.den : Int))]

theorem csRatDivPosCongr {a1 a2 b1 b2 : RatQ} (ha : RatQ.eqv a1 a2) (hb : RatQ.eqv b1 b2)
    (hb1 : RatQ.lt RatQ.zero b1) (hb2 : RatQ.lt RatQ.zero b2) :
    RatQ.eqv (RatQ.divPos a1 b1 hb1) (RatQ.divPos a2 b2 hb2) := by
  have h1 : (0 : Int) < b1.num := pos_num_of_zero_lt hb1
  have h2 : (0 : Int) < b2.num := pos_num_of_zero_lt hb2
  have hn1 : (b1.num.toNat : Int) = b1.num := Int.toNat_of_nonneg (Int.le_of_lt h1)
  have hn2 : (b2.num.toNat : Int) = b2.num := Int.toNat_of_nonneg (Int.le_of_lt h2)
  show (a1.num * (b1.den : Int)) * ((a2.den * b2.num.toNat : Nat) : Int) =
       (a2.num * (b2.den : Int)) * ((a1.den * b1.num.toNat : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, hn1, hn2]
  rw [int_mul4 a1.num (b1.den : Int) (a2.den : Int) b2.num, ha,
      Int.mul_comm (b1.den : Int) b2.num, ← hb,
      Int.mul_comm b1.num (b2.den : Int),
      ← int_mul4 a2.num (b2.den : Int) (a1.den : Int) b1.num]

theorem csRatDivPosSelf (b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.divPos b b hb) RatQ.one := by
  have h1 := csRatMulDivPosCancel RatQ.one b hb
  have h2 := csRatDivPosCongr (csRatOneMul b) (RatQ.eqv_refl b) hb hb
  exact RatQ.eqv_trans (RatQ.eqv_symm h2) h1

theorem csRatMulCancelRightPos {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.eqv (RatQ.mul a c) (RatQ.mul b c)) : RatQ.eqv a b := by
  have h1 := csRatDivPosCongr h (RatQ.eqv_refl c) hc hc
  exact RatQ.eqv_trans (RatQ.eqv_symm (csRatMulDivPosCancel a c hc))
    (RatQ.eqv_trans h1 (csRatMulDivPosCancel b c hc))

/-! ### `sumFinRatQ` Linearity & Factoring Laws -/

theorem csSumFinRatQ_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    exact csRatAddCongr
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem csSumFinRatQ_zero {n : Nat} :
    RatQ.eqv (sumFinRatQ (fun _ : Fin n => RatQ.zero)) RatQ.zero := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    exact RatQ.eqv_trans (csRatAddCongr ih (RatQ.eqv_refl RatQ.zero)) (csRatAddZero RatQ.zero)

theorem csSumFinRatQ_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (csRatAddZero RatQ.zero)
  | succ n ih =>
    have hstep := csRatAddCongr
      (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.add (f ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans hstep (csRatAddSwap _ _ _ _)

theorem csSumFinRatQ_neg {n : Nat} (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.neg (f i))) (RatQ.neg (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm csRatNegZero
  | succ n ih =>
    have h1 := csRatAddCongr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.neg (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (csRatNegAdd _ _))

theorem csSumFinRatQ_sub {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.sub (f i) (g i)))
             (RatQ.sub (sumFinRatQ f) (sumFinRatQ g)) := by
  unfold RatQ.sub
  exact RatQ.eqv_trans (csSumFinRatQ_add f (fun i => RatQ.neg (g i)))
    (csRatAddCongr (RatQ.eqv_refl _) (csSumFinRatQ_neg g))

theorem csSumFinRatQ_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinRatQ f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (csRatMulZero c)
  | succ n ih =>
    have h1 := csRatAddCongr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.mul c (f ⟨n, Nat.lt_succ_self n⟩)))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (csRatMulAdd c _ _))

theorem csSumFinRatQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (f i) c)) (RatQ.mul (sumFinRatQ f) c) := by
  have h1 := csSumFinRatQ_congr (fun i => RatQ.mul_comm_eqv (f i) c)
  have h2 := csSumFinRatQ_mul_left c f
  have h3 := RatQ.mul_comm_eqv c (sumFinRatQ f)
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3

theorem csSumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    exact RatQ.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

end CausalSynthCert.RatQBridge
