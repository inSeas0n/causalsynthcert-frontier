/-
  CausalSynthCert.GramAndSDiD — Pillar 3: Gram Normal-Equation Recovery & SDiD/ASC Reduction
  Covers Laws CS-7 and CS-8 (Sun, Xie & Zhang, arXiv:2503.11375, Sec. 2.4 Eqs. 4-5, Eqs. 10-11, Thm. 3(iii)).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.RatQBridge
import CausalSynthCert.Spec.CoreSpec
import CausalSynthCert.Spec.VectorSchema

namespace CausalSynthCert.GramAndSDiD

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CausalSynthCert
open CausalSynthCert.RatQBridge
open CausalSynthCert.Spec

/-! ### CS-7 (Eqs. 10-11, Thm. 3(iii)): Exact 1D & 2x2 Gram Weight Recovery & Uniqueness -/

/-- CS-7 (1D, arbitrary `Tpre` pre-periods, `N_G = 2` donors):
    When `M^T M = sum_t d_t^2 > 0` and SC holds `m1_t = w2 * d_t`,
    `(M^T M)^{-1} (M^T m1)` recovers `w2` exactly. -/
theorem cs7_gram_1d_exact_recovery {Tpre : Nat} (colD m1 : Fin Tpre → RatQ) (w2 : RatQ)
    (hsc : ∀ t : Fin Tpre, RatQ.eqv (m1 t) (RatQ.mul w2 (colD t)))
    (hGramPos : RatQ.lt RatQ.zero (sumFinRatQ (fun t => RatQ.sq (colD t)))) :
    let gram := sumFinRatQ (fun t => RatQ.sq (colD t))
    let rhs := sumFinRatQ (fun t => RatQ.mul (colD t) (m1 t))
    RatQ.eqv (RatQ.divPos rhs gram hGramPos) w2 := by
  intro gram rhs
  have hrhs : RatQ.eqv rhs (RatQ.mul w2 gram) := by
    have hterm : ∀ t : Fin Tpre,
        RatQ.eqv (RatQ.mul (colD t) (m1 t)) (RatQ.mul w2 (RatQ.sq (colD t))) := by
      intro t
      have h1 := csRatMulCongr (RatQ.eqv_refl (colD t)) (hsc t)
      exact RatQ.eqv_trans h1 (csRatMulLeftComm (colD t) w2 (colD t))
    exact RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_mul_left w2 _)
  exact RatQ.eqv_trans (csRatDivPosCongr hrhs (RatQ.eqv_refl gram) hGramPos hGramPos)
    (csRatMulDivPosCancel w2 gram hGramPos)

/-- CS-7 (1D uniqueness): If `M^T M > 0` and `w2, w2'` both satisfy `M w = m1`, then `w2 = w2'`. -/
theorem cs7_gram_1d_uniqueness {Tpre : Nat} (colD m1 : Fin Tpre → RatQ) (w2 w2Alt : RatQ)
    (h1 : ∀ t : Fin Tpre, RatQ.eqv (m1 t) (RatQ.mul w2 (colD t)))
    (h2 : ∀ t : Fin Tpre, RatQ.eqv (m1 t) (RatQ.mul w2Alt (colD t)))
    (hGramPos : RatQ.lt RatQ.zero (sumFinRatQ (fun t => RatQ.sq (colD t)))) :
    RatQ.eqv w2 w2Alt := by
  have r1 := cs7_gram_1d_exact_recovery colD m1 w2 h1 hGramPos
  have r2 := cs7_gram_1d_exact_recovery colD m1 w2Alt h2 hGramPos
  exact RatQ.eqv_trans (RatQ.eqv_symm r1) r2

/-- CS-7 (`2 x 2` Gram normal equations, arbitrary `Tpre` pre-periods, `N_G = 3` donors):
    Given donor-difference columns `c1, c2 : Fin Tpre → RatQ` with positive Gram determinant
    `det(M^T M) = g11*g22 - g12^2 > 0` and SC equation `m1_t = w2 * c1_t + w3 * c2_t`,
    the exact rational inverse `(M^T M)^{-1} M^T m1` uniquely recovers `(w2, w3)` and `w4 = 1 - w2 - w3`. -/
theorem cs7_gram_2x2_exact_recovery {Tpre : Nat} (c1 c2 m1 : Fin Tpre → RatQ) (w2 w3 : RatQ)
    (hsc : ∀ t : Fin Tpre, RatQ.eqv (m1 t) (RatQ.add (RatQ.mul w2 (c1 t)) (RatQ.mul w3 (c2 t))))
    (hDetPos : RatQ.lt RatQ.zero
      (RatQ.sub
        (RatQ.mul (sumFinRatQ (fun t => RatQ.sq (c1 t))) (sumFinRatQ (fun t => RatQ.sq (c2 t))))
        (RatQ.sq (sumFinRatQ (fun t => RatQ.mul (c1 t) (c2 t)))))) :
    let g11 := sumFinRatQ (fun t => RatQ.sq (c1 t))
    let g12 := sumFinRatQ (fun t => RatQ.mul (c1 t) (c2 t))
    let g22 := sumFinRatQ (fun t => RatQ.sq (c2 t))
    let r1 := sumFinRatQ (fun t => RatQ.mul (c1 t) (m1 t))
    let r2 := sumFinRatQ (fun t => RatQ.mul (c2 t) (m1 t))
    let detG := RatQ.sub (RatQ.mul g11 g22) (RatQ.sq g12)
    let w2Hat := RatQ.divPos (RatQ.sub (RatQ.mul g22 r1) (RatQ.mul g12 r2)) detG hDetPos
    let w3Hat := RatQ.divPos (RatQ.sub (RatQ.mul g11 r2) (RatQ.mul g12 r1)) detG hDetPos
    GramNormalEq2x2 g11 g12 g22 r1 r2 w2 w3 ∧
    RatQ.eqv w2Hat w2 ∧
    RatQ.eqv w3Hat w3 ∧
    RatQ.eqv (RatQ.add w2Hat (RatQ.add w3Hat (RatQ.sub RatQ.one (RatQ.add w2Hat w3Hat)))) RatQ.one := by
  intro g11 g12 g22 r1 r2 detG w2Hat w3Hat
  have hNormal1 : RatQ.eqv (RatQ.add (RatQ.mul g11 w2) (RatQ.mul g12 w3)) r1 := by
    have hterm : ∀ t : Fin Tpre,
        RatQ.eqv (RatQ.mul (c1 t) (m1 t))
                 (RatQ.add (RatQ.mul (RatQ.sq (c1 t)) w2) (RatQ.mul (RatQ.mul (c1 t) (c2 t)) w3)) := by
      intro t
      have s1 := csRatMulCongr (RatQ.eqv_refl (c1 t)) (hsc t)
      have s2 := csRatMulAdd (c1 t) (RatQ.mul w2 (c1 t)) (RatQ.mul w3 (c2 t))
      have s3 := csRatAddCongr
        (RatQ.eqv_trans (csRatMulLeftComm (c1 t) w2 (c1 t)) (RatQ.mul_comm_eqv w2 (RatQ.sq (c1 t))))
        (RatQ.eqv_trans (csRatMulLeftComm (c1 t) w3 (c2 t)) (RatQ.mul_comm_eqv w3 (RatQ.mul (c1 t) (c2 t))))
      exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) s3
    have hsum := RatQ.eqv_trans (csSumFinRatQ_congr hterm)
      (RatQ.eqv_trans (csSumFinRatQ_add _ _)
        (csRatAddCongr (csSumFinRatQ_mul_right _ w2) (csSumFinRatQ_mul_right _ w3)))
    exact RatQ.eqv_symm hsum
  have hNormal2 : RatQ.eqv (RatQ.add (RatQ.mul g12 w2) (RatQ.mul g22 w3)) r2 := by
    have hterm : ∀ t : Fin Tpre,
        RatQ.eqv (RatQ.mul (c2 t) (m1 t))
                 (RatQ.add (RatQ.mul (RatQ.mul (c1 t) (c2 t)) w2) (RatQ.mul (RatQ.sq (c2 t)) w3)) := by
      intro t
      have s1 := csRatMulCongr (RatQ.eqv_refl (c2 t)) (hsc t)
      have s2 := csRatMulAdd (c2 t) (RatQ.mul w2 (c1 t)) (RatQ.mul w3 (c2 t))
      have s3 := csRatAddCongr
        (RatQ.eqv_trans (csRatMulLeftComm (c2 t) w2 (c1 t))
          (RatQ.eqv_trans (RatQ.mul_comm_eqv w2 (RatQ.mul (c2 t) (c1 t)))
            (csRatMulCongr (RatQ.mul_comm_eqv (c2 t) (c1 t)) (RatQ.eqv_refl w2))))
        (RatQ.eqv_trans (csRatMulLeftComm (c2 t) w3 (c2 t)) (RatQ.mul_comm_eqv w3 (RatQ.sq (c2 t))))
      exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) s3
    have hsum := RatQ.eqv_trans (csSumFinRatQ_congr hterm)
      (RatQ.eqv_trans (csSumFinRatQ_add _ _)
        (csRatAddCongr (csSumFinRatQ_mul_right _ w2) (csSumFinRatQ_mul_right _ w3)))
    exact RatQ.eqv_symm hsum
  -- Cramer numerator 1: g22*r1 - g12*r2 = w2 * detG
  have hNum1 : RatQ.eqv (RatQ.sub (RatQ.mul g22 r1) (RatQ.mul g12 r2)) (RatQ.mul w2 detG) := by
    have e1 := csRatSubCongr
      (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl g22) (RatQ.eqv_symm hNormal1))
        (csRatMulAdd g22 (RatQ.mul g11 w2) (RatQ.mul g12 w3)))
      (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl g12) (RatQ.eqv_symm hNormal2))
        (csRatMulAdd g12 (RatQ.mul g12 w2) (RatQ.mul g22 w3)))
    have hcross : RatQ.eqv (RatQ.mul g22 (RatQ.mul g12 w3)) (RatQ.mul g12 (RatQ.mul g22 w3)) :=
      csRatMulLeftComm g22 g12 w3
    have hsubCancel : ∀ a b c : RatQ,
        RatQ.eqv (RatQ.sub (RatQ.add a c) (RatQ.add b c)) (RatQ.sub a b) := by
      intro a b c
      unfold RatQ.sub
      have s1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add a c)) (csRatNegAdd b c)
      have s2 := csRatAddSwap a c (RatQ.neg b) (RatQ.neg c)
      have s3 := csRatAddCongr (RatQ.eqv_refl (RatQ.add a (RatQ.neg b))) (csRatSubSelf c)
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (csRatAddZero _)))
    have e2 := RatQ.eqv_trans e1
      (RatQ.eqv_trans (csRatSubCongr (csRatAddCongr (RatQ.eqv_refl _) hcross) (RatQ.eqv_refl _))
        (hsubCancel _ _ _))
    have hA : RatQ.eqv (RatQ.mul g22 (RatQ.mul g11 w2)) (RatQ.mul w2 (RatQ.mul g11 g22)) := by
      have p1 := RatQ.eqv_symm (csRatMulAssoc g22 g11 w2)
      have p2 := csRatMulCongr (RatQ.mul_comm_eqv g22 g11) (RatQ.eqv_refl w2)
      exact RatQ.eqv_trans (RatQ.eqv_trans p1 p2) (RatQ.mul_comm_eqv (RatQ.mul g11 g22) w2)
    have hB : RatQ.eqv (RatQ.mul g12 (RatQ.mul g12 w2)) (RatQ.mul w2 (RatQ.sq g12)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (csRatMulAssoc g12 g12 w2)) (RatQ.mul_comm_eqv (RatQ.sq g12) w2)
    exact RatQ.eqv_trans e2
      (RatQ.eqv_trans (csRatSubCongr hA hB) (RatQ.eqv_symm (csRatMulSub w2 (RatQ.mul g11 g22) (RatQ.sq g12))))
  -- Cramer numerator 2: g11*r2 - g12*r1 = w3 * detG
  have hNum2 : RatQ.eqv (RatQ.sub (RatQ.mul g11 r2) (RatQ.mul g12 r1)) (RatQ.mul w3 detG) := by
    have e1 := csRatSubCongr
      (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl g11) (RatQ.eqv_symm hNormal2))
        (csRatMulAdd g11 (RatQ.mul g12 w2) (RatQ.mul g22 w3)))
      (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl g12) (RatQ.eqv_symm hNormal1))
        (csRatMulAdd g12 (RatQ.mul g11 w2) (RatQ.mul g12 w3)))
    have hcross : RatQ.eqv (RatQ.mul g11 (RatQ.mul g12 w2)) (RatQ.mul g12 (RatQ.mul g11 w2)) :=
      csRatMulLeftComm g11 g12 w2
    have hsubCancelL : ∀ a b c : RatQ,
        RatQ.eqv (RatQ.sub (RatQ.add c a) (RatQ.add c b)) (RatQ.sub a b) := by
      intro a b c
      unfold RatQ.sub
      have s1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add c a)) (csRatNegAdd c b)
      have s2 := csRatAddSwap c a (RatQ.neg c) (RatQ.neg b)
      have s3 := csRatAddCongr (csRatSubSelf c) (RatQ.eqv_refl (RatQ.add a (RatQ.neg b)))
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (csRatZeroAdd _)))
    have e2 := RatQ.eqv_trans e1
      (RatQ.eqv_trans (csRatSubCongr (csRatAddCongr hcross (RatQ.eqv_refl _)) (RatQ.eqv_refl _))
        (hsubCancelL _ _ _))
    have hA : RatQ.eqv (RatQ.mul g11 (RatQ.mul g22 w3)) (RatQ.mul w3 (RatQ.mul g11 g22)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (csRatMulAssoc g11 g22 w3)) (RatQ.mul_comm_eqv (RatQ.mul g11 g22) w3)
    have hB : RatQ.eqv (RatQ.mul g12 (RatQ.mul g12 w3)) (RatQ.mul w3 (RatQ.sq g12)) :=
      RatQ.eqv_trans (RatQ.eqv_symm (csRatMulAssoc g12 g12 w3)) (RatQ.mul_comm_eqv (RatQ.sq g12) w3)
    exact RatQ.eqv_trans e2
      (RatQ.eqv_trans (csRatSubCongr hA hB) (RatQ.eqv_symm (csRatMulSub w3 (RatQ.mul g11 g22) (RatQ.sq g12))))
  have hw2 : RatQ.eqv w2Hat w2 :=
    RatQ.eqv_trans (csRatDivPosCongr hNum1 (RatQ.eqv_refl detG) hDetPos hDetPos)
      (csRatMulDivPosCancel w2 detG hDetPos)
  have hw3 : RatQ.eqv w3Hat w3 :=
    RatQ.eqv_trans (csRatDivPosCongr hNum2 (RatQ.eqv_refl detG) hDetPos hDetPos)
      (csRatMulDivPosCancel w3 detG hDetPos)
  have hAff : RatQ.eqv (RatQ.add w2Hat (RatQ.add w3Hat (RatQ.sub RatQ.one (RatQ.add w2Hat w3Hat)))) RatQ.one :=
    RatQ.eqv_trans (RatQ.eqv_symm (csRatAddAssoc w2Hat w3Hat (RatQ.sub RatQ.one (RatQ.add w2Hat w3Hat))))
      (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.add w2Hat w3Hat) (RatQ.sub RatQ.one (RatQ.add w2Hat w3Hat)))
        (csRatAddSubCancel RatQ.one (RatQ.add w2Hat w3Hat)))
  exact ⟨⟨hNormal1, hNormal2⟩, hw2, hw3, hAff⟩

/-- Direct bridge to `ConstellationCore.LinAlg.cauchy_schwarz_int`:
    the `2 x 2` integer Gram determinant `||c1||^2 * ||c2||^2 - <c1, c2>^2` is always `>= 0`. -/
theorem cs7_gram_det_nonneg_int {Tpre : Nat} (c1 c2 : Fin Tpre → Int) :
    0 ≤ normSqInt c1 * normSqInt c2 - dotInt c1 c2 * dotInt c1 c2 :=
  Int.sub_nonneg.mpr (cauchy_schwarz_int c1 c2)

/-- CS-7 sharpness witness: rank-deficient donor matrix (`colD = [0, 0]`) admits distinct weights
    `w2 = 1/4` and `w2' = 3/4` that both satisfy `M w = m1`. -/
theorem cs7_rank_deficient_non_uniqueness_witness :
    let colD : List RatQ := [RatQ.zero, RatQ.zero]
    let w2A := mkRatQ 1 4
    let w2B := mkRatQ 3 4
    RatQ.eqv (dotListRatQ colD colD) RatQ.zero ∧
    ¬ RatQ.eqv w2A w2B ∧
    RatQ.eqv (RatQ.mul w2A RatQ.zero) (RatQ.mul w2B RatQ.zero) := by
  decide

/-! ### CS-8 (Sec. 2.4 Eqs. 4-5): Exact SDiD / ASC Temporal-Weight Reduction to DiD-SC -/

/-- General SDiD Eq. (5) for `nG` donors and `Tpre + 1` pre-periods (`t = 0..Tpre`, last pre is `Tpre`). -/
def sdidGeneral {nG Tpre : Nat}
    (y1Post : RatQ) (y1Pre : Fin (Tpre + 1) → RatQ)
    (yDPost : Fin nG → RatQ) (yDPre : Fin nG → Fin (Tpre + 1) → RatQ)
    (w : Fin nG → RatQ) (alpha : Fin (Tpre + 1) → RatQ) : RatQ :=
  RatQ.add
    (RatQ.sub
      (RatQ.sub y1Post (sumFinRatQ (fun g => RatQ.mul (w g) (yDPost g))))
      (sumFinRatQ (fun t => RatQ.mul (alpha t) (y1Pre t))))
    (sumFinRatQ (fun g => RatQ.mul (w g) (sumFinRatQ (fun t => RatQ.mul (alpha t) (yDPre g t)))))

/-- General no-covariate DiD-SC Eq. (4) for `nG` donors and last pre-period `Tpre`. -/
def didSCGeneral {nG : Nat}
    (y1Post y1LastPre mDelta : RatQ)
    (yDPost yDLastPre w : Fin nG → RatQ) : RatQ :=
  RatQ.sub
    (RatQ.sub (RatQ.sub y1Post y1LastPre) mDelta)
    (sumFinRatQ (fun g => RatQ.mul (w g) (RatQ.sub (RatQ.sub (yDPost g) (yDLastPre g)) mDelta)))

/-- Helper: if `alpha` puts weight `1` on the last pre-period `Tpre` and `0` on all earlier periods,
    then `sum_{t=0}^{Tpre} alpha_t * f(t) = f(Tpre)`. -/
theorem sumFinRatQ_last_indicator {Tpre : Nat} (alpha f : Fin (Tpre + 1) → RatQ)
    (hZero : ∀ t : Fin Tpre, RatQ.eqv (alpha ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) RatQ.zero)
    (hLast : RatQ.eqv (alpha ⟨Tpre, Nat.lt_succ_self Tpre⟩) RatQ.one) :
    RatQ.eqv (sumFinRatQ (fun t => RatQ.mul (alpha t) (f t))) (f ⟨Tpre, Nat.lt_succ_self Tpre⟩) := by
  have hInitZero : RatQ.eqv
      (sumFinRatQ (fun t : Fin Tpre =>
        RatQ.mul (alpha ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)))
      RatQ.zero := by
    have h1 := csSumFinRatQ_congr (fun t : Fin Tpre =>
      RatQ.eqv_trans
        (csRatMulCongr (hZero t) (RatQ.eqv_refl (f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)))
        (csRatZeroMul (f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)))
    exact RatQ.eqv_trans h1 csSumFinRatQ_zero
  have hLastVal : RatQ.eqv
      (RatQ.mul (alpha ⟨Tpre, Nat.lt_succ_self Tpre⟩) (f ⟨Tpre, Nat.lt_succ_self Tpre⟩))
      (f ⟨Tpre, Nat.lt_succ_self Tpre⟩) :=
    RatQ.eqv_trans (csRatMulCongr hLast (RatQ.eqv_refl _)) (csRatOneMul _)
  exact RatQ.eqv_trans (csRatAddCongr hInitZero hLastVal) (csRatZeroAdd _)

/-- CS-8 (Sec. 2.4 Eqs. 4-5, arbitrary `nG` donors & arbitrary `Tpre + 1` pre-periods):
    Setting `alpha_t = 1{t = T-1}` reduces Arkhangelsky et al.'s SDiD / ASC estimator Eq. (5)
    identically to DiD-SC Eq. (4) for ANY `m_Delta` whenever `sum_g w_g = 1`. -/
theorem cs8_sdid_reduces_to_did_sc {nG Tpre : Nat}
    (y1Post mDelta : RatQ) (y1Pre : Fin (Tpre + 1) → RatQ)
    (yDPost : Fin nG → RatQ) (yDPre : Fin nG → Fin (Tpre + 1) → RatQ)
    (w : Fin nG → RatQ) (alpha : Fin (Tpre + 1) → RatQ)
    (hw : AffineWeights w)
    (hZero : ∀ t : Fin Tpre, RatQ.eqv (alpha ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) RatQ.zero)
    (hLast : RatQ.eqv (alpha ⟨Tpre, Nat.lt_succ_self Tpre⟩) RatQ.one) :
    let lastIdx : Fin (Tpre + 1) := ⟨Tpre, Nat.lt_succ_self Tpre⟩
    RatQ.eqv
      (sdidGeneral y1Post y1Pre yDPost yDPre w alpha)
      (didSCGeneral y1Post (y1Pre lastIdx) mDelta yDPost (fun g => yDPre g lastIdx) w) := by
  intro lastIdx
  unfold sdidGeneral didSCGeneral
  -- Step 1: collapse temporal sums in SDiD to lastIdx
  have h1 := sumFinRatQ_last_indicator alpha y1Pre hZero hLast
  have h2 : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (w g) (sumFinRatQ (fun t => RatQ.mul (alpha t) (yDPre g t)))))
      (sumFinRatQ (fun g => RatQ.mul (w g) (yDPre g lastIdx))) :=
    csSumFinRatQ_congr (fun g =>
      csRatMulCongr (RatQ.eqv_refl (w g)) (sumFinRatQ_last_indicator alpha (yDPre g) hZero hLast))
  let Wpost := sumFinRatQ (fun g => RatQ.mul (w g) (yDPost g))
  let Wpre := sumFinRatQ (fun g => RatQ.mul (w g) (yDPre g lastIdx))
  have hSDiD : RatQ.eqv
      (RatQ.add (RatQ.sub (RatQ.sub y1Post Wpost) (sumFinRatQ (fun t => RatQ.mul (alpha t) (y1Pre t))))
                (sumFinRatQ (fun g => RatQ.mul (w g) (sumFinRatQ (fun t => RatQ.mul (alpha t) (yDPre g t))))))
      (RatQ.sub (RatQ.sub y1Post (y1Pre lastIdx)) (RatQ.sub Wpost Wpre)) := by
    have s1 := csRatAddCongr (csRatSubCongr (RatQ.eqv_refl (RatQ.sub y1Post Wpost)) h1) h2
    have s2 : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.sub (RatQ.sub a b) c) d)
                 (RatQ.sub (RatQ.sub a c) (RatQ.sub b d)) := by
      intro a b c d
      unfold RatQ.sub
      have r1 := csRatAddAssoc a (RatQ.neg b) (RatQ.neg c)
      have r2 := csRatAddCongr (RatQ.eqv_refl a) (RatQ.add_comm_eqv (RatQ.neg b) (RatQ.neg c))
      have r3 := RatQ.eqv_symm (csRatAddAssoc a (RatQ.neg c) (RatQ.neg b))
      have r4 := csRatAddAssoc (RatQ.add a (RatQ.neg c)) (RatQ.neg b) d
      have r5 : RatQ.eqv (RatQ.add (RatQ.neg b) d) (RatQ.neg (RatQ.add b (RatQ.neg d))) :=
        RatQ.eqv_symm (RatQ.eqv_trans (csRatNegAdd b (RatQ.neg d))
          (csRatAddCongr (RatQ.eqv_refl _) (csRatNegNeg d)))
      exact RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_trans r1 (RatQ.eqv_trans r2 r3)) (RatQ.eqv_refl d))
        (RatQ.eqv_trans r4 (csRatAddCongr (RatQ.eqv_refl _) r5))
    exact RatQ.eqv_trans s1 (s2 y1Post Wpost (y1Pre lastIdx) Wpre)
  -- Step 2: expand DiD-SC and cancel mDelta using sum_g w_g = 1
  have hDiDSC : RatQ.eqv
      (RatQ.sub (RatQ.sub (RatQ.sub y1Post (y1Pre lastIdx)) mDelta)
        (sumFinRatQ (fun g => RatQ.mul (w g) (RatQ.sub (RatQ.sub (yDPost g) (yDPre g lastIdx)) mDelta))))
      (RatQ.sub (RatQ.sub y1Post (y1Pre lastIdx)) (RatQ.sub Wpost Wpre)) := by
    have d1 : RatQ.eqv
        (sumFinRatQ (fun g => RatQ.mul (w g) (RatQ.sub (RatQ.sub (yDPost g) (yDPre g lastIdx)) mDelta)))
        (RatQ.sub (RatQ.sub Wpost Wpre) mDelta) := by
      have p1 := csSumFinRatQ_congr (fun g =>
        csRatMulSub (w g) (RatQ.sub (yDPost g) (yDPre g lastIdx)) mDelta)
      have p2 := csSumFinRatQ_sub
        (fun g => RatQ.mul (w g) (RatQ.sub (yDPost g) (yDPre g lastIdx)))
        (fun g => RatQ.mul (w g) mDelta)
      have p3 := RatQ.eqv_trans (csSumFinRatQ_congr (fun g => csRatMulSub (w g) (yDPost g) (yDPre g lastIdx)))
        (csSumFinRatQ_sub (fun g => RatQ.mul (w g) (yDPost g)) (fun g => RatQ.mul (w g) (yDPre g lastIdx)))
      have p4 := RatQ.eqv_trans (csSumFinRatQ_mul_right w mDelta)
        (RatQ.eqv_trans (csRatMulCongr hw (RatQ.eqv_refl mDelta)) (csRatOneMul mDelta))
      exact RatQ.eqv_trans (RatQ.eqv_trans p1 p2) (csRatSubCongr p3 p4)
    have hcancel : ∀ X Y m : RatQ, RatQ.eqv (RatQ.sub (RatQ.sub X m) (RatQ.sub Y m)) (RatQ.sub X Y) := by
      intro X Y m
      unfold RatQ.sub
      have q1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add X (RatQ.neg m)))
        (RatQ.eqv_trans (csRatNegAdd Y (RatQ.neg m))
          (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl (RatQ.neg Y)) (csRatNegNeg m))
            (RatQ.add_comm_eqv (RatQ.neg Y) m)))
      exact RatQ.eqv_trans q1 (RatQ.eqv_symm (csRatSubSplit X m Y))
    exact RatQ.eqv_trans (csRatSubCongr (RatQ.eqv_refl _) d1) (hcancel _ _ mDelta)
  exact RatQ.eqv_trans hSDiD (RatQ.eqv_symm hDiDSC)

/-- CS-8 sharpness witness: uniform temporal weights `alpha = (1/2, 1/2)` diverge strictly
    from DiD-SC on non-flat pre-trends. -/
theorem cs8_uniform_alpha_diverges_witness :
    let sdid := evalSDiDNoCovT3 (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6)
                  (mkRatQ 1 2) (mkRatQ 1 2) [mkRatQ 1 2, mkRatQ 1 2]
                  [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
    let didsc := evalDiDSCNoCov (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 7)
                  [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
    RatQ.eqv sdid (RatQ.ofInt 3) ∧ RatQ.eqv didsc RatQ.one ∧ ¬ RatQ.eqv sdid didsc := by
  decide

end CausalSynthCert.GramAndSDiD
