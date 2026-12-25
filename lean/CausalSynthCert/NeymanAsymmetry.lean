/-
  CausalSynthCert.NeymanAsymmetry — Pillar 2: PT 3-Way Gateaux Orthogonality vs. SC Asymmetry
  Covers Laws CS-5 and CS-6 (Sun, Xie & Zhang, arXiv:2503.11375, Sec. 3.1, Thms. 2 & 3, Eq. 7).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.RatQBridge
import CausalSynthCert.DoublyRobustID

namespace CausalSynthCert.NeymanAsymmetry

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CausalSynthCert
open CausalSynthCert.RatQBridge
open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID

/-! ### Universal `d/dm` Orthogonality Under True Propensity + Affine Weights -/

/-- Under true propensity ratios `r_g * p_g = p1` and affine weights `sum w_g = 1`,
    the Gateaux derivative with respect to `m_Delta` vanishes identically WITHOUT needing PT. -/
theorem cs6_gateaux_m_always_zero {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) (dm : RatQ) :
    RatQ.eqv (gateauxDerivM s nu dm) RatQ.zero := by
  unfold gateauxDerivM
  have hsum : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)))
      s.p1 := by
    have hterm : ∀ g : Fin nG,
        RatQ.eqv
          (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g))
          (RatQ.mul (nu.weights g) s.p1) := by
      intro g
      exact RatQ.eqv_trans (csRatMulAssoc (nu.weights g) (nu.rRatio g) (s.pDonor g))
        (csRatMulCongr (RatQ.eqv_refl (nu.weights g)) (hr g))
    exact RatQ.eqv_trans (csSumFinRatQ_congr hterm)
      (RatQ.eqv_trans (csSumFinRatQ_mul_right nu.weights s.p1)
        (RatQ.eqv_trans (csRatMulCongr hw (RatQ.eqv_refl s.p1)) (csRatOneMul s.p1)))
  have hdiff : RatQ.eqv
      (RatQ.sub s.p1 (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g))))
      RatQ.zero :=
    (csRatSubEqvZeroIff _ _).mpr (RatQ.eqv_symm hsum)
  have hmul := RatQ.eqv_trans (csRatMulCongr hdiff (RatQ.eqv_refl dm)) (csRatZeroMul dm)
  exact RatQ.eqv_trans (csRatNegCongr hmul) csRatNegZero

/-- Under true propensity ratios, `gateauxDerivW` simplifies to `- p1 * sum_g v_{Delta,g} * dw_g`,
    and under tangent perturbation `sum_g dw_g = 0` it equals `- p1 * sum_g deltaDonor_g * dw_g`. -/
theorem cs6_gateaux_w_linear_in_vdelta {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (dw : Fin nG → RatQ) :
    RatQ.eqv
      (gateauxDerivW s nu dw)
      (RatQ.neg (RatQ.mul s.p1
        (sumFinRatQ (fun g => RatQ.mul (dw g) (s.vDelta nu.mDelta g))))) := by
  unfold gateauxDerivW
  have hterm : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (dw g) (nu.rRatio g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
        (RatQ.mul s.p1 (RatQ.mul (dw g) (s.vDelta nu.mDelta g))) := by
    intro g
    have h1 := csRatMulAssoc (dw g) (nu.rRatio g) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))
    have h2 := csRatMulCongr (RatQ.eqv_refl (dw g))
      (RatQ.eqv_symm (csRatMulAssoc (nu.rRatio g) (s.pDonor g) (s.vDelta nu.mDelta g)))
    have h3 := csRatMulCongr (RatQ.eqv_refl (dw g))
      (csRatMulCongr (hr g) (RatQ.eqv_refl (s.vDelta nu.mDelta g)))
    have h4 := csRatMulLeftComm (dw g) s.p1 (s.vDelta nu.mDelta g)
    exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) (RatQ.eqv_trans h3 h4)
  exact csRatNegCongr (RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_mul_left s.p1 _))

/-- Tangent invariance of `gateauxDerivW`: when `sum dw_g = 0`, `m_Delta` drops out so
    `gateauxDerivW = -p1 * sum_g dw_g * deltaDonor_g`. -/
theorem cs6_gateaux_w_tangent_form {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (dw : Fin nG → RatQ)
    (hdw : RatQ.eqv (sumFinRatQ dw) RatQ.zero) :
    RatQ.eqv
      (gateauxDerivW s nu dw)
      (RatQ.neg (RatQ.mul s.p1 (sumFinRatQ (fun g => RatQ.mul (dw g) (s.deltaDonor g))))) := by
  have h1 := cs6_gateaux_w_linear_in_vdelta s nu hr dw
  have h2 : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (dw g) (s.vDelta nu.mDelta g)))
      (sumFinRatQ (fun g => RatQ.mul (dw g) (s.deltaDonor g))) := by
    have ha := csSumFinRatQ_congr (fun g => csRatMulSub (dw g) (s.deltaDonor g) nu.mDelta)
    have hb := csSumFinRatQ_sub (fun g => RatQ.mul (dw g) (s.deltaDonor g)) (fun g => RatQ.mul (dw g) nu.mDelta)
    have hc := RatQ.eqv_trans (csSumFinRatQ_mul_right dw nu.mDelta)
      (RatQ.eqv_trans (csRatMulCongr hdw (RatQ.eqv_refl nu.mDelta)) (csRatZeroMul nu.mDelta))
    exact RatQ.eqv_trans (RatQ.eqv_trans ha hb)
      (RatQ.eqv_trans (csRatSubCongr (RatQ.eqv_refl _) hc) (csRatSubZero _))
  exact RatQ.eqv_trans h1 (csRatNegCongr (csRatMulCongr (RatQ.eqv_refl s.p1) h2))

/-! ### CS-5 (Thm. 2): Complete 3-Way Gateaux Neyman Orthogonality Under PT -/

theorem cs5_pt_three_way_neyman_orthogonality {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hpt : ParallelTrendsHold s nu.mDelta)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    ThreeWayNeymanOrthogonal s nu := by
  have hvZero : ∀ g : Fin nG, RatQ.eqv (s.vDelta nu.mDelta g) RatQ.zero := fun g =>
    (csRatSubEqvZeroIff (s.deltaDonor g) nu.mDelta).mpr (hpt.2 g)
  refine ⟨?_, ?_, ?_⟩
  · intro dm
    exact cs6_gateaux_m_always_zero s nu hr hw dm
  · intro dr
    unfold gateauxDerivR
    have hterm : ∀ g : Fin nG,
        RatQ.eqv
          (RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
          RatQ.zero := by
      intro g
      have h1 := RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (s.pDonor g)) (hvZero g))
        (csRatMulZero (s.pDonor g))
      exact RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl _) h1) (csRatMulZero _)
    exact RatQ.eqv_trans (csRatNegCongr (RatQ.eqv_trans (csSumFinRatQ_congr hterm) csSumFinRatQ_zero))
      csRatNegZero
  · intro dw _
    have h1 := cs6_gateaux_w_linear_in_vdelta s nu hr dw
    have hsumZero : RatQ.eqv (sumFinRatQ (fun g => RatQ.mul (dw g) (s.vDelta nu.mDelta g))) RatQ.zero :=
      RatQ.eqv_trans (csSumFinRatQ_congr (fun g =>
        RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (dw g)) (hvZero g)) (csRatMulZero (dw g))))
        csSumFinRatQ_zero
    exact RatQ.eqv_trans h1
      (RatQ.eqv_trans (csRatNegCongr (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl s.p1) hsumZero)
        (csRatMulZero s.p1))) csRatNegZero)

/-- CS-5 exact simultaneous `(r, m_Delta)` second-order expansion:
    perturbing `m -> m + dm` and `r -> r + dr` at fixed `w` changes `E[pi_1 * phi | X]` by
    `gateauxM + gateauxR + (sum_g w_g * p_g * dr_g) * dm`. -/
theorem cs5_simultaneous_rm_exact_expansion {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (dm : RatQ) (dr : Fin nG → RatQ) :
    let nuPert : NuisanceSpec nG :=
      { mDelta := RatQ.add nu.mDelta dm
        rRatio := fun g => RatQ.add (nu.rRatio g) (dr g)
        weights := nu.weights }
    let secondOrder := RatQ.mul
      (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (s.pDonor g)) (dr g)))
      dm
    RatQ.eqv
      (RatQ.sub (expectedPi1Phi s nuPert) (expectedPi1Phi s nu))
      (RatQ.add (RatQ.add (gateauxDerivM s nu dm) (gateauxDerivR s nu dr)) secondOrder) := by
  intro nuPert secondOrder
  -- Expand term-by-term for treated part and donor sum
  have hTreated : RatQ.eqv
      (RatQ.sub (RatQ.mul s.p1 (RatQ.sub s.delta1Obs (RatQ.add nu.mDelta dm)))
                (RatQ.mul s.p1 (RatQ.sub s.delta1Obs nu.mDelta)))
      (RatQ.neg (RatQ.mul s.p1 dm)) := by
    have h1 := RatQ.eqv_symm (csRatMulSub s.p1 (RatQ.sub s.delta1Obs (RatQ.add nu.mDelta dm))
      (RatQ.sub s.delta1Obs nu.mDelta))
    have hsub : RatQ.eqv
        (RatQ.sub (RatQ.sub s.delta1Obs (RatQ.add nu.mDelta dm)) (RatQ.sub s.delta1Obs nu.mDelta))
        (RatQ.neg dm) := by
      have ha := RatQ.eqv_symm (csRatSubSub s.delta1Obs nu.mDelta dm)
      have hb := csRatSubCongr ha (RatQ.eqv_refl (RatQ.sub s.delta1Obs nu.mDelta))
      unfold RatQ.sub
      have hc := csRatAddAssoc (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta)) (RatQ.neg dm)
        (RatQ.neg (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta)))
      have hd := csRatAddCongr (RatQ.eqv_refl (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta)))
        (RatQ.add_comm_eqv (RatQ.neg dm) (RatQ.neg (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta))))
      have he := RatQ.eqv_symm (csRatAddAssoc (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta))
        (RatQ.neg (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta))) (RatQ.neg dm))
      have hf := csRatAddCongr (csRatSubSelf (RatQ.add s.delta1Obs (RatQ.neg nu.mDelta))) (RatQ.eqv_refl (RatQ.neg dm))
      exact RatQ.eqv_trans hb (RatQ.eqv_trans hc (RatQ.eqv_trans hd (RatQ.eqv_trans he
        (RatQ.eqv_trans hf (csRatZeroAdd (RatQ.neg dm))))))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl s.p1) hsub)
      (csRatMulNegRight s.p1 dm))
  -- For each donor g, expand w*(r+dr)*p*(v - dm) - w*r*p*v = w*dr*p*v - w*r*p*dm - w*dr*p*dm
  have hDonorTerm : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.sub
          (RatQ.mul (RatQ.mul (nu.weights g) (RatQ.add (nu.rRatio g) (dr g)))
                    (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) (RatQ.add nu.mDelta dm))))
          (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                    (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
        (RatQ.sub
          (RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
          (RatQ.add
            (RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)) dm)
            (RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (s.pDonor g)) (dr g)) dm))) := by
    intro g
    let wg := nu.weights g
    let rg := nu.rRatio g
    let drg := dr g
    let pg := s.pDonor g
    let vg := s.vDelta nu.mDelta g
    -- First rewrite (deltaDonor g - (mDelta + dm)) = vg - dm
    have hvd : RatQ.eqv (RatQ.sub (s.deltaDonor g) (RatQ.add nu.mDelta dm)) (RatQ.sub vg dm) :=
      RatQ.eqv_symm (csRatSubSub (s.deltaDonor g) nu.mDelta dm)
    -- Expand (wg * (rg + drg)) * (pg * (vg - dm))
    have e1 := csRatMulCongr (csRatMulAdd wg rg drg)
      (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl pg) hvd) (csRatMulSub pg vg dm))
    have e2 := csRatAddMul (RatQ.mul wg rg) (RatQ.mul wg drg) (RatQ.sub (RatQ.mul pg vg) (RatQ.mul pg dm))
    have e3 := csRatAddCongr
      (csRatMulSub (RatQ.mul wg rg) (RatQ.mul pg vg) (RatQ.mul pg dm))
      (csRatMulSub (RatQ.mul wg drg) (RatQ.mul pg vg) (RatQ.mul pg dm))
    have eAll := RatQ.eqv_trans e1 (RatQ.eqv_trans e2 e3)
    -- Subtract (wg*rg)*(pg*vg)
    have hsub1 := csRatSubCongr eAll (RatQ.eqv_refl (RatQ.mul (RatQ.mul wg rg) (RatQ.mul pg vg)))
    -- Simplify ((A - B) + (C - D)) - A = C - (B + D)
    have halg : ∀ A B C D : RatQ,
        RatQ.eqv (RatQ.sub (RatQ.add (RatQ.sub A B) (RatQ.sub C D)) A)
                 (RatQ.sub C (RatQ.add B D)) := by
      intro A B C D
      unfold RatQ.sub
      have s1 := csRatAddSwap A (RatQ.neg B) C (RatQ.neg D)
      have s2 := csRatAddCongr s1 (RatQ.eqv_refl (RatQ.neg A))
      have s3 := csRatAddAssoc (RatQ.add A C) (RatQ.add (RatQ.neg B) (RatQ.neg D)) (RatQ.neg A)
      have s4 := csRatAddCongr (RatQ.eqv_refl (RatQ.add A C))
        (RatQ.add_comm_eqv (RatQ.add (RatQ.neg B) (RatQ.neg D)) (RatQ.neg A))
      have s5 := RatQ.eqv_symm (csRatAddAssoc (RatQ.add A C) (RatQ.neg A) (RatQ.add (RatQ.neg B) (RatQ.neg D)))
      have s6 := csRatAddCongr (RatQ.eqv_trans (csRatAddCongr (RatQ.add_comm_eqv A C) (RatQ.eqv_refl (RatQ.neg A)))
        (csRatSubAddCancel C A)) (RatQ.eqv_symm (csRatNegAdd B D))
      exact RatQ.eqv_trans s2 (RatQ.eqv_trans s3 (RatQ.eqv_trans s4 (RatQ.eqv_trans s5 s6)))
    have hclean := RatQ.eqv_trans hsub1 (halg _ _ _ _)
    -- Reassociate B and D
    have hB : RatQ.eqv (RatQ.mul (RatQ.mul wg rg) (RatQ.mul pg dm))
                       (RatQ.mul (RatQ.mul (RatQ.mul wg rg) pg) dm) :=
      RatQ.eqv_symm (csRatMulAssoc (RatQ.mul wg rg) pg dm)
    have hD : RatQ.eqv (RatQ.mul (RatQ.mul wg drg) (RatQ.mul pg dm))
                       (RatQ.mul (RatQ.mul (RatQ.mul wg pg) drg) dm) := by
      have d1 := RatQ.eqv_symm (csRatMulAssoc (RatQ.mul wg drg) pg dm)
      have d2 := csRatMulCongr (csRatMulAssoc wg drg pg) (RatQ.eqv_refl dm)
      have d3 := csRatMulCongr (csRatMulCongr (RatQ.eqv_refl wg) (RatQ.mul_comm_eqv drg pg)) (RatQ.eqv_refl dm)
      have d4 := csRatMulCongr (RatQ.eqv_symm (csRatMulAssoc wg pg drg)) (RatQ.eqv_refl dm)
      exact RatQ.eqv_trans (RatQ.eqv_trans d1 d2) (RatQ.eqv_trans d3 d4)
    exact RatQ.eqv_trans hclean (csRatSubCongr (RatQ.eqv_refl _) (csRatAddCongr hB hD))
  -- Combine treated difference and donor-sum difference
  unfold expectedPi1Phi gateauxDerivM gateauxDerivR
  have hDiffRearr : ∀ a1 b1 a2 b2 : RatQ,
      RatQ.eqv (RatQ.sub (RatQ.sub a1 b1) (RatQ.sub a2 b2))
               (RatQ.sub (RatQ.sub a1 a2) (RatQ.sub b1 b2)) := by
    intro a1 b1 a2 b2
    unfold RatQ.sub
    have r1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add a1 (RatQ.neg b1))) (csRatNegAdd a2 (RatQ.neg b2))
    have r2 := csRatAddSwap a1 (RatQ.neg b1) (RatQ.neg a2) (RatQ.neg (RatQ.neg b2))
    have r3 := csRatAddCongr (RatQ.eqv_refl (RatQ.add a1 (RatQ.neg a2)))
      (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl (RatQ.neg b1)) (csRatNegNeg b2))
        (RatQ.eqv_symm (RatQ.eqv_trans (csRatNegAdd b1 (RatQ.neg b2))
          (csRatAddCongr (RatQ.eqv_refl (RatQ.neg b1)) (csRatNegNeg b2)))))
    exact RatQ.eqv_trans r1 (RatQ.eqv_trans r2 r3)
  have hLHS := hDiffRearr
    (RatQ.mul s.p1 (RatQ.sub s.delta1Obs nuPert.mDelta))
    (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nuPert.weights g) (nuPert.rRatio g))
      (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nuPert.mDelta))))
    (RatQ.mul s.p1 (RatQ.sub s.delta1Obs nu.mDelta))
    (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
      (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta))))
  have hDonorDiff : RatQ.eqv
      (RatQ.sub
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (RatQ.add (nu.rRatio g) (dr g)))
          (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) (RatQ.add nu.mDelta dm)))))
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
          (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))))
      (RatQ.sub
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
        (RatQ.add
          (RatQ.mul (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g))) dm)
          secondOrder)) := by
    have s1 := RatQ.eqv_symm (csSumFinRatQ_sub
      (fun g => RatQ.mul (RatQ.mul (nu.weights g) (RatQ.add (nu.rRatio g) (dr g)))
        (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) (RatQ.add nu.mDelta dm))))
      (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
        (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
    have s2 := csSumFinRatQ_congr hDonorTerm
    have s3 := csSumFinRatQ_sub
      (fun g => RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
      (fun g => RatQ.add
        (RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)) dm)
        (RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (s.pDonor g)) (dr g)) dm))
    have s4 := csSumFinRatQ_add
      (fun g => RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)) dm)
      (fun g => RatQ.mul (RatQ.mul (RatQ.mul (nu.weights g) (s.pDonor g)) (dr g)) dm)
    have s5 := csRatAddCongr
      (csSumFinRatQ_mul_right (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)) dm)
      (csSumFinRatQ_mul_right (fun g => RatQ.mul (RatQ.mul (nu.weights g) (s.pDonor g)) (dr g)) dm)
    exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) (RatQ.eqv_trans s3 (csRatSubCongr (RatQ.eqv_refl _)
      (RatQ.eqv_trans s4 s5)))
  have hFinalAlg : ∀ p1d sd gR sd2 : RatQ,
      RatQ.eqv
        (RatQ.sub (RatQ.neg p1d) (RatQ.sub gR (RatQ.add sd sd2)))
        (RatQ.add (RatQ.add (RatQ.neg (RatQ.sub p1d sd)) (RatQ.neg gR)) sd2) := by
    intro p1d sd gR sd2
    unfold RatQ.sub
    have f1 := csRatAddCongr (RatQ.eqv_refl (RatQ.neg p1d))
      (RatQ.eqv_trans (csRatNegAdd gR (RatQ.neg (RatQ.add sd sd2)))
        (csRatAddCongr (RatQ.eqv_refl (RatQ.neg gR)) (csRatNegNeg (RatQ.add sd sd2))))
    have f2 := csRatAddCongr (RatQ.eqv_refl (RatQ.neg p1d))
      (RatQ.eqv_symm (csRatAddAssoc (RatQ.neg gR) sd sd2))
    have f3 := RatQ.eqv_symm (csRatAddAssoc (RatQ.neg p1d) (RatQ.add (RatQ.neg gR) sd) sd2)
    have f4 := csRatAddCongr
      (RatQ.eqv_trans
        (csRatAddCongr (RatQ.eqv_refl (RatQ.neg p1d)) (RatQ.add_comm_eqv (RatQ.neg gR) sd))
        (RatQ.eqv_symm (csRatAddAssoc (RatQ.neg p1d) sd (RatQ.neg gR))))
      (RatQ.eqv_refl sd2)
    have f5 : RatQ.eqv (RatQ.add (RatQ.neg p1d) sd) (RatQ.neg (RatQ.add p1d (RatQ.neg sd))) :=
      RatQ.eqv_symm (RatQ.eqv_trans (csRatNegAdd p1d (RatQ.neg sd))
        (csRatAddCongr (RatQ.eqv_refl (RatQ.neg p1d)) (csRatNegNeg sd)))
    exact RatQ.eqv_trans f1 (RatQ.eqv_trans f2 (RatQ.eqv_trans f3
      (RatQ.eqv_trans f4 (csRatAddCongr (csRatAddCongr f5 (RatQ.eqv_refl _)) (RatQ.eqv_refl _)))))
  have hMexpand : RatQ.eqv
      (RatQ.neg (RatQ.sub (RatQ.mul s.p1 dm)
        (RatQ.mul (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g))) dm)))
      (RatQ.neg (RatQ.mul (RatQ.sub s.p1
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g)))) dm)) :=
    csRatNegCongr (RatQ.eqv_symm (csRatSubMul _ _ dm))
  have hStep := RatQ.eqv_trans hLHS (csRatSubCongr hTreated hDonorDiff)
  have hCombine := RatQ.eqv_trans hStep (hFinalAlg _ _ _ _)
  exact RatQ.eqv_trans hCombine (csRatAddCongr (csRatAddCongr hMexpand (RatQ.eqv_refl _)) (RatQ.eqv_refl _))

/-- CS-5 Eq. (7) algebraic variance identity: for disjoint binary group indicators
    (`G1^2 = G1`, `Gg^2 = Gg`, `G1 * Gg = 0`, `Gg * Gh = 0` for `g ≠ h`), the squared weighted
    sum of `2 x 2` efficient influence functions equals the exact Eq. (7) diagonal sum. -/
theorem cs5_eq7_weighted_if_variance_two_donors
    (g1 g2 g3 e1 e2 e3 w2 w3 r2 r3 : RatQ)
    (hw : RatQ.eqv (RatQ.add w2 w3) RatQ.one)
    (hg1sq : RatQ.eqv (RatQ.sq g1) g1)
    (hg2sq : RatQ.eqv (RatQ.sq g2) g2)
    (hg3sq : RatQ.eqv (RatQ.sq g3) g3)
    (h12 : RatQ.eqv (RatQ.mul g1 g2) RatQ.zero)
    (h13 : RatQ.eqv (RatQ.mul g1 g3) RatQ.zero)
    (h23 : RatQ.eqv (RatQ.mul g2 g3) RatQ.zero) :
    let if2 := RatQ.sub (RatQ.mul g1 e1) (RatQ.mul g2 (RatQ.mul r2 e2))
    let if3 := RatQ.sub (RatQ.mul g1 e1) (RatQ.mul g3 (RatQ.mul r3 e3))
    let weightedIF := RatQ.add (RatQ.mul w2 if2) (RatQ.mul w3 if3)
    RatQ.eqv
      (RatQ.sq weightedIF)
      (RatQ.add
        (RatQ.mul g1 (RatQ.sq e1))
        (RatQ.add
          (RatQ.mul (RatQ.sq w2) (RatQ.mul g2 (RatQ.mul (RatQ.sq r2) (RatQ.sq e2))))
          (RatQ.mul (RatQ.sq w3) (RatQ.mul g3 (RatQ.mul (RatQ.sq r3) (RatQ.sq e3)))))) := by
  intro if2 if3 weightedIF
  let A := RatQ.mul g1 e1
  let B := RatQ.mul w2 (RatQ.mul g2 (RatQ.mul r2 e2))
  let C := RatQ.mul w3 (RatQ.mul g3 (RatQ.mul r3 e3))
  -- Step 1: weightedIF = A - (B + C) using w2 + w3 = 1
  have hlin : RatQ.eqv weightedIF (RatQ.sub A (RatQ.add B C)) := by
    have h1 := csRatAddCongr (csRatMulSub w2 A (RatQ.mul g2 (RatQ.mul r2 e2)))
                             (csRatMulSub w3 A (RatQ.mul g3 (RatQ.mul r3 e3)))
    have h2 : RatQ.eqv
        (RatQ.add (RatQ.sub (RatQ.mul w2 A) B) (RatQ.sub (RatQ.mul w3 A) C))
        (RatQ.sub (RatQ.add (RatQ.mul w2 A) (RatQ.mul w3 A)) (RatQ.add B C)) := by
      unfold RatQ.sub
      exact RatQ.eqv_trans (csRatAddSwap _ _ _ _)
        (csRatAddCongr (RatQ.eqv_refl _) (RatQ.eqv_symm (csRatNegAdd B C)))
    have h3 : RatQ.eqv (RatQ.add (RatQ.mul w2 A) (RatQ.mul w3 A)) A :=
      RatQ.eqv_trans (RatQ.eqv_symm (csRatAddMul w2 w3 A))
        (RatQ.eqv_trans (csRatMulCongr hw (RatQ.eqv_refl A)) (csRatOneMul A))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (csRatSubCongr h3 (RatQ.eqv_refl _)))
  -- Step 2: cross products vanish: A*B = 0, A*C = 0, B*C = 0
  have hAB : RatQ.eqv (RatQ.mul A B) RatQ.zero := by
    have s1 := csRatMulLeftComm A w2 (RatQ.mul g2 (RatQ.mul r2 e2))
    have s2 : RatQ.eqv (RatQ.mul (RatQ.mul g1 e1) (RatQ.mul g2 (RatQ.mul r2 e2))) RatQ.zero := by
      have p1 := csRatMulAssoc g1 e1 (RatQ.mul g2 (RatQ.mul r2 e2))
      have p2 := csRatMulCongr (RatQ.eqv_refl g1) (csRatMulLeftComm e1 g2 (RatQ.mul r2 e2))
      have p3 := RatQ.eqv_symm (csRatMulAssoc g1 g2 (RatQ.mul e1 (RatQ.mul r2 e2)))
      have p4 := csRatMulCongr h12 (RatQ.eqv_refl (RatQ.mul e1 (RatQ.mul r2 e2)))
      exact RatQ.eqv_trans (RatQ.eqv_trans p1 p2) (RatQ.eqv_trans p3 (RatQ.eqv_trans p4 (csRatZeroMul _)))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl w2) s2) (csRatMulZero w2))
  have hAC : RatQ.eqv (RatQ.mul A C) RatQ.zero := by
    have s1 := csRatMulLeftComm A w3 (RatQ.mul g3 (RatQ.mul r3 e3))
    have s2 : RatQ.eqv (RatQ.mul (RatQ.mul g1 e1) (RatQ.mul g3 (RatQ.mul r3 e3))) RatQ.zero := by
      have p1 := csRatMulAssoc g1 e1 (RatQ.mul g3 (RatQ.mul r3 e3))
      have p2 := csRatMulCongr (RatQ.eqv_refl g1) (csRatMulLeftComm e1 g3 (RatQ.mul r3 e3))
      have p3 := RatQ.eqv_symm (csRatMulAssoc g1 g3 (RatQ.mul e1 (RatQ.mul r3 e3)))
      have p4 := csRatMulCongr h13 (RatQ.eqv_refl (RatQ.mul e1 (RatQ.mul r3 e3)))
      exact RatQ.eqv_trans (RatQ.eqv_trans p1 p2) (RatQ.eqv_trans p3 (RatQ.eqv_trans p4 (csRatZeroMul _)))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl w3) s2) (csRatMulZero w3))
  have hBC : RatQ.eqv (RatQ.mul B C) RatQ.zero := by
    have s1 := csRatMulAssoc w2 (RatQ.mul g2 (RatQ.mul r2 e2)) C
    have s2 := csRatMulLeftComm (RatQ.mul g2 (RatQ.mul r2 e2)) w3 (RatQ.mul g3 (RatQ.mul r3 e3))
    have s3 : RatQ.eqv (RatQ.mul (RatQ.mul g2 (RatQ.mul r2 e2)) (RatQ.mul g3 (RatQ.mul r3 e3))) RatQ.zero := by
      have p1 := csRatMulAssoc g2 (RatQ.mul r2 e2) (RatQ.mul g3 (RatQ.mul r3 e3))
      have p2 := csRatMulCongr (RatQ.eqv_refl g2) (csRatMulLeftComm (RatQ.mul r2 e2) g3 (RatQ.mul r3 e3))
      have p3 := RatQ.eqv_symm (csRatMulAssoc g2 g3 (RatQ.mul (RatQ.mul r2 e2) (RatQ.mul r3 e3)))
      have p4 := csRatMulCongr h23 (RatQ.eqv_refl (RatQ.mul (RatQ.mul r2 e2) (RatQ.mul r3 e3)))
      exact RatQ.eqv_trans (RatQ.eqv_trans p1 p2) (RatQ.eqv_trans p3 (RatQ.eqv_trans p4 (csRatZeroMul _)))
    have s4 := RatQ.eqv_trans s2 (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl w3) s3) (csRatMulZero w3))
    exact RatQ.eqv_trans s1 (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl w2) s4) (csRatMulZero w2))
  -- Step 3: orthogonal square identity (A - (B + C))^2 = A^2 + (B^2 + C^2)
  have horthSq : RatQ.eqv (RatQ.sq (RatQ.sub A (RatQ.add B C))) (RatQ.add (RatQ.sq A) (RatQ.add (RatQ.sq B) (RatQ.sq C))) := by
    have hABC : RatQ.eqv (RatQ.mul A (RatQ.add B C)) RatQ.zero :=
      RatQ.eqv_trans (csRatMulAdd A B C)
        (RatQ.eqv_trans (csRatAddCongr hAB hAC) (csRatAddZero RatQ.zero))
    have hSubSq : ∀ X Y : RatQ, RatQ.eqv (RatQ.mul X Y) RatQ.zero →
        RatQ.eqv (RatQ.sq (RatQ.sub X Y)) (RatQ.add (RatQ.sq X) (RatQ.sq Y)) := by
      intro X Y hXY
      unfold RatQ.sq
      have d1 := csRatSubMul X Y (RatQ.sub X Y)
      have d2 := csRatSubCongr (csRatMulSub X X Y) (csRatMulSub Y X Y)
      have hYX := RatQ.eqv_trans (RatQ.mul_comm_eqv Y X) hXY
      have d3 := csRatSubCongr
        (RatQ.eqv_trans (csRatSubCongr (RatQ.eqv_refl (RatQ.mul X X)) hXY) (csRatSubZero (RatQ.mul X X)))
        (RatQ.eqv_trans (csRatSubCongr hYX (RatQ.eqv_refl (RatQ.mul Y Y))) (csRatZeroSub (RatQ.mul Y Y)))
      have d4 : RatQ.eqv (RatQ.sub (RatQ.mul X X) (RatQ.neg (RatQ.mul Y Y)))
                         (RatQ.add (RatQ.mul X X) (RatQ.mul Y Y)) := by
        unfold RatQ.sub
        exact csRatAddCongr (RatQ.eqv_refl _) (csRatNegNeg _)
      exact RatQ.eqv_trans d1 (RatQ.eqv_trans d2 (RatQ.eqv_trans d3 d4))
    have hAddSq : ∀ X Y : RatQ, RatQ.eqv (RatQ.mul X Y) RatQ.zero →
        RatQ.eqv (RatQ.sq (RatQ.add X Y)) (RatQ.add (RatQ.sq X) (RatQ.sq Y)) := by
      intro X Y hXY
      unfold RatQ.sq
      have d1 := csRatAddMul X Y (RatQ.add X Y)
      have d2 := csRatAddCongr (csRatMulAdd X X Y) (csRatMulAdd Y X Y)
      have hYX := RatQ.eqv_trans (RatQ.mul_comm_eqv Y X) hXY
      have d3 := csRatAddCongr
        (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl (RatQ.mul X X)) hXY) (csRatAddZero (RatQ.mul X X)))
        (RatQ.eqv_trans (csRatAddCongr hYX (RatQ.eqv_refl (RatQ.mul Y Y))) (csRatZeroAdd (RatQ.mul Y Y)))
      exact RatQ.eqv_trans d1 (RatQ.eqv_trans d2 d3)
    exact RatQ.eqv_trans (hSubSq A (RatQ.add B C) hABC)
      (csRatAddCongr (RatQ.eqv_refl (RatQ.sq A)) (hAddSq B C hBC))
  -- Step 4: simplify squares of products using g_k^2 = g_k
  have hsqMul : ∀ x y : RatQ, RatQ.eqv (RatQ.sq (RatQ.mul x y)) (RatQ.mul (RatQ.sq x) (RatQ.sq y)) := by
    intro x y
    unfold RatQ.sq
    have s1 := csRatMulAssoc x y (RatQ.mul x y)
    have s2 := csRatMulCongr (RatQ.eqv_refl x) (csRatMulLeftComm y x y)
    have s3 := RatQ.eqv_symm (csRatMulAssoc x x (RatQ.mul y y))
    exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) s3
  have hA2 : RatQ.eqv (RatQ.sq A) (RatQ.mul g1 (RatQ.sq e1)) :=
    RatQ.eqv_trans (hsqMul g1 e1) (csRatMulCongr hg1sq (RatQ.eqv_refl (RatQ.sq e1)))
  have hB2 : RatQ.eqv (RatQ.sq B) (RatQ.mul (RatQ.sq w2) (RatQ.mul g2 (RatQ.mul (RatQ.sq r2) (RatQ.sq e2)))) := by
    have b1 := hsqMul w2 (RatQ.mul g2 (RatQ.mul r2 e2))
    have b2 := csRatMulCongr (RatQ.eqv_refl (RatQ.sq w2))
      (RatQ.eqv_trans (hsqMul g2 (RatQ.mul r2 e2)) (csRatMulCongr hg2sq (hsqMul r2 e2)))
    exact RatQ.eqv_trans b1 b2
  have hC2 : RatQ.eqv (RatQ.sq C) (RatQ.mul (RatQ.sq w3) (RatQ.mul g3 (RatQ.mul (RatQ.sq r3) (RatQ.sq e3)))) := by
    have c1 := hsqMul w3 (RatQ.mul g3 (RatQ.mul r3 e3))
    have c2 := csRatMulCongr (RatQ.eqv_refl (RatQ.sq w3))
      (RatQ.eqv_trans (hsqMul g3 (RatQ.mul r3 e3)) (csRatMulCongr hg3sq (hsqMul r3 e3)))
    exact RatQ.eqv_trans c1 c2
  exact RatQ.eqv_trans (csRatSqCongr hlin)
    (RatQ.eqv_trans horthSq (csRatAddCongr hA2 (csRatAddCongr hB2 hC2)))

/-! ### CS-6 (Thm. 3): SC Non-Orthogonality Asymmetry & Failure Witness When `v_2 != v_3` -/

/-- Under SC-only with 2 donors and tangent direction `(dw, -dw)`:
    `gateauxDerivM = 0` ALWAYS, while `gateauxDerivW = -p1 * (v2 - v3) * dw`.
    Thus Neyman orthogonality holds wrt `w` iff `v2 = v3` (when `p1 > 0`). -/
theorem cs6_two_donor_sc_asymmetry (s : PanelStratum 2) (nu : NuisanceSpec 2)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) (dm dw : RatQ) :
    let dwVec : Fin 2 → RatQ := fun g => match g.val with | 0 => dw | _ => RatQ.neg dw
    let v0 := s.vDelta nu.mDelta ⟨0, by decide⟩
    let v1 := s.vDelta nu.mDelta ⟨1, by decide⟩
    RatQ.eqv (gateauxDerivM s nu dm) RatQ.zero ∧
    RatQ.eqv (sumFinRatQ dwVec) RatQ.zero ∧
    RatQ.eqv (gateauxDerivW s nu dwVec) (RatQ.neg (RatQ.mul s.p1 (RatQ.mul (RatQ.sub v0 v1) dw))) := by
  intro dwVec v0 v1
  refine ⟨cs6_gateaux_m_always_zero s nu hr hw dm, ?_, ?_⟩
  · exact RatQ.eqv_trans (sumFinRatQ_two dwVec) (csRatSubSelf dw)
  · have h1 := cs6_gateaux_w_linear_in_vdelta s nu hr dwVec
    have h2 : RatQ.eqv
        (sumFinRatQ (fun g : Fin 2 => RatQ.mul (dwVec g) (s.vDelta nu.mDelta g)))
        (RatQ.mul (RatQ.sub v0 v1) dw) := by
      have s1 := sumFinRatQ_two (fun g : Fin 2 => RatQ.mul (dwVec g) (s.vDelta nu.mDelta g))
      have s2 : RatQ.eqv
          (RatQ.add (RatQ.mul dw v0) (RatQ.mul (RatQ.neg dw) v1))
          (RatQ.sub (RatQ.mul v0 dw) (RatQ.mul v1 dw)) := by
        unfold RatQ.sub
        exact csRatAddCongr (RatQ.mul_comm_eqv dw v0)
          (RatQ.eqv_trans (csRatMulNegLeft dw v1) (csRatNegCongr (RatQ.mul_comm_eqv dw v1)))
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (RatQ.eqv_symm (csRatSubMul v0 v1 dw)))
    exact RatQ.eqv_trans h1 (csRatNegCongr (csRatMulCongr (RatQ.eqv_refl s.p1) h2))

/-- CS-6 failure theorem: when `p1 > 0` and donor trends diverge (`v0 != v1`),
    `ThreeWayNeymanOrthogonal` is FALSE (strict SC non-orthogonality). -/
theorem cs6_sc_breaks_neyman_orthogonality_when_vdelta_differs
    (s : PanelStratum 2) (nu : NuisanceSpec 2)
    (hp1 : RatQ.lt RatQ.zero s.p1) (hr : TruePropensityRatio s nu.rRatio)
    (hw : AffineWeights nu.weights)
    (hneq : ¬ RatQ.eqv (s.vDelta nu.mDelta ⟨0, by decide⟩) (s.vDelta nu.mDelta ⟨1, by decide⟩)) :
    ¬ ThreeWayNeymanOrthogonal s nu := by
  intro horth
  let dwVec : Fin 2 → RatQ := fun g => match g.val with | 0 => RatQ.one | _ => RatQ.neg RatQ.one
  have hasym := cs6_two_donor_sc_asymmetry s nu hr hw RatQ.zero RatQ.one
  have hzeroW : RatQ.eqv (gateauxDerivW s nu dwVec) RatQ.zero := horth.2.2 dwVec hasym.2.1
  have hval : RatQ.eqv
      (RatQ.neg (RatQ.mul s.p1 (RatQ.mul (RatQ.sub (s.vDelta nu.mDelta ⟨0, by decide⟩)
                                                   (s.vDelta nu.mDelta ⟨1, by decide⟩)) RatQ.one)))
      RatQ.zero :=
    RatQ.eqv_trans (RatQ.eqv_symm hasym.2.2) hzeroW
  have hposZero : RatQ.eqv
      (RatQ.mul s.p1 (RatQ.sub (s.vDelta nu.mDelta ⟨0, by decide⟩) (s.vDelta nu.mDelta ⟨1, by decide⟩)))
      RatQ.zero := by
    have h1 := RatQ.eqv_trans (RatQ.eqv_symm (csRatNegNeg _)) (RatQ.eqv_trans (csRatNegCongr hval) csRatNegZero)
    exact RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl s.p1) (RatQ.eqv_symm (csRatMulOne _))) h1
  have hdiffZero := csRatMulEqvZeroCancelLeft hp1 hposZero
  exact hneq ((csRatSubEqvZeroIff _ _).mp hdiffZero)

/-- Concrete CS-6 witness on `scOnlyStratum`: `d_m = 0` holds, while `d_w != 0` and `d_r != 0`. -/
theorem cs6_concrete_sc_only_asymmetry_witness :
    let dm := evalGateauxMList (mkRatQ 1 3) RatQ.one [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
    let dw := evalGateauxWList (RatQ.ofInt 2) [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.neg RatQ.one]
    let dr := evalGateauxRList (RatQ.ofInt 2) [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.zero]
    RatQ.eqv dm RatQ.zero ∧ ¬ RatQ.eqv dw RatQ.zero ∧ ¬ RatQ.eqv dr RatQ.zero := by
  decide

/-- Concrete CS-5 witness: simultaneous `(r, m_Delta)` perturbation yields exact nonzero product remainder. -/
theorem cs5_second_order_rm_nonzero_witness :
    let rem := evalSecondOrderRMList (mkRatQ 1 2) [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.zero]
    RatQ.eqv rem (mkRatQ 1 12) ∧ ¬ RatQ.eqv rem RatQ.zero := by
  decide

/-! ### Exact Weight Perturbation Bridge & General Propensity-Ratio Non-Orthogonality Under SC -/

/-- Exact weight-perturbation identity: perturbing `w -> w + dw` at fixed `(m_Delta, r)` changes
    `expectedPi1Phi` by `gateauxDerivW s nu dw` with zero higher-order remainder. -/
theorem cs5_gateaux_w_exact_perturbation {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (dw : Fin nG → RatQ) :
    let nuPert : NuisanceSpec nG :=
      { mDelta := nu.mDelta
        rRatio := nu.rRatio
        weights := fun g => RatQ.add (nu.weights g) (dw g) }
    RatQ.eqv
      (RatQ.sub (expectedPi1Phi s nuPert) (expectedPi1Phi s nu))
      (gateauxDerivW s nu dw) := by
  intro nuPert
  unfold expectedPi1Phi gateauxDerivW
  have hterm : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (RatQ.add (nu.weights g) (dw g)) (nu.rRatio g))
                  (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
        (RatQ.add
          (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
          (RatQ.mul (RatQ.mul (dw g) (nu.rRatio g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))) := by
    intro g
    exact RatQ.eqv_trans
      (csRatMulCongr (csRatAddMul (nu.weights g) (dw g) (nu.rRatio g))
                     (RatQ.eqv_refl (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
      (csRatAddMul (RatQ.mul (nu.weights g) (nu.rRatio g))
                   (RatQ.mul (dw g) (nu.rRatio g))
                   (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
  have hsum : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (RatQ.add (nu.weights g) (dw g)) (nu.rRatio g))
        (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
      (RatQ.add
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
          (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))
        (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (dw g) (nu.rRatio g))
          (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))) :=
    RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_add _ _)
  have halg : ∀ A B C : RatQ,
      RatQ.eqv (RatQ.sub (RatQ.sub A (RatQ.add B C)) (RatQ.sub A B)) (RatQ.neg C) := by
    intro A B C
    have h1 := csRatSubCongr (RatQ.eqv_symm (csRatSubSub A B C)) (RatQ.eqv_refl (RatQ.sub A B))
    unfold RatQ.sub
    have h2 := csRatAddAssoc (RatQ.add A (RatQ.neg B)) (RatQ.neg C) (RatQ.neg (RatQ.add A (RatQ.neg B)))
    have h3 := csRatAddCongr (RatQ.eqv_refl (RatQ.add A (RatQ.neg B)))
      (RatQ.add_comm_eqv (RatQ.neg C) (RatQ.neg (RatQ.add A (RatQ.neg B))))
    have h4 := RatQ.eqv_symm (csRatAddAssoc (RatQ.add A (RatQ.neg B))
      (RatQ.neg (RatQ.add A (RatQ.neg B))) (RatQ.neg C))
    have h5 := csRatAddCongr (csRatSubSelf (RatQ.add A (RatQ.neg B))) (RatQ.eqv_refl (RatQ.neg C))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3
      (RatQ.eqv_trans h4 (RatQ.eqv_trans h5 (csRatZeroAdd (RatQ.neg C))))))
  exact RatQ.eqv_trans
    (csRatSubCongr (csRatSubCongr (RatQ.eqv_refl _) hsum) (RatQ.eqv_refl _))
    (halg _ _ _)

private theorem sumFinRatQ_indicator {nG : Nat} :
    ∀ (g0 : Fin nG) (f : Fin nG → RatQ),
      (∀ g : Fin nG, g ≠ g0 → RatQ.eqv (f g) RatQ.zero) →
      RatQ.eqv (sumFinRatQ f) (f g0) := by
  induction nG with
  | zero => intro g0; exact Fin.elim0 g0
  | succ m ih =>
    intro g0 f hZero
    change RatQ.eqv (RatQ.add (sumFinRatQ (fun i : Fin m => f i.castSucc)) (f (Fin.last m))) (f g0)
    cases Nat.decLt g0.val m with
    | isTrue hlt =>
      let g0' : Fin m := ⟨g0.val, hlt⟩
      have hcastEq : g0'.castSucc = g0 := Fin.ext rfl
      have hlastNe : Fin.last m ≠ g0 := by
        intro heq
        have hv : m = g0.val := congrArg Fin.val heq
        rw [← hv] at hlt
        exact Nat.lt_irrefl m hlt
      have hlastZero := hZero (Fin.last m) hlastNe
      have hsubZero : ∀ i : Fin m, i ≠ g0' → RatQ.eqv (f i.castSucc) RatQ.zero := by
        intro i hne
        apply hZero i.castSucc
        intro heq
        have hv : i.castSucc.val = g0.val := congrArg Fin.val heq
        exact hne (Fin.ext hv)
      have hih := ih g0' (fun i => f i.castSucc) hsubZero
      have hih' : RatQ.eqv (sumFinRatQ (fun i : Fin m => f i.castSucc)) (f g0) := by
        simpa [hcastEq] using hih
      exact RatQ.eqv_trans (csRatAddCongr hih' hlastZero) (csRatAddZero (f g0))
    | isFalse hlt =>
      have hge : m ≤ g0.val := Nat.le_of_not_lt hlt
      have hle : g0.val ≤ m := Nat.lt_succ_iff.mp g0.isLt
      have hlastEq : Fin.last m = g0 := Fin.ext (Nat.le_antisymm hge hle)
      have hallZero : ∀ i : Fin m, RatQ.eqv (f i.castSucc) RatQ.zero := by
        intro i
        apply hZero i.castSucc
        intro heq
        have hv : i.val = g0.val := congrArg Fin.val heq
        rw [← hv] at hge
        exact Nat.not_lt.mpr hge i.isLt
      have hprevZero : RatQ.eqv (sumFinRatQ (fun i : Fin m => f i.castSucc)) RatQ.zero :=
        RatQ.eqv_trans (csSumFinRatQ_congr hallZero) csSumFinRatQ_zero
      have hlastRefl : RatQ.eqv (f (Fin.last m)) (f g0) := by
        simpa [hlastEq] using (RatQ.eqv_refl (f g0))
      exact RatQ.eqv_trans (csRatAddCongr hprevZero hlastRefl) (csRatZeroAdd (f g0))

/-- General-`N_G` CS-6 propensity-ratio non-orthogonality under SC:
    for any donor `g0` with nonzero `w_{g0} * p_{g0} * v_{Delta,g0}`, perturbing `r_{g0}` by `1`
    yields `gateauxDerivR = -(w_{g0} * p_{g0} * v_{Delta,g0}) != 0`. -/
theorem cs6_gateaux_r_indicator_nonzero {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (g0 : Fin nG)
    (hNonZero : ¬ RatQ.eqv (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0))) RatQ.zero) :
    let dr : Fin nG → RatQ := fun g => if g = g0 then RatQ.one else RatQ.zero
    RatQ.eqv (gateauxDerivR s nu dr)
      (RatQ.neg (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0)))) ∧
    ¬ RatQ.eqv (gateauxDerivR s nu dr) RatQ.zero := by
  intro dr
  unfold gateauxDerivR
  have hZero : ∀ g : Fin nG, g ≠ g0 →
      RatQ.eqv (RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))
               RatQ.zero := by
    intro g hne
    have hdr : dr g = RatQ.zero := by simp [dr, hne]
    rw [hdr]
    exact RatQ.eqv_trans (csRatMulCongr (csRatMulZero (nu.weights g)) (RatQ.eqv_refl _)) (csRatZeroMul _)
  have hsum := sumFinRatQ_indicator g0
    (fun g => RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))) hZero
  have hdr0 : dr g0 = RatQ.one := by simp [dr]
  have hval0 : RatQ.eqv
      (RatQ.mul (RatQ.mul (nu.weights g0) (dr g0)) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0)))
      (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0))) := by
    rw [hdr0]
    exact csRatMulCongr (csRatMulOne (nu.weights g0)) (RatQ.eqv_refl _)
  have hform : RatQ.eqv
      (RatQ.neg (sumFinRatQ (fun g => RatQ.mul (RatQ.mul (nu.weights g) (dr g)) (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g)))))
      (RatQ.neg (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0)))) :=
    csRatNegCongr (RatQ.eqv_trans hsum hval0)
  refine ⟨hform, ?_⟩
  intro hz
  have hnegZero := RatQ.eqv_trans (RatQ.eqv_symm hform) hz
  have hposZero := RatQ.eqv_trans (RatQ.eqv_symm (csRatNegNeg _))
    (RatQ.eqv_trans (csRatNegCongr hnegZero) csRatNegZero)
  exact hNonZero hposZero

end CausalSynthCert.NeymanAsymmetry
