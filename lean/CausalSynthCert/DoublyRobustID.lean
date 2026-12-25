/-
  CausalSynthCert.DoublyRobustID — Pillar 1: Doubly Robust Identification, Bias & Non-Nestedness
  Covers Laws CS-1, CS-2, CS-3, and CS-4 (Sun, Xie & Zhang, arXiv:2503.11375, Sec. 2.2-2.3, Thm. 1).
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.RatQBridge
import CausalSynthCert.Spec.CoreSpec
import CausalSynthCert.Spec.VectorSchema

namespace CausalSynthCert.DoublyRobustID

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CausalSynthCert
open CausalSynthCert.RatQBridge
open CausalSynthCert.Spec

/-! ### Helper Identities on `Fin 2` and General Donor Sums -/

theorem sumFinRatQ_two (f : Fin 2 → RatQ) :
    RatQ.eqv (sumFinRatQ f) (RatQ.add (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)) :=
  csRatAddCongr (csRatZeroAdd (f ⟨0, by decide⟩)) (RatQ.eqv_refl (f ⟨1, by decide⟩))

theorem trueRatios_satisfy_spec {nG : Nat} (s : PanelStratum nG)
    (hp : ∀ g : Fin nG, RatQ.lt RatQ.zero (s.pDonor g)) :
    TruePropensityRatio s (s.trueRatios hp) := by
  intro g
  exact csRatDivPosMulEqv s.p1 (s.pDonor g) (hp g)

theorem delta1Obs_eqv_theta_add_delta1Untreated {nG : Nat} (s : PanelStratum nG) :
    RatQ.eqv s.delta1Obs (RatQ.add s.theta s.delta1Untreated) :=
  csRatSubSplit s.mu1Post1 s.mu1Post0 s.mu1Pre

/-- Under true propensity ratios `r_g * p_g = p1`, the donor sum simplifies to
    `p1 * sum_g w_g * (deltaDonor_g - mDelta)`. -/
theorem donor_sum_under_true_propensity {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) :
    RatQ.eqv
      (sumFinRatQ (fun g =>
        RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                 (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta))))
      (RatQ.mul s.p1 (sumFinRatQ (fun g =>
        RatQ.mul (nu.weights g) (RatQ.sub (s.deltaDonor g) nu.mDelta)))) := by
  have hterm : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                  (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta)))
        (RatQ.mul s.p1 (RatQ.mul (nu.weights g) (RatQ.sub (s.deltaDonor g) nu.mDelta))) := by
    intro g
    have h1 := csRatMulAssoc (nu.weights g) (nu.rRatio g)
      (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta))
    have h2 := csRatMulCongr (RatQ.eqv_refl (nu.weights g))
      (RatQ.eqv_symm (csRatMulAssoc (nu.rRatio g) (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta)))
    have h3 := csRatMulCongr (RatQ.eqv_refl (nu.weights g))
      (csRatMulCongr (hr g) (RatQ.eqv_refl (RatQ.sub (s.deltaDonor g) nu.mDelta)))
    have h4 := csRatMulLeftComm (nu.weights g) s.p1 (RatQ.sub (s.deltaDonor g) nu.mDelta)
    exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) (RatQ.eqv_trans h3 h4)
  exact RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_mul_left s.p1 _)

/-- Key cancellation lemma: with `sum_g w_g = 1`, `sum_g w_g * (d_g - m) = (sum_g w_g * d_g) - m`. -/
theorem affine_weighted_diff_sum {nG : Nat} (w d : Fin nG → RatQ) (m : RatQ)
    (hw : AffineWeights w) :
    RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (w g) (RatQ.sub (d g) m)))
      (RatQ.sub (sumFinRatQ (fun g => RatQ.mul (w g) (d g))) m) := by
  have h1 : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (w g) (RatQ.sub (d g) m)))
      (sumFinRatQ (fun g => RatQ.sub (RatQ.mul (w g) (d g)) (RatQ.mul (w g) m))) :=
    csSumFinRatQ_congr (fun g => csRatMulSub (w g) (d g) m)
  have h2 := csSumFinRatQ_sub (fun g => RatQ.mul (w g) (d g)) (fun g => RatQ.mul (w g) m)
  have h3 := csSumFinRatQ_mul_right w m
  have h4 := RatQ.eqv_trans h3 (RatQ.eqv_trans (csRatMulCongr hw (RatQ.eqv_refl m)) (csRatOneMul m))
  exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) (csRatSubCongr (RatQ.eqv_refl _) h4)

/-! ### CS-1 (Thm. 1(i)a): PT + True `m_Delta` Identifies ATT for Arbitrary `p_tilde, w_tilde` -/

theorem cs1_pt_true_outcome_dr {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hpt : ParallelTrendsHold s nu.mDelta) :
    IdentifiesATT s nu := by
  unfold IdentifiesATT expectedPi1Phi
  have hdZero : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                  (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta)))
        RatQ.zero := by
    intro g
    have hdiff : RatQ.eqv (RatQ.sub (s.deltaDonor g) nu.mDelta) RatQ.zero :=
      (csRatSubEqvZeroIff (s.deltaDonor g) nu.mDelta).mpr (hpt.2 g)
    have hinner := RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (s.pDonor g)) hdiff)
      (csRatMulZero (s.pDonor g))
    exact RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl _) hinner) (csRatMulZero _)
  have hsumZero : RatQ.eqv
      (sumFinRatQ (fun g =>
        RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                 (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta))))
      RatQ.zero :=
    RatQ.eqv_trans (csSumFinRatQ_congr hdZero) csSumFinRatQ_zero
  have h1 : RatQ.eqv (RatQ.sub s.delta1Obs nu.mDelta) s.theta := by
    have ha := csRatSubCongr (delta1Obs_eqv_theta_add_delta1Untreated s) (RatQ.eqv_symm hpt.1)
    exact RatQ.eqv_trans ha (csRatSubAddCancel s.theta s.delta1Untreated)
  have h2 := csRatSubCongr (csRatMulCongr (RatQ.eqv_refl s.p1) h1) hsumZero
  exact RatQ.eqv_trans h2 (csRatSubZero (RatQ.mul s.p1 s.theta))

/-! ### CS-4 Core Identity: Exact Bias Decomposition Under True Propensity & Affine Weights -/

theorem cs4_exact_bias_decomposition {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    RatQ.eqv
      (RatQ.sub (expectedPi1Phi s nu) (RatQ.mul s.p1 s.theta))
      (RatQ.mul s.p1
        (RatQ.sub s.delta1Untreated
          (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))))) := by
  unfold expectedPi1Phi
  have hdonor := RatQ.eqv_trans (donor_sum_under_true_propensity s nu hr)
    (csRatMulCongr (RatQ.eqv_refl s.p1)
      (affine_weighted_diff_sum nu.weights s.deltaDonor nu.mDelta hw))
  have hphi : RatQ.eqv
      (RatQ.sub (RatQ.mul s.p1 (RatQ.sub s.delta1Obs nu.mDelta))
                (sumFinRatQ (fun g =>
                  RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
                           (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta)))))
      (RatQ.mul s.p1
        (RatQ.sub (RatQ.sub s.delta1Obs nu.mDelta)
                  (RatQ.sub (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))) nu.mDelta))) :=
    RatQ.eqv_trans (csRatSubCongr (RatQ.eqv_refl _) hdonor) (RatQ.eqv_symm (csRatMulSub s.p1 _ _))
  -- Cancel arbitrary nu.mDelta: (delta1Obs - m) - (W - m) = delta1Obs - W
  let W := sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))
  have hcancelM : RatQ.eqv
      (RatQ.sub (RatQ.sub s.delta1Obs nu.mDelta) (RatQ.sub W nu.mDelta))
      (RatQ.sub s.delta1Obs W) := by
    have hsub : RatQ.eqv
        (RatQ.sub (RatQ.sub s.delta1Obs nu.mDelta) (RatQ.sub W nu.mDelta))
        (RatQ.add (RatQ.sub s.delta1Obs nu.mDelta) (RatQ.sub nu.mDelta W)) := by
      unfold RatQ.sub
      have hneg := RatQ.eqv_trans (csRatNegAdd W (RatQ.neg nu.mDelta))
        (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl (RatQ.neg W)) (csRatNegNeg nu.mDelta))
                        (RatQ.add_comm_eqv (RatQ.neg W) nu.mDelta))
      exact csRatAddCongr (RatQ.eqv_refl _) hneg
    exact RatQ.eqv_trans hsub (RatQ.eqv_symm (csRatSubSplit s.delta1Obs nu.mDelta W))
  have hphi2 := RatQ.eqv_trans hphi (csRatMulCongr (RatQ.eqv_refl s.p1) hcancelM)
  have hdiff : RatQ.eqv
      (RatQ.sub (RatQ.mul s.p1 (RatQ.sub s.delta1Obs W)) (RatQ.mul s.p1 s.theta))
      (RatQ.mul s.p1 (RatQ.sub (RatQ.sub s.delta1Obs W) s.theta)) :=
    RatQ.eqv_symm (csRatMulSub s.p1 (RatQ.sub s.delta1Obs W) s.theta)
  have hinner : RatQ.eqv (RatQ.sub (RatQ.sub s.delta1Obs W) s.theta) (RatQ.sub s.delta1Untreated W) := by
    have hsplit := csRatSubCongr (delta1Obs_eqv_theta_add_delta1Untreated s) (RatQ.eqv_refl W)
    have hrearr : RatQ.eqv
        (RatQ.sub (RatQ.sub (RatQ.add s.theta s.delta1Untreated) W) s.theta)
        (RatQ.sub s.delta1Untreated W) := by
      unfold RatQ.sub
      have h1 := csRatAddAssoc s.theta s.delta1Untreated (RatQ.neg W)
      have h2 := csRatAddCongr h1 (RatQ.eqv_refl (RatQ.neg s.theta))
      have h3 := csRatAddAssoc s.theta (RatQ.add s.delta1Untreated (RatQ.neg W)) (RatQ.neg s.theta)
      have h4 := csRatAddCongr (RatQ.eqv_refl s.theta)
        (RatQ.add_comm_eqv (RatQ.add s.delta1Untreated (RatQ.neg W)) (RatQ.neg s.theta))
      have h5 := RatQ.eqv_symm (csRatAddAssoc s.theta (RatQ.neg s.theta) (RatQ.add s.delta1Untreated (RatQ.neg W)))
      have h6 := csRatAddCongr (csRatSubSelf s.theta) (RatQ.eqv_refl (RatQ.add s.delta1Untreated (RatQ.neg W)))
      exact RatQ.eqv_trans (RatQ.eqv_trans h2 h3) (RatQ.eqv_trans (RatQ.eqv_trans h4 h5)
        (RatQ.eqv_trans h6 (csRatZeroAdd _)))
    exact RatQ.eqv_trans (csRatSubCongr hsplit (RatQ.eqv_refl s.theta)) hrearr
  exact RatQ.eqv_trans (csRatSubCongr hphi2 (RatQ.eqv_refl (RatQ.mul s.p1 s.theta)))
    (RatQ.eqv_trans hdiff (csRatMulCongr (RatQ.eqv_refl s.p1) hinner))

/-! ### CS-2 (Thm. 1(i)b): PT + True Propensity Identifies ATT for Arbitrary `m_tilde, w_tilde` -/

theorem cs2_pt_true_propensity_dr {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (mTrue : RatQ) (hpt : ParallelTrendsHold s mTrue)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    IdentifiesATT s nu := by
  have hbias := cs4_exact_bias_decomposition s nu hr hw
  have hsumM : RatQ.eqv (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))) mTrue := by
    have h1 := csSumFinRatQ_congr (fun g => csRatMulCongr (RatQ.eqv_refl (nu.weights g)) (hpt.2 g))
    have h2 := csSumFinRatQ_mul_right nu.weights mTrue
    have h3 := RatQ.eqv_trans (csRatMulCongr hw (RatQ.eqv_refl mTrue)) (csRatOneMul mTrue)
    exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) h3
  have hzeroBias : RatQ.eqv
      (RatQ.sub s.delta1Untreated (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))))
      RatQ.zero :=
    (csRatSubEqvZeroIff _ _).mpr (RatQ.eqv_trans hpt.1 (RatQ.eqv_symm hsumM))
  have hsubZero := RatQ.eqv_trans hbias
    (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl s.p1) hzeroBias) (csRatMulZero s.p1))
  exact (csRatSubEqvZeroIff _ _).mp hsubZero

/-! ### CS-3 (Thm. 1(ii)): SC + True `(p, w)` Identifies ATT for Arbitrary `m_tilde` (Even Without PT) -/

theorem cs3_sc_dr {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hsc : SyntheticControlHold s nu.weights) (hr : TruePropensityRatio s nu.rRatio) :
    IdentifiesATT s nu := by
  have hbias := cs4_exact_bias_decomposition s nu hr hsc.1
  have hsumDelta : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g)))
      s.delta1Untreated := by
    have h1 : RatQ.eqv
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g)))
        (sumFinRatQ (fun g => RatQ.sub (RatQ.mul (nu.weights g) (s.muDonorPost g))
                                       (RatQ.mul (nu.weights g) (s.muDonorPre g)))) :=
      csSumFinRatQ_congr (fun g => csRatMulSub (nu.weights g) (s.muDonorPost g) (s.muDonorPre g))
    have h2 := csSumFinRatQ_sub
      (fun g => RatQ.mul (nu.weights g) (s.muDonorPost g))
      (fun g => RatQ.mul (nu.weights g) (s.muDonorPre g))
    exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2)
      (csRatSubCongr (RatQ.eqv_symm hsc.2.2) (RatQ.eqv_symm hsc.2.1))
  have hzeroBias : RatQ.eqv
      (RatQ.sub s.delta1Untreated (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))))
      RatQ.zero :=
    (csRatSubEqvZeroIff _ _).mpr (RatQ.eqv_symm hsumDelta)
  have hsubZero := RatQ.eqv_trans hbias
    (RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl s.p1) hzeroBias) (csRatMulZero s.p1))
  exact (csRatSubEqvZeroIff _ _).mp hsubZero

/-- Eq. (3) synthetic-control contrast & DiD-forecast decomposition:
    under SC + true propensity, the contrast applied to the DiD forecast `Y_{T-1} + m_tilde` vanishes. -/
theorem cs3_did_forecast_contrast_vanishes {nG : Nat} (s : PanelStratum nG)
    (w r : Fin nG → RatQ) (mTilde : RatQ)
    (hsc : SyntheticControlHold s w) (hr : TruePropensityRatio s r) :
    RatQ.eqv
      (RatQ.sub
        (RatQ.mul s.p1 (RatQ.add s.mu1Pre mTilde))
        (sumFinRatQ (fun g =>
          RatQ.mul (RatQ.mul (w g) (r g))
                   (RatQ.mul (s.pDonor g) (RatQ.add (s.muDonorPre g) mTilde)))))
      RatQ.zero := by
  have hterm : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.mul (RatQ.mul (w g) (r g)) (RatQ.mul (s.pDonor g) (RatQ.add (s.muDonorPre g) mTilde)))
        (RatQ.mul s.p1 (RatQ.add (RatQ.mul (w g) (s.muDonorPre g)) (RatQ.mul (w g) mTilde))) := by
    intro g
    have h1 := csRatMulAssoc (w g) (r g) (RatQ.mul (s.pDonor g) (RatQ.add (s.muDonorPre g) mTilde))
    have h2 := csRatMulCongr (RatQ.eqv_refl (w g))
      (RatQ.eqv_symm (csRatMulAssoc (r g) (s.pDonor g) (RatQ.add (s.muDonorPre g) mTilde)))
    have h3 := csRatMulCongr (RatQ.eqv_refl (w g))
      (csRatMulCongr (hr g) (RatQ.eqv_refl (RatQ.add (s.muDonorPre g) mTilde)))
    have h4 := csRatMulLeftComm (w g) s.p1 (RatQ.add (s.muDonorPre g) mTilde)
    have h5 := csRatMulCongr (RatQ.eqv_refl s.p1) (csRatMulAdd (w g) (s.muDonorPre g) mTilde)
    exact RatQ.eqv_trans (RatQ.eqv_trans h1 h2) (RatQ.eqv_trans (RatQ.eqv_trans h3 h4) h5)
  have hsum : RatQ.eqv
      (sumFinRatQ (fun g =>
        RatQ.mul (RatQ.mul (w g) (r g)) (RatQ.mul (s.pDonor g) (RatQ.add (s.muDonorPre g) mTilde))))
      (RatQ.mul s.p1 (RatQ.add s.mu1Pre mTilde)) := by
    have ha := RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_mul_left s.p1 _)
    have hb := csSumFinRatQ_add (fun g => RatQ.mul (w g) (s.muDonorPre g)) (fun g => RatQ.mul (w g) mTilde)
    have hc := RatQ.eqv_trans (csSumFinRatQ_mul_right w mTilde)
      (RatQ.eqv_trans (csRatMulCongr hsc.1 (RatQ.eqv_refl mTilde)) (csRatOneMul mTilde))
    have hd := csRatAddCongr (RatQ.eqv_symm hsc.2.1) hc
    exact RatQ.eqv_trans ha (csRatMulCongr (RatQ.eqv_refl s.p1) (RatQ.eqv_trans hb hd))
  exact (csRatSubEqvZeroIff _ _).mpr (RatQ.eqv_symm hsum)

/-! ### CS-4 Strict Non-Nestedness Separating Witnesses (`PT ∧ ¬SC` and `SC ∧ ¬PT`) -/

/-- Separating model 1: PT holds with `m_Delta = 1`, while treated level `10` lies outside the
    affine hull of identical donors `(0, 0)`, so NO affine weight vector satisfies SC. -/
def ptOnlyStratum : PanelStratum 2 :=
  { p1 := mkRatQ 1 3
    pDonor := fun _ => mkRatQ 1 3
    mu1Post1 := RatQ.ofInt 13
    mu1Post0 := RatQ.ofInt 11
    mu1Pre := RatQ.ofInt 10
    muDonorPost := fun _ => RatQ.one
    muDonorPre := fun _ => RatQ.zero }

theorem cs4_non_nested_pt_without_sc :
    ParallelTrendsHold ptOnlyStratum RatQ.one ∧
    ∀ w : Fin 2 → RatQ, AffineWeights w → ¬ SyntheticControlHold ptOnlyStratum w := by
  constructor
  · constructor
    · decide
    · intro _
      exact (by decide : RatQ.eqv (RatQ.sub RatQ.one RatQ.zero) RatQ.one)
  · intro w _ hsc
    have hzero : RatQ.eqv (sumFinRatQ (fun g : Fin 2 => RatQ.mul (w g) (ptOnlyStratum.muDonorPre g)))
                          RatQ.zero := by
      have h1 := csSumFinRatQ_congr (fun g : Fin 2 => csRatMulZero (w g))
      exact RatQ.eqv_trans h1 csSumFinRatQ_zero
    have h10 : RatQ.eqv (RatQ.ofInt 10) RatQ.zero := RatQ.eqv_trans hsc.2.1 hzero
    exact (by decide : ¬ RatQ.eqv (RatQ.ofInt 10) RatQ.zero) h10

/-- Separating model 2: SC holds with `w = (1/2, 1/2)` (`mu1_pre = 1, mu1_0 = 3`), while donor 0
    has trend `0` and donor 1 has trend `4`, so NO common trend `m_Delta` satisfies PT. -/
def scOnlyStratum : PanelStratum 2 :=
  { p1 := mkRatQ 1 3
    pDonor := fun _ => mkRatQ 1 3
    mu1Post1 := RatQ.ofInt 5
    mu1Post0 := RatQ.ofInt 3
    mu1Pre := RatQ.one
    muDonorPost := fun g => match g.val with | 0 => RatQ.zero | _ => RatQ.ofInt 6
    muDonorPre := fun g => match g.val with | 0 => RatQ.zero | _ => RatQ.ofInt 2 }

def halfWeights : Fin 2 → RatQ := fun _ => mkRatQ 1 2

theorem cs4_non_nested_sc_without_pt :
    SyntheticControlHold scOnlyStratum halfWeights ∧
    ∀ mDelta : RatQ, ¬ ParallelTrendsHold scOnlyStratum mDelta := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · unfold AffineWeights; decide
    · decide
    · decide
  · intro mDelta hpt
    have h0 : RatQ.eqv (scOnlyStratum.deltaDonor ⟨0, by decide⟩) mDelta := hpt.2 ⟨0, by decide⟩
    have h1 : RatQ.eqv (scOnlyStratum.deltaDonor ⟨1, by decide⟩) mDelta := hpt.2 ⟨1, by decide⟩
    have h01 : RatQ.eqv (scOnlyStratum.deltaDonor ⟨0, by decide⟩)
                        (scOnlyStratum.deltaDonor ⟨1, by decide⟩) :=
      RatQ.eqv_trans h0 (RatQ.eqv_symm h1)
    exact (by decide : ¬ RatQ.eqv (scOnlyStratum.deltaDonor ⟨0, by decide⟩)
                                  (scOnlyStratum.deltaDonor ⟨1, by decide⟩)) h01

/-! ### Sharpness Witnesses for Dropped Hypotheses in CS-1, CS-2, and CS-3 -/

/-- CS-1 sharpness: violating PT on treated group (`mu1_0 - mu1_pre = 2 != 1`) creates nonzero bias. -/
theorem cs1_pt_violation_nonzero_bias_witness :
    let ephi := evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 4) RatQ.zero RatQ.one
                  [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
                  [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
    let p1Theta := RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 4) (RatQ.ofInt 2))
    ¬ RatQ.eqv ephi p1Theta := by
  decide

/-- CS-2 sharpness: non-affine weights (`w2 + w3 = 3/2 != 1`) prevent misspecified `m_tilde` cancellation. -/
theorem cs2_non_affine_weights_bias_witness :
    let ephi := evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 3) RatQ.zero (RatQ.ofInt 5)
                  [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, mkRatQ 1 2]
                  [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
    let p1Theta := RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 3) RatQ.one)
    ¬ RatQ.eqv ephi p1Theta := by
  decide

/-- CS-3 sharpness: wrong weights `w = (1, 0)` under SC-only break ATT identification. -/
theorem cs3_wrong_weights_under_sc_bias_witness :
    let ephi := evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 5) RatQ.one RatQ.zero
                  [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, RatQ.zero]
                  [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
    let p1Theta := RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 5) (RatQ.ofInt 3))
    ¬ RatQ.eqv ephi p1Theta := by
  decide

end CausalSynthCert.DoublyRobustID
