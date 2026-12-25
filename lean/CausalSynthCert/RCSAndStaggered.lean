/-
  CausalSynthCert.RCSAndStaggered — Pillar 4: Repeated Cross-Sections & Staggered Adoption
  Covers Law CS-9 (Sun, Xie & Zhang, arXiv:2503.11375, Secs. 4-5, Corollaries 5 & 9).
  Includes exact DR identification for phi_rc and staggered phi^{g,e}, ES(e) aggregation,
  and the exact Staggered Forbidden-Donor Trap bias theorem & sign-flip witness.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.RatQBridge
import CausalSynthCert.DoublyRobustID

namespace CausalSynthCert.RCSAndStaggered

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CausalSynthCert
open CausalSynthCert.RatQBridge
open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID

/-! ### Part A: Repeated Cross-Sectional Identification (`phi_rc`, Corollary 5) -/

/-- Under Time Invariance (`lambda_T > 0, lambda_{T-1} > 0`), the RCS scaled moment
    `E[pi_1 * phi_rc | X]` equals the panel moment `E[pi_1 * phi | X]` with `m_Delta = m_rc`. -/
theorem cs9_rcs_reduces_to_panel_moment {nG : Nat} (rc : RCSStratum nG)
    (muPostTilde muPreTilde : RatQ) (r w : Fin nG → RatQ) :
    RatQ.eqv
      (expectedPi1PhiRC rc muPostTilde muPreTilde r w)
      (expectedPi1Phi rc.panel { mDelta := rc.effectiveMDelta muPostTilde muPreTilde, rRatio := r, weights := w }) := by
  unfold expectedPi1PhiRC expectedPi1Phi PanelStratum.delta1Obs PanelStratum.deltaDonor
  have hd1 : RatQ.eqv
      (RatQ.sub
        (RatQ.divPos (RatQ.mul rc.lamPost rc.panel.mu1Post1) rc.lamPost rc.hLamPost)
        (RatQ.divPos (RatQ.mul rc.lamPre rc.panel.mu1Pre) rc.lamPre rc.hLamPre))
      (RatQ.sub rc.panel.mu1Post1 rc.panel.mu1Pre) :=
    csRatSubCongr
      (RatQ.eqv_trans (csRatDivPosCongr (RatQ.mul_comm_eqv rc.lamPost rc.panel.mu1Post1)
        (RatQ.eqv_refl rc.lamPost) rc.hLamPost rc.hLamPost)
        (csRatMulDivPosCancel rc.panel.mu1Post1 rc.lamPost rc.hLamPost))
      (RatQ.eqv_trans (csRatDivPosCongr (RatQ.mul_comm_eqv rc.lamPre rc.panel.mu1Pre)
        (RatQ.eqv_refl rc.lamPre) rc.hLamPre rc.hLamPre)
        (csRatMulDivPosCancel rc.panel.mu1Pre rc.lamPre rc.hLamPre))
  have hdDonor : ∀ g : Fin nG,
      RatQ.eqv
        (RatQ.sub
          (RatQ.divPos (RatQ.mul rc.lamPost (rc.panel.muDonorPost g)) rc.lamPost rc.hLamPost)
          (RatQ.divPos (RatQ.mul rc.lamPre (rc.panel.muDonorPre g)) rc.lamPre rc.hLamPre))
        (RatQ.sub (rc.panel.muDonorPost g) (rc.panel.muDonorPre g)) := by
    intro g
    exact csRatSubCongr
      (RatQ.eqv_trans (csRatDivPosCongr (RatQ.mul_comm_eqv rc.lamPost (rc.panel.muDonorPost g))
        (RatQ.eqv_refl rc.lamPost) rc.hLamPost rc.hLamPost)
        (csRatMulDivPosCancel (rc.panel.muDonorPost g) rc.lamPost rc.hLamPost))
      (RatQ.eqv_trans (csRatDivPosCongr (RatQ.mul_comm_eqv rc.lamPre (rc.panel.muDonorPre g))
        (RatQ.eqv_refl rc.lamPre) rc.hLamPre rc.hLamPre)
        (csRatMulDivPosCancel (rc.panel.muDonorPre g) rc.lamPre rc.hLamPre))
  exact csRatSubCongr
    (csRatMulCongr (RatQ.eqv_refl rc.panel.p1) (csRatSubCongr hd1 (RatQ.eqv_refl _)))
    (csSumFinRatQ_congr (fun g =>
      csRatMulCongr (RatQ.eqv_refl _)
        (csRatMulCongr (RatQ.eqv_refl _) (csRatSubCongr (hdDonor g) (RatQ.eqv_refl _)))))

/-- Corollary 5(i)a: RCS DR identification under `PT + TI` + true `(mu_{G!=1,T}, mu_{G!=1,T-1})`. -/
theorem cs9_rcs_pt_true_outcome_dr {nG : Nat} (rc : RCSStratum nG)
    (muPost muPre : RatQ) (r w : Fin nG → RatQ)
    (hpt : ParallelTrendsHold rc.panel (rc.effectiveMDelta muPost muPre)) :
    RatQ.eqv (expectedPi1PhiRC rc muPost muPre r w) (RatQ.mul rc.panel.p1 rc.panel.theta) :=
  RatQ.eqv_trans (cs9_rcs_reduces_to_panel_moment rc muPost muPre r w)
    (cs1_pt_true_outcome_dr rc.panel _ hpt)

/-- Corollary 5(i)b: RCS DR identification under `PT + TI` + true `p` (arbitrary outcome models). -/
theorem cs9_rcs_pt_true_propensity_dr {nG : Nat} (rc : RCSStratum nG)
    (muPostTilde muPreTilde mTrue : RatQ) (r w : Fin nG → RatQ)
    (hpt : ParallelTrendsHold rc.panel mTrue)
    (hr : TruePropensityRatio rc.panel r) (hw : AffineWeights w) :
    RatQ.eqv (expectedPi1PhiRC rc muPostTilde muPreTilde r w) (RatQ.mul rc.panel.p1 rc.panel.theta) :=
  RatQ.eqv_trans (cs9_rcs_reduces_to_panel_moment rc muPostTilde muPreTilde r w)
    (cs2_pt_true_propensity_dr rc.panel _ mTrue hpt hr hw)

/-- Corollary 5(ii): RCS DR identification under `SC + TI` + true `(p, w)` (arbitrary outcome models). -/
theorem cs9_rcs_sc_dr {nG : Nat} (rc : RCSStratum nG)
    (muPostTilde muPreTilde : RatQ) (r w : Fin nG → RatQ)
    (hsc : SyntheticControlHold rc.panel w) (hr : TruePropensityRatio rc.panel r) :
    RatQ.eqv (expectedPi1PhiRC rc muPostTilde muPreTilde r w) (RatQ.mul rc.panel.p1 rc.panel.theta) :=
  RatQ.eqv_trans (cs9_rcs_reduces_to_panel_moment rc muPostTilde muPreTilde r w)
    (cs3_sc_dr rc.panel _ hsc hr)

/-! ### Part B: Staggered Adoption Fixed-Donor Identification & Forbidden-Donor Trap (Corollary 9) -/

/-- Exact Staggered Forbidden-Donor Decomposition:
    For ANY cohort `sc`, true propensity ratios, and affine weights `sum w = 1`:
    `E[pi_g * phi^{g,e} | X]` with donor dynamic effects `tau_{g',Delta} = tau_{g',post} - tau_{g',pre}`
    equals the clean never-treated moment MINUS `p_g * sum_{g'} w_{g'} * tau_{g',Delta}`. -/
theorem cs9_staggered_forbidden_donor_exact_bias {nD : Nat} (sc : StaggeredCohort nD)
    (nu : NuisanceSpec nD)
    (hr : TruePropensityRatio sc.stratum nu.rRatio) (hw : AffineWeights nu.weights) :
    RatQ.eqv
      (RatQ.sub (expectedPiGPhiStaggered sc nu) (expectedPi1Phi sc.stratum nu))
      (RatQ.neg (RatQ.mul sc.stratum.p1
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g))))) := by
  have hrObs : TruePropensityRatio sc.observedStratum nu.rRatio := hr
  have h1 := cs4_exact_bias_decomposition sc.observedStratum nu hrObs hw
  have h2 := cs4_exact_bias_decomposition sc.stratum nu hr hw
  -- Subtract h2 from h1: (phi_obs - p1*theta) - (phi_clean - p1*theta) = phi_obs - phi_clean
  have hSubTheta : ∀ a b t : RatQ, RatQ.eqv (RatQ.sub (RatQ.sub a t) (RatQ.sub b t)) (RatQ.sub a b) := by
    intro a b t
    unfold RatQ.sub
    have q1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add a (RatQ.neg t)))
      (RatQ.eqv_trans (csRatNegAdd b (RatQ.neg t))
        (RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl (RatQ.neg b)) (csRatNegNeg t))
          (RatQ.add_comm_eqv (RatQ.neg b) t)))
    exact RatQ.eqv_trans q1 (RatQ.eqv_symm (csRatSubSplit a t b))
  have hDiffPhi : RatQ.eqv
      (RatQ.sub (expectedPiGPhiStaggered sc nu) (expectedPi1Phi sc.stratum nu))
      (RatQ.sub
        (RatQ.mul sc.stratum.p1
          (RatQ.sub sc.stratum.delta1Untreated
            (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.observedStratum.deltaDonor g)))))
        (RatQ.mul sc.stratum.p1
          (RatQ.sub sc.stratum.delta1Untreated
            (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.stratum.deltaDonor g)))))) :=
    RatQ.eqv_trans (RatQ.eqv_symm (hSubTheta _ _ _)) (csRatSubCongr h1 h2)
  -- Each donor's observed trend equals untreated trend + tauDelta
  have hObsDelta : ∀ g : Fin nD,
      RatQ.eqv (sc.observedStratum.deltaDonor g)
               (RatQ.add (sc.stratum.deltaDonor g) (sc.donorTauDelta g)) := by
    intro g
    unfold StaggeredCohort.observedStratum PanelStratum.deltaDonor StaggeredCohort.donorTauDelta
    unfold RatQ.sub
    have s1 := csRatAddCongr (RatQ.eqv_refl (RatQ.add (sc.stratum.muDonorPost g) (sc.donorTauPost g)))
      (csRatNegAdd (sc.stratum.muDonorPre g) (sc.donorTauPre g))
    exact RatQ.eqv_trans s1 (csRatAddSwap _ _ _ _)
  have hSumObs : RatQ.eqv
      (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.observedStratum.deltaDonor g)))
      (RatQ.add
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.stratum.deltaDonor g)))
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g)))) := by
    have p1 := csSumFinRatQ_congr (fun g =>
      RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (nu.weights g)) (hObsDelta g))
        (csRatMulAdd (nu.weights g) (sc.stratum.deltaDonor g) (sc.donorTauDelta g)))
    exact RatQ.eqv_trans p1 (csSumFinRatQ_add _ _)
  -- Simplify p1*(d1 - (S + T)) - p1*(d1 - S) = -p1*T
  have hSubCancel : ∀ d1 S T : RatQ,
      RatQ.eqv (RatQ.sub (RatQ.sub d1 (RatQ.add S T)) (RatQ.sub d1 S)) (RatQ.neg T) := by
    intro d1 S T
    have a1 := RatQ.eqv_symm (csRatSubSub d1 S T)
    have a2 := csRatSubCongr a1 (RatQ.eqv_refl (RatQ.sub d1 S))
    unfold RatQ.sub
    have a3 := csRatAddAssoc (RatQ.add d1 (RatQ.neg S)) (RatQ.neg T) (RatQ.neg (RatQ.add d1 (RatQ.neg S)))
    have a4 := csRatAddCongr (RatQ.eqv_refl (RatQ.add d1 (RatQ.neg S)))
      (RatQ.add_comm_eqv (RatQ.neg T) (RatQ.neg (RatQ.add d1 (RatQ.neg S))))
    have a5 := RatQ.eqv_symm (csRatAddAssoc (RatQ.add d1 (RatQ.neg S))
      (RatQ.neg (RatQ.add d1 (RatQ.neg S))) (RatQ.neg T))
    have a6 := csRatAddCongr (csRatSubSelf (RatQ.add d1 (RatQ.neg S))) (RatQ.eqv_refl (RatQ.neg T))
    exact RatQ.eqv_trans a2 (RatQ.eqv_trans a3 (RatQ.eqv_trans a4 (RatQ.eqv_trans a5
      (RatQ.eqv_trans a6 (csRatZeroAdd (RatQ.neg T))))))
  have hPull : RatQ.eqv
      (RatQ.sub
        (RatQ.mul sc.stratum.p1 (RatQ.sub sc.stratum.delta1Untreated
          (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.observedStratum.deltaDonor g)))))
        (RatQ.mul sc.stratum.p1 (RatQ.sub sc.stratum.delta1Untreated
          (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.stratum.deltaDonor g))))))
      (RatQ.neg (RatQ.mul sc.stratum.p1
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g))))) := by
    let Sobs := sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.observedStratum.deltaDonor g))
    let Scln := sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.stratum.deltaDonor g))
    let Stau := sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g))
    have s1 := RatQ.eqv_symm (csRatMulSub sc.stratum.p1
      (RatQ.sub sc.stratum.delta1Untreated Sobs)
      (RatQ.sub sc.stratum.delta1Untreated Scln))
    have s2 := csRatMulCongr (RatQ.eqv_refl sc.stratum.p1)
      (RatQ.eqv_trans
        (csRatSubCongr
          (csRatSubCongr (RatQ.eqv_refl sc.stratum.delta1Untreated) hSumObs)
          (RatQ.eqv_refl (RatQ.sub sc.stratum.delta1Untreated Scln)))
        (hSubCancel sc.stratum.delta1Untreated Scln Stau))
    exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) (csRatMulNegRight sc.stratum.p1 _)
  exact RatQ.eqv_trans hDiffPhi hPull

/-- Corollary 9 (Fixed untreated donor pool `D_{g, eBar}`):
    When `ValidFixedDonorPool sc` holds, every donor has zero treatment contamination,
    so `expectedPiGPhiStaggered` coincides identically with clean `expectedPi1Phi` and
    identifies `ATT(g, gamma(g) + e)` under either `PT-stg` or `SC-stg`. -/
theorem cs9_staggered_fixed_donor_dr {nD : Nat} (sc : StaggeredCohort nD) (nu : NuisanceSpec nD)
    (hpool : ValidFixedDonorPool sc)
    (hr : TruePropensityRatio sc.stratum nu.rRatio) (hw : AffineWeights nu.weights)
    (hId : ParallelTrendsHold sc.stratum nu.mDelta ∨
           (∃ mTrue : RatQ, ParallelTrendsHold sc.stratum mTrue) ∨
           SyntheticControlHold sc.stratum nu.weights) :
    RatQ.eqv (expectedPiGPhiStaggered sc nu) (RatQ.mul sc.stratum.p1 sc.stratum.theta) := by
  have hbias := cs9_staggered_forbidden_donor_exact_bias sc nu hr hw
  have hZeroTau : ∀ g : Fin nD, RatQ.eqv (sc.donorTauDelta g) RatQ.zero := by
    intro g
    have hg := hpool.2.2 g
    exact (csRatSubEqvZeroIff _ _).mpr (RatQ.eqv_trans hg.1 (RatQ.eqv_symm hg.2))
  have hSumZero : RatQ.eqv (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g))) RatQ.zero :=
    RatQ.eqv_trans (csSumFinRatQ_congr (fun g =>
      RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (nu.weights g)) (hZeroTau g))
        (csRatMulZero (nu.weights g))))
      csSumFinRatQ_zero
  have hDiffZero : RatQ.eqv (RatQ.sub (expectedPiGPhiStaggered sc nu) (expectedPi1Phi sc.stratum nu)) RatQ.zero :=
    RatQ.eqv_trans hbias (RatQ.eqv_trans (csRatNegCongr (RatQ.eqv_trans
      (csRatMulCongr (RatQ.eqv_refl sc.stratum.p1) hSumZero) (csRatMulZero sc.stratum.p1))) csRatNegZero)
  have hEqClean := (csRatSubEqvZeroIff _ _).mp hDiffZero
  cases hId with
  | inl hpt => exact RatQ.eqv_trans hEqClean (cs1_pt_true_outcome_dr sc.stratum nu hpt)
  | inr hrest =>
    cases hrest with
    | inl hptExist =>
      rcases hptExist with ⟨mTrue, hpt⟩
      exact RatQ.eqv_trans hEqClean (cs2_pt_true_propensity_dr sc.stratum nu mTrue hpt hr hw)
    | inr hsc =>
      exact RatQ.eqv_trans hEqClean (cs3_sc_dr sc.stratum nu hsc hr)

/-- Event-study aggregation `ES(e)`: weighted sum of unbiased cohort moments identifies `ES(e)`. -/
theorem cs9_event_study_aggregation {nC : Nat} (share phiMean att : Fin nC → RatQ)
    (hCohort : ∀ c : Fin nC, RatQ.eqv (phiMean c) (att c)) :
    RatQ.eqv
      (sumFinRatQ (fun c => RatQ.mul (share c) (phiMean c)))
      (sumFinRatQ (fun c => RatQ.mul (share c) (att c))) :=
  csSumFinRatQ_congr (fun c => csRatMulCongr (RatQ.eqv_refl (share c)) (hCohort c))

/-- Concrete CS-9 Forbidden-Donor Sign-Flip Witness:
    True `ATT = +1`. Including already-treated donor 0 (`w0 = 1/2`) whose dynamic treatment effect
    grew from `0` to `+3` (`tau_Delta = +3`) injects exact bias `-3/2`, flipping estimated ATT
    from `+1` to `-1/2`, while clean fixed-donor pool `D_{g, eBar}` recovers `+1` exactly. -/
theorem cs9_forbidden_donor_sign_flip_witness :
    let cleanEst := evalStaggeredPhiContam (RatQ.ofInt 4) RatQ.one RatQ.zero
                      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
                      [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
    let contamEst := evalStaggeredPhiContam (RatQ.ofInt 4) RatQ.one RatQ.zero
                      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
                      [RatQ.ofInt 3, RatQ.zero] [RatQ.zero, RatQ.zero]
    let exactBias := evalForbiddenDonorBias [mkRatQ 1 2, mkRatQ 1 2] [RatQ.ofInt 3, RatQ.zero] [RatQ.zero, RatQ.zero]
    RatQ.eqv cleanEst RatQ.one ∧
    RatQ.eqv exactBias (mkRatQ (-3) 2) ∧
    RatQ.eqv contamEst (mkRatQ (-1) 2) ∧
    RatQ.lt contamEst RatQ.zero ∧
    RatQ.lt RatQ.zero cleanEst := by
  decide

end CausalSynthCert.RCSAndStaggered
