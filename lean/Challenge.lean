/-
  Challenge — Palomar Mirror of Headline 5-Pillar Theorems (CS-1..CS-10) & Diagnostic Gate
  Contains 26 anonymous headline `example` restatements and 57 `#guard_msgs (whitespace := lax) in #print axioms`
  axiom-ceiling pins confirming every domain theorem stays strictly <= {propext}
  (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson
open CausalSynthCert
open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID
open CausalSynthCert.NeymanAsymmetry
open CausalSynthCert.GramAndSDiD
open CausalSynthCert.RCSAndStaggered
open CausalSynthCert.MultiplierBootstrap
open CausalSynthCert.Compositional

/-! ### Pillar 1 (`CS-1..CS-4`): Doubly Robust Identification, Exact Bias & Non-Nestedness -/

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hpt : ParallelTrendsHold s nu.mDelta) :
    IdentifiesATT s nu :=
  cs1_pt_true_outcome_dr s nu hpt

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (mTrue : RatQ) (hpt : ParallelTrendsHold s mTrue)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    IdentifiesATT s nu :=
  cs2_pt_true_propensity_dr s nu mTrue hpt hr hw

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hsc : SyntheticControlHold s nu.weights) (hr : TruePropensityRatio s nu.rRatio) :
    IdentifiesATT s nu :=
  cs3_sc_dr s nu hsc hr

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    RatQ.eqv
      (RatQ.sub (expectedPi1Phi s nu) (RatQ.mul s.p1 s.theta))
      (RatQ.mul s.p1
        (RatQ.sub s.delta1Untreated
          (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (s.deltaDonor g))))) :=
  cs4_exact_bias_decomposition s nu hr hw

example :
    ParallelTrendsHold ptOnlyStratum RatQ.one ∧
    ∀ w : Fin 2 → RatQ, AffineWeights w → ¬ SyntheticControlHold ptOnlyStratum w :=
  cs4_non_nested_pt_without_sc

example :
    SyntheticControlHold scOnlyStratum halfWeights ∧
    ∀ mDelta : RatQ, ¬ ParallelTrendsHold scOnlyStratum mDelta :=
  cs4_non_nested_sc_without_pt

/-! ### Pillar 2 (`CS-5..CS-6`): PT 3-Way Gateaux Neyman Orthogonality vs. SC Asymmetry -/

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hpt : ParallelTrendsHold s nu.mDelta)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) :
    ThreeWayNeymanOrthogonal s nu :=
  cs5_pt_three_way_neyman_orthogonality s nu hpt hr hw

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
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
      (RatQ.add (RatQ.add (gateauxDerivM s nu dm) (gateauxDerivR s nu dr)) secondOrder) :=
  cs5_simultaneous_rm_exact_expansion s nu dm dr

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (hr : TruePropensityRatio s nu.rRatio) (hw : AffineWeights nu.weights) (dm : RatQ) :
    RatQ.eqv (gateauxDerivM s nu dm) RatQ.zero :=
  cs6_gateaux_m_always_zero s nu hr hw dm

example (s : PanelStratum 2) (nu : NuisanceSpec 2)
    (hp1 : RatQ.lt RatQ.zero s.p1) (hr : TruePropensityRatio s nu.rRatio)
    (hw : AffineWeights nu.weights)
    (hneq : ¬ RatQ.eqv (s.vDelta nu.mDelta ⟨0, by decide⟩) (s.vDelta nu.mDelta ⟨1, by decide⟩)) :
    ¬ ThreeWayNeymanOrthogonal s nu :=
  cs6_sc_breaks_neyman_orthogonality_when_vdelta_differs s nu hp1 hr hw hneq

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) (dw : Fin nG → RatQ) :
    let nuPert : NuisanceSpec nG :=
      { mDelta := nu.mDelta, rRatio := nu.rRatio, weights := fun g => RatQ.add (nu.weights g) (dw g) }
    RatQ.eqv (RatQ.sub (expectedPi1Phi s nuPert) (expectedPi1Phi s nu)) (gateauxDerivW s nu dw) :=
  cs5_gateaux_w_exact_perturbation s nu dw

example {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) (g0 : Fin nG)
    (hNonZero : ¬ RatQ.eqv (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0))) RatQ.zero) :
    let dr : Fin nG → RatQ := fun g => if g = g0 then RatQ.one else RatQ.zero
    RatQ.eqv (gateauxDerivR s nu dr)
      (RatQ.neg (RatQ.mul (nu.weights g0) (RatQ.mul (s.pDonor g0) (s.vDelta nu.mDelta g0)))) ∧
    ¬ RatQ.eqv (gateauxDerivR s nu dr) RatQ.zero :=
  cs6_gateaux_r_indicator_nonzero s nu g0 hNonZero

/-! ### Pillar 3 (`CS-7..CS-8`): Gram Normal-Equation Recovery & SDiD Reduction -/

example {Tpre : Nat} (colD m1 : Fin Tpre → RatQ) (w2 : RatQ)
    (hsc : ∀ t : Fin Tpre, RatQ.eqv (m1 t) (RatQ.mul w2 (colD t)))
    (hGramPos : RatQ.lt RatQ.zero (sumFinRatQ (fun t => RatQ.sq (colD t)))) :
    RatQ.eqv
      (RatQ.divPos (sumFinRatQ (fun t => RatQ.mul (colD t) (m1 t)))
                   (sumFinRatQ (fun t => RatQ.sq (colD t))) hGramPos)
      w2 :=
  cs7_gram_1d_exact_recovery colD m1 w2 hsc hGramPos

example {Tpre : Nat} (c1 c2 m1 : Fin Tpre → RatQ) (w2 w3 : RatQ)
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
    RatQ.eqv (RatQ.add w2Hat (RatQ.add w3Hat (RatQ.sub RatQ.one (RatQ.add w2Hat w3Hat)))) RatQ.one :=
  cs7_gram_2x2_exact_recovery c1 c2 m1 w2 w3 hsc hDetPos

example {Tpre : Nat} (c1 c2 : Fin Tpre → Int) :
    0 ≤ normSqInt c1 * normSqInt c2 - dotInt c1 c2 * dotInt c1 c2 :=
  cs7_gram_det_nonneg_int c1 c2

example {nG Tpre : Nat}
    (y1Post mDelta : RatQ) (y1Pre : Fin (Tpre + 1) → RatQ)
    (yDPost : Fin nG → RatQ) (yDPre : Fin nG → Fin (Tpre + 1) → RatQ)
    (w : Fin nG → RatQ) (alpha : Fin (Tpre + 1) → RatQ)
    (hw : AffineWeights w)
    (hZero : ∀ t : Fin Tpre, RatQ.eqv (alpha ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) RatQ.zero)
    (hLast : RatQ.eqv (alpha ⟨Tpre, Nat.lt_succ_self Tpre⟩) RatQ.one) :
    let lastIdx : Fin (Tpre + 1) := ⟨Tpre, Nat.lt_succ_self Tpre⟩
    RatQ.eqv
      (sdidGeneral y1Post y1Pre yDPost yDPre w alpha)
      (didSCGeneral y1Post (y1Pre lastIdx) mDelta yDPost (fun g => yDPre g lastIdx) w) :=
  cs8_sdid_reduces_to_did_sc y1Post mDelta y1Pre yDPost yDPre w alpha hw hZero hLast

/-! ### Pillar 4 (`CS-9`): RCS `phi_rc` & Staggered Fixed-Donor DR ID + Forbidden-Donor Trap -/

example {nG : Nat} (rc : RCSStratum nG) (muPostTilde muPreTilde : RatQ) (r w : Fin nG → RatQ)
    (hsc : SyntheticControlHold rc.panel w) (hr : TruePropensityRatio rc.panel r) :
    RatQ.eqv (expectedPi1PhiRC rc muPostTilde muPreTilde r w) (RatQ.mul rc.panel.p1 rc.panel.theta) :=
  cs9_rcs_sc_dr rc muPostTilde muPreTilde r w hsc hr

example {nD : Nat} (sc : StaggeredCohort nD) (nu : NuisanceSpec nD)
    (hr : TruePropensityRatio sc.stratum nu.rRatio) (hw : AffineWeights nu.weights) :
    RatQ.eqv
      (RatQ.sub (expectedPiGPhiStaggered sc nu) (expectedPi1Phi sc.stratum nu))
      (RatQ.neg (RatQ.mul sc.stratum.p1
        (sumFinRatQ (fun g => RatQ.mul (nu.weights g) (sc.donorTauDelta g))))) :=
  cs9_staggered_forbidden_donor_exact_bias sc nu hr hw

example {nD : Nat} (sc : StaggeredCohort nD) (nu : NuisanceSpec nD)
    (hpool : ValidFixedDonorPool sc)
    (hr : TruePropensityRatio sc.stratum nu.rRatio) (hw : AffineWeights nu.weights)
    (hId : ParallelTrendsHold sc.stratum nu.mDelta ∨
           (∃ mTrue : RatQ, ParallelTrendsHold sc.stratum mTrue) ∨
           SyntheticControlHold sc.stratum nu.weights) :
    RatQ.eqv (expectedPiGPhiStaggered sc nu) (RatQ.mul sc.stratum.p1 sc.stratum.theta) :=
  cs9_staggered_fixed_donor_dr sc nu hpool hr hw hId

example {nC : Nat} (share phiMean att : Fin nC → RatQ)
    (hCohort : ∀ c : Fin nC, RatQ.eqv (phiMean c) (att c)) :
    RatQ.eqv
      (sumFinRatQ (fun c => RatQ.mul (share c) (phiMean c)))
      (sumFinRatQ (fun c => RatQ.mul (share c) (att c))) :=
  cs9_event_study_aggregation share phiMean att hCohort

/-! ### Pillar 5 (`CS-10`) & Compositional Gate: Multiplier Bootstrap & Diagnostics -/

example {k : Nat} (d : MultiplierDist k) (psi : RatQ) (hbw : AssumpBWMoments d) :
    RatQ.eqv (d.condBootVar psi) (RatQ.sq psi) :=
  cs10_assump_bw_variance_invariance d psi hbw

example {k : Nat} (d : MultiplierDist k) (psi : RatQ)
    (hBadVar : ¬ RatQ.eqv d.varAroundOne RatQ.one) (hPsiNe : ¬ RatQ.eqv psi RatQ.zero) :
    ¬ RatQ.eqv (d.condBootVar psi) (RatQ.sq psi) :=
  cs10_non_unit_multiplier_distorts_variance d psi hBadVar hPsiNe

example (vPT vAdj covPTAdj : RatQ)
    (hAdjPos : RatQ.lt RatQ.zero vAdj) (hCovNonneg : RatQ.le RatQ.zero covPTAdj) :
    RatQ.lt vPT (RatQ.add vPT (RatQ.add vAdj (RatQ.mul (RatQ.ofInt 2) covPTAdj))) :=
  cs10_sc_fixed_nuisance_strict_shortfall vPT vAdj covPTAdj hAdjPos hCovNonneg

example (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = true ↔
    DiagnosticGateSpec nLoc kappa kappaMax minP pFloor :=
  diagnosticGate_iff_spec nLoc kappa kappaMax minP pFloor

example (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) (hSmall : nLoc < 21) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = false :=
  diagnosticGate_reject_small_nloc nLoc kappa kappaMax minP pFloor hSmall

example (cs : List Char) : noRawCrLfChars (escapeJsonChars cs) = true :=
  causalsynthcert_wire_json_lf_hygiene cs

/-! ### 57 Palomar `#guard_msgs` Axiom Pins (1:1 with `comparator.json`) -/

/-- info: 'CausalSynthCert.DoublyRobustID.sumFinRatQ_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.sumFinRatQ_two

/-- info: 'CausalSynthCert.DoublyRobustID.trueRatios_satisfy_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.trueRatios_satisfy_spec

/-- info: 'CausalSynthCert.DoublyRobustID.delta1Obs_eqv_theta_add_delta1Untreated' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.delta1Obs_eqv_theta_add_delta1Untreated

/-- info: 'CausalSynthCert.DoublyRobustID.donor_sum_under_true_propensity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.donor_sum_under_true_propensity

/-- info: 'CausalSynthCert.DoublyRobustID.affine_weighted_diff_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.affine_weighted_diff_sum

/-- info: 'CausalSynthCert.DoublyRobustID.cs1_pt_true_outcome_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs1_pt_true_outcome_dr

/-- info: 'CausalSynthCert.DoublyRobustID.cs4_exact_bias_decomposition' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs4_exact_bias_decomposition

/-- info: 'CausalSynthCert.DoublyRobustID.cs2_pt_true_propensity_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs2_pt_true_propensity_dr

/-- info: 'CausalSynthCert.DoublyRobustID.cs3_sc_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs3_sc_dr

/-- info: 'CausalSynthCert.DoublyRobustID.cs3_did_forecast_contrast_vanishes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs3_did_forecast_contrast_vanishes

/-- info: 'CausalSynthCert.DoublyRobustID.cs4_non_nested_pt_without_sc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs4_non_nested_pt_without_sc

/-- info: 'CausalSynthCert.DoublyRobustID.cs4_non_nested_sc_without_pt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs4_non_nested_sc_without_pt

/-- info: 'CausalSynthCert.DoublyRobustID.cs1_pt_violation_nonzero_bias_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs1_pt_violation_nonzero_bias_witness

/-- info: 'CausalSynthCert.DoublyRobustID.cs2_non_affine_weights_bias_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs2_non_affine_weights_bias_witness

/-- info: 'CausalSynthCert.DoublyRobustID.cs3_wrong_weights_under_sc_bias_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.DoublyRobustID.cs3_wrong_weights_under_sc_bias_witness

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_gateaux_m_always_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_gateaux_m_always_zero

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_gateaux_w_linear_in_vdelta' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_gateaux_w_linear_in_vdelta

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_gateaux_w_tangent_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_gateaux_w_tangent_form

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs5_pt_three_way_neyman_orthogonality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs5_pt_three_way_neyman_orthogonality

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs5_simultaneous_rm_exact_expansion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs5_simultaneous_rm_exact_expansion

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs5_eq7_weighted_if_variance_two_donors' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs5_eq7_weighted_if_variance_two_donors

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_two_donor_sc_asymmetry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_two_donor_sc_asymmetry

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_sc_breaks_neyman_orthogonality_when_vdelta_differs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_sc_breaks_neyman_orthogonality_when_vdelta_differs

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_concrete_sc_only_asymmetry_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_concrete_sc_only_asymmetry_witness

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs5_second_order_rm_nonzero_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs5_second_order_rm_nonzero_witness

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs5_gateaux_w_exact_perturbation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs5_gateaux_w_exact_perturbation

/-- info: 'CausalSynthCert.NeymanAsymmetry.cs6_gateaux_r_indicator_nonzero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.NeymanAsymmetry.cs6_gateaux_r_indicator_nonzero

/-- info: 'CausalSynthCert.GramAndSDiD.cs7_gram_1d_exact_recovery' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs7_gram_1d_exact_recovery

/-- info: 'CausalSynthCert.GramAndSDiD.cs7_gram_1d_uniqueness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs7_gram_1d_uniqueness

/-- info: 'CausalSynthCert.GramAndSDiD.cs7_gram_2x2_exact_recovery' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs7_gram_2x2_exact_recovery

/-- info: 'CausalSynthCert.GramAndSDiD.cs7_gram_det_nonneg_int' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs7_gram_det_nonneg_int

/-- info: 'CausalSynthCert.GramAndSDiD.cs7_rank_deficient_non_uniqueness_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs7_rank_deficient_non_uniqueness_witness

/-- info: 'CausalSynthCert.GramAndSDiD.sumFinRatQ_last_indicator' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.sumFinRatQ_last_indicator

/-- info: 'CausalSynthCert.GramAndSDiD.cs8_sdid_reduces_to_did_sc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs8_sdid_reduces_to_did_sc

/-- info: 'CausalSynthCert.GramAndSDiD.cs8_uniform_alpha_diverges_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.GramAndSDiD.cs8_uniform_alpha_diverges_witness

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_rcs_reduces_to_panel_moment' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_rcs_reduces_to_panel_moment

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_rcs_pt_true_outcome_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_rcs_pt_true_outcome_dr

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_rcs_pt_true_propensity_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_rcs_pt_true_propensity_dr

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_rcs_sc_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_rcs_sc_dr

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_staggered_forbidden_donor_exact_bias' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_staggered_forbidden_donor_exact_bias

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_staggered_fixed_donor_dr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_staggered_fixed_donor_dr

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_event_study_aggregation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_event_study_aggregation

/-- info: 'CausalSynthCert.RCSAndStaggered.cs9_forbidden_donor_sign_flip_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RCSAndStaggered.cs9_forbidden_donor_sign_flip_witness

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_multiplier_cond_var_factorization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_multiplier_cond_var_factorization

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_assump_bw_variance_invariance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_assump_bw_variance_invariance

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_non_unit_multiplier_distorts_variance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_non_unit_multiplier_distorts_variance

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_two_point_bw_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_two_point_bw_witness

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_finite_sample_variance_expansion' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_finite_sample_variance_expansion

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_sc_fixed_nuisance_strict_shortfall' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_sc_fixed_nuisance_strict_shortfall

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_sc_reduces_to_pt_when_adj_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_sc_reduces_to_pt_when_adj_zero

/-- info: 'CausalSynthCert.MultiplierBootstrap.cs10_concrete_bootstrap_and_shortfall_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.MultiplierBootstrap.cs10_concrete_bootstrap_and_shortfall_witness

/-- info: 'CausalSynthCert.Compositional.diagnosticGate_iff_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.diagnosticGate_iff_spec

/-- info: 'CausalSynthCert.Compositional.diagnosticGate_reject_small_nloc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.diagnosticGate_reject_small_nloc

/-- info: 'CausalSynthCert.Compositional.diagnosticGate_reject_high_kappa' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.diagnosticGate_reject_high_kappa

/-- info: 'CausalSynthCert.Compositional.diagnosticGate_reject_low_propensity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.diagnosticGate_reject_low_propensity

/-- info: 'CausalSynthCert.Compositional.causalsynthcert_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.causalsynthcert_five_pillar_crown

/-- info: 'CausalSynthCert.Compositional.causalsynthcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.Compositional.causalsynthcert_wire_json_lf_hygiene
