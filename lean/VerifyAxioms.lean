/-
  VerifyAxioms — Exhaustive Pure-Init Axiom Audit Across All 122 Project-Owned Public Theorems
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Every theorem depends strictly on `<= {propext}` (15 zero-axiom `[]`, 107 `[propext]`).
-/
import CausalSynthCert

/-! ### CausalSynthCert.Compositional (6 theorems: 2 `[]`, 4 `[propext]`) -/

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

/-! ### CausalSynthCert.DoublyRobustID (15 theorems: 3 `[]`, 12 `[propext]`) -/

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

/-! ### CausalSynthCert.NeymanAsymmetry (12 theorems: 2 `[]`, 10 `[propext]`) -/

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

/-! ### CausalSynthCert.GramAndSDiD (8 theorems: 2 `[]`, 6 `[propext]`) -/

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

/-! ### CausalSynthCert.RCSAndStaggered (8 theorems: 1 `[]`, 7 `[propext]`) -/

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

/-! ### CausalSynthCert.MultiplierBootstrap (8 theorems: 2 `[]`, 6 `[propext]`) -/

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

/-! ### CausalSynthCert.RatQBridge (65 theorems: 3 `[]`, 62 `[propext]`) -/

/-- info: 'CausalSynthCert.RatQBridge.csIntAddSwap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntAddSwap

/-- info: 'CausalSynthCert.RatQBridge.csIntSubSub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntSubSub

/-- info: 'CausalSynthCert.RatQBridge.csIntAddSubCancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntAddSubCancel

/-- info: 'CausalSynthCert.RatQBridge.csIntSubAddCancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntSubAddCancel

/-- info: 'CausalSynthCert.RatQBridge.csIntNegMulRight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntNegMulRight

/-- info: 'CausalSynthCert.RatQBridge.csIntNegMulLeft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csIntNegMulLeft

/-- info: 'CausalSynthCert.RatQBridge.csRatEqvOfEq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatEqvOfEq

/-- info: 'CausalSynthCert.RatQBridge.csRatAddCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatNegCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNegCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatSubCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatMulCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatSqCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSqCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatAddZero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddZero

/-- info: 'CausalSynthCert.RatQBridge.csRatZeroAdd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatZeroAdd

/-- info: 'CausalSynthCert.RatQBridge.csRatNegZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNegZero

/-- info: 'CausalSynthCert.RatQBridge.csRatNegNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNegNeg

/-- info: 'CausalSynthCert.RatQBridge.csRatNegAdd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNegAdd

/-- info: 'CausalSynthCert.RatQBridge.csRatSubZero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubZero

/-- info: 'CausalSynthCert.RatQBridge.csRatZeroSub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatZeroSub

/-- info: 'CausalSynthCert.RatQBridge.csRatMulOne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulOne

/-- info: 'CausalSynthCert.RatQBridge.csRatOneMul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatOneMul

/-- info: 'CausalSynthCert.RatQBridge.csRatMulZero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulZero

/-- info: 'CausalSynthCert.RatQBridge.csRatZeroMul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatZeroMul

/-- info: 'CausalSynthCert.RatQBridge.csRatAddAssoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddAssoc

/-- info: 'CausalSynthCert.RatQBridge.csRatAddLeftComm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddLeftComm

/-- info: 'CausalSynthCert.RatQBridge.csRatAddSwap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddSwap

/-- info: 'CausalSynthCert.RatQBridge.csRatMulAssoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulAssoc

/-- info: 'CausalSynthCert.RatQBridge.csRatMulLeftComm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulLeftComm

/-- info: 'CausalSynthCert.RatQBridge.csRatMulAdd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulAdd

/-- info: 'CausalSynthCert.RatQBridge.csRatAddMul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddMul

/-- info: 'CausalSynthCert.RatQBridge.csRatMulNegRight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulNegRight

/-- info: 'CausalSynthCert.RatQBridge.csRatMulNegLeft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulNegLeft

/-- info: 'CausalSynthCert.RatQBridge.csRatMulSub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulSub

/-- info: 'CausalSynthCert.RatQBridge.csRatSubMul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubMul

/-- info: 'CausalSynthCert.RatQBridge.csRatSubSelf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubSelf

/-- info: 'CausalSynthCert.RatQBridge.csRatAddSubCancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddSubCancel

/-- info: 'CausalSynthCert.RatQBridge.csRatSubAddCancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubAddCancel

/-- info: 'CausalSynthCert.RatQBridge.csRatSubSplit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubSplit

/-- info: 'CausalSynthCert.RatQBridge.csRatSubSub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubSub

/-- info: 'CausalSynthCert.RatQBridge.csRatSubEqvZeroIff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSubEqvZeroIff

/-- info: 'CausalSynthCert.RatQBridge.csRatLtIrrefl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatLtIrrefl

/-- info: 'CausalSynthCert.RatQBridge.csRatLtAsymm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatLtAsymm

/-- info: 'CausalSynthCert.RatQBridge.csRatLeOfLt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatLeOfLt

/-- info: 'CausalSynthCert.RatQBridge.csRatNotLtOfLe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNotLtOfLe

/-- info: 'CausalSynthCert.RatQBridge.csRatNeEqvOfLt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatNeEqvOfLt

/-- info: 'CausalSynthCert.RatQBridge.csRatLeCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatLeCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatLtCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatLtCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatAddLtAddLeft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddLtAddLeft

/-- info: 'CausalSynthCert.RatQBridge.csRatAddLtAddLe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatAddLtAddLe

/-- info: 'CausalSynthCert.RatQBridge.csRatMulPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulPos

/-- info: 'CausalSynthCert.RatQBridge.csRatMulEqvZeroCancelLeft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulEqvZeroCancelLeft

/-- info: 'CausalSynthCert.RatQBridge.csRatSqPosOfNeZero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatSqPosOfNeZero

/-- info: 'CausalSynthCert.RatQBridge.csRatDivPosMulEqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatDivPosMulEqv

/-- info: 'CausalSynthCert.RatQBridge.csRatMulDivPosCancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulDivPosCancel

/-- info: 'CausalSynthCert.RatQBridge.csRatDivPosCongr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatDivPosCongr

/-- info: 'CausalSynthCert.RatQBridge.csRatDivPosSelf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatDivPosSelf

/-- info: 'CausalSynthCert.RatQBridge.csRatMulCancelRightPos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csRatMulCancelRightPos

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_congr

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_zero

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_add

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_neg

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_sub

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_mul_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_mul_left

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_mul_right

/-- info: 'CausalSynthCert.RatQBridge.csSumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms CausalSynthCert.RatQBridge.csSumFinRatQ_le_sum
