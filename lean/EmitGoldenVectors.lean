/-
  EmitGoldenVectors — Deterministic Lean-to-Python Golden Vector Generator (132 Exact `RatQ` Vectors)
  Consumes vendored `ConstellationCore.WireJson` (`jObj`, `jField`, `jArr`, `jStr`, `jInt`, `jNat`, `jBool`)
  and evaluates the verified Tier-2 executable models directly across all 5 pillars (CS-1..CS-10).
  Pure-Init Lean 4.37.0 (0 Mathlib, single trailing LF, honors `--stdout` deterministically).
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open CausalSynthCert.Spec

/-! ### 1. Pillar 1 (`CS-1..CS-4`): Doubly Robust Identification & Exact Bias (28 vectors) -/

private def p1DrVec (id : String)
    (p1 mu1Post1 mu1Post0 mu1Pre mDelta : RatQ)
    (pDonors rRatios ws muDPost muDPre : List RatQ) : String :=
  let ephi := evalExpectedPi1PhiList p1 mu1Post1 mu1Pre mDelta pDonors rRatios ws muDPost muDPre
  let theta := RatQ.sub mu1Post1 mu1Post0
  let p1Theta := RatQ.mul p1 theta
  let diff := RatQ.sub ephi p1Theta
  let exactBias := evalExactBiasList mu1Post0 mu1Pre ws muDPost muDPre
  let affineOk := checkAffineWeightsList ws
  let unbiased := RatQ.beqRat ephi p1Theta
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P1_dr_id_bias")
    , jField "p1" (jRatQ p1)
    , jField "mu1_post1" (jRatQ mu1Post1)
    , jField "mu1_post0" (jRatQ mu1Post0)
    , jField "mu1_pre" (jRatQ mu1Pre)
    , jField "m_delta" (jRatQ mDelta)
    , jField "p_donors" (jRatQList pDonors)
    , jField "r_ratios" (jRatQList rRatios)
    , jField "ws" (jRatQList ws)
    , jField "mu_d_post" (jRatQList muDPost)
    , jField "mu_d_pre" (jRatQList muDPre)
    , jField "expected_pi1_phi" (jRatQ ephi)
    , jField "theta" (jRatQ theta)
    , jField "p1_theta" (jRatQ p1Theta)
    , jField "scaled_bias" (jRatQ diff)
    , jField "exact_bias_formula" (jRatQ exactBias)
    , jField "affine_weights" (jBool affineOk)
    , jField "unbiased" (jBool unbiased)
    ]

private def p1Vectors : List String :=
  [ -- CS-1: PT + true m_delta, arbitrary r and w
    p1DrVec "p1_01_cs1_pt_arb_r" (mkRatQ 1 3) (RatQ.ofInt 5) (RatQ.ofInt 3) (RatQ.ofInt 2) RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 7 2, mkRatQ 1 5] [mkRatQ 1 4, mkRatQ 3 4]
      [RatQ.ofInt 1, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 5]
  , p1DrVec "p1_02_cs1_pt_nonaffine" (mkRatQ 1 4) (RatQ.ofInt 10) (RatQ.ofInt 7) (RatQ.ofInt 5) (RatQ.ofInt 2)
      [mkRatQ 1 4, mkRatQ 1 2] [RatQ.ofInt 3, mkRatQ 1 3] [RatQ.ofInt 2, RatQ.ofInt 5]
      [RatQ.ofInt 4, RatQ.ofInt 9] [RatQ.ofInt 2, RatQ.ofInt 7]
  , p1DrVec "p1_03_cs1_pt_3donors" (mkRatQ 1 5) (mkRatQ 9 2) (mkRatQ 5 2) (mkRatQ 3 2) RatQ.one
      [mkRatQ 1 5, mkRatQ 3 10, mkRatQ 3 10] [mkRatQ 2 3, mkRatQ 5 4, mkRatQ 9 7] [mkRatQ 1 3, mkRatQ 1 3, mkRatQ 1 3]
      [RatQ.ofInt 2, RatQ.ofInt 5, RatQ.ofInt 8] [RatQ.one, RatQ.ofInt 4, RatQ.ofInt 7]
  , p1DrVec "p1_04_cs1_pt_neg_att" (mkRatQ 2 5) (RatQ.ofInt 1) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 2)
      [mkRatQ 3 10, mkRatQ 3 10] [mkRatQ 4 1, mkRatQ 1 4] [mkRatQ 3 5, mkRatQ 2 5]
      [RatQ.ofInt 3, RatQ.ofInt 12] [RatQ.one, RatQ.ofInt 10]
  , p1DrVec "p1_05_cs1_pt_neg_trend" (mkRatQ 1 2) (RatQ.ofInt 3) (RatQ.ofInt 1) (RatQ.ofInt 4) (RatQ.ofInt (-3))
      [mkRatQ 1 4, mkRatQ 1 4] [mkRatQ 11 3, mkRatQ 2 9] [mkRatQ 7 10, mkRatQ 3 10]
      [RatQ.ofInt 2, RatQ.ofInt (-1)] [RatQ.ofInt 5, RatQ.ofInt 2]
  , p1DrVec "p1_06_cs1_pt_only_model" (mkRatQ 1 3) (RatQ.ofInt 13) (RatQ.ofInt 11) (RatQ.ofInt 10) RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 5 2, mkRatQ 3 7] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
  , p1DrVec "p1_07_cs1_pt_violated_bias" (mkRatQ 1 3) (RatQ.ofInt 4) (RatQ.ofInt 2) RatQ.zero RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
  -- CS-2: PT + true propensity ratios, arbitrary m_tilde and affine w
  , p1DrVec "p1_08_cs2_pt_true_p" (mkRatQ 1 4) (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 1) (RatQ.ofInt 99)
      [mkRatQ 1 2, mkRatQ 1 4] [mkRatQ 1 2, RatQ.one] [mkRatQ 1 5, mkRatQ 4 5]
      [RatQ.ofInt 5, RatQ.ofInt 10] [RatQ.ofInt 2, RatQ.ofInt 7]
  , p1DrVec "p1_09_cs2_pt_neg_w" (mkRatQ 1 3) (RatQ.ofInt 8) (RatQ.ofInt 5) (RatQ.ofInt 4) (RatQ.ofInt (-17))
      [mkRatQ 1 6, mkRatQ 1 2] [RatQ.ofInt 2, mkRatQ 2 3] [mkRatQ 3 2, mkRatQ (-1) 2]
      [RatQ.ofInt 3, RatQ.ofInt 6] [RatQ.ofInt 2, RatQ.ofInt 5]
  , p1DrVec "p1_10_cs2_pt_3donors" (mkRatQ 1 6) (mkRatQ 11 2) (mkRatQ 7 2) (mkRatQ 1 2) (mkRatQ 13 4)
      [mkRatQ 1 3, mkRatQ 1 4, mkRatQ 1 4] [mkRatQ 1 2, mkRatQ 2 3, mkRatQ 2 3] [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4]
      [RatQ.ofInt 4, RatQ.ofInt 6, RatQ.ofInt 9] [RatQ.one, RatQ.ofInt 3, RatQ.ofInt 6]
  , p1DrVec "p1_11_cs2_pt_zero_m" (mkRatQ 2 7) (RatQ.ofInt 7) (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.zero
      [mkRatQ 3 7, mkRatQ 2 7] [mkRatQ 2 3, RatQ.one] [mkRatQ 1 3, mkRatQ 2 3]
      [RatQ.ofInt 8, RatQ.ofInt 2] [RatQ.ofInt 6, RatQ.zero]
  , p1DrVec "p1_12_cs2_non_affine_bias" (mkRatQ 1 3) (RatQ.ofInt 3) RatQ.one RatQ.zero (RatQ.ofInt 5)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
  , p1DrVec "p1_13_cs2_zero_weights_bias" (mkRatQ 1 3) (RatQ.ofInt 4) (RatQ.ofInt 2) RatQ.zero (RatQ.ofInt 3)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
      [RatQ.ofInt 2, RatQ.ofInt 2] [RatQ.zero, RatQ.zero]
  -- CS-3: SC + true (p, w), arbitrary m_tilde even when PT fails
  , p1DrVec "p1_14_cs3_sc_only_m0" (mkRatQ 1 3) (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p1DrVec "p1_15_cs3_sc_only_m42" (mkRatQ 1 3) (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 42)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p1DrVec "p1_16_cs3_sc_uneq_p" (mkRatQ 1 5) (mkRatQ 19 4) (mkRatQ 11 4) (mkRatQ 7 4) (mkRatQ (-7) 3)
      [mkRatQ 2 5, mkRatQ 2 5] [mkRatQ 1 2, mkRatQ 1 2] [mkRatQ 1 4, mkRatQ 3 4]
      [RatQ.ofInt 5, RatQ.ofInt 2] [RatQ.one, RatQ.ofInt 2]
  , p1DrVec "p1_17_cs3_sc_3donors" (mkRatQ 1 4) (mkRatQ 9 2) (mkRatQ 5 2) (mkRatQ 3 2) (RatQ.ofInt 11)
      [mkRatQ 1 4, mkRatQ 1 4, mkRatQ 1 4] [RatQ.one, RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4]
      [RatQ.ofInt 2, RatQ.ofInt 6, RatQ.zero] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 2]
  , p1DrVec "p1_18_cs3_sc_extrap_w" (mkRatQ 1 2) (RatQ.ofInt 10) (RatQ.ofInt 7) (RatQ.ofInt 2) (mkRatQ 5 2)
      [mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 2] [mkRatQ 3 2, mkRatQ (-1) 2]
      [RatQ.ofInt 5, RatQ.one] [RatQ.ofInt 2, RatQ.ofInt 2]
  , p1DrVec "p1_19_cs3_wrong_w_bias" (mkRatQ 1 3) (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, RatQ.zero]
      [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p1DrVec "p1_20_cs3_wrong_r_bias" (mkRatQ 1 3) (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.ofInt 2, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  -- CS-4: Both PT & SC + exact misspecification bias checks
  , p1DrVec "p1_21_cs4_both_pt_sc" (mkRatQ 1 3) (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.ofInt 3, RatQ.ofInt 5] [RatQ.one, RatQ.ofInt 3]
  , p1DrVec "p1_22_cs4_double_misspec_pos" (mkRatQ 1 4) (RatQ.ofInt 8) (RatQ.ofInt 6) RatQ.one (RatQ.ofInt 10)
      [mkRatQ 1 2, mkRatQ 1 4] [mkRatQ 1 2, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.ofInt 2, RatQ.ofInt 4] [RatQ.one, RatQ.ofInt 2]
  , p1DrVec "p1_23_cs4_double_misspec_neg" (mkRatQ 2 5) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 2) (RatQ.ofInt (-5))
      [mkRatQ 3 10, mkRatQ 3 10] [mkRatQ 4 3, mkRatQ 4 3] [mkRatQ 1 3, mkRatQ 2 3]
      [RatQ.ofInt 5, RatQ.ofInt 7] [RatQ.one, RatQ.ofInt 4]
  , p1DrVec "p1_24_cs4_3donors_misspec" (mkRatQ 1 5) (RatQ.ofInt 9) (RatQ.ofInt 7) (RatQ.ofInt 3) (mkRatQ 7 2)
      [mkRatQ 1 5, mkRatQ 2 5, mkRatQ 1 5] [RatQ.one, mkRatQ 1 2, RatQ.one] [mkRatQ 1 5, mkRatQ 2 5, mkRatQ 2 5]
      [RatQ.ofInt 3, RatQ.ofInt 5, RatQ.ofInt 2] [RatQ.ofInt 2, RatQ.one, RatQ.zero]
  , p1DrVec "p1_25_cs4_zero_att_unbiased" (mkRatQ 1 2) (RatQ.ofInt 3) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 8)
      [mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 2] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p1DrVec "p1_26_cs4_frac_att" (mkRatQ 3 10) (mkRatQ 17 4) (mkRatQ 11 4) (mkRatQ 3 4) (mkRatQ 1 3)
      [mkRatQ 3 10, mkRatQ 2 5] [RatQ.one, mkRatQ 3 4] [mkRatQ 2 5, mkRatQ 3 5]
      [RatQ.ofInt 2, RatQ.ofInt 4] [RatQ.zero, RatQ.ofInt 2]
  , p1DrVec "p1_27_cs4_neg_outcomes" (mkRatQ 1 3) (RatQ.ofInt (-1)) (RatQ.ofInt (-4)) (RatQ.ofInt (-5)) (RatQ.ofInt 3)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 3 4, mkRatQ 1 4]
      [RatQ.ofInt (-3), RatQ.ofInt (-7)] [RatQ.ofInt (-4), RatQ.ofInt (-8)]
  , p1DrVec "p1_28_cs4_single_donor_did" (mkRatQ 1 2) (RatQ.ofInt 7) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt (-9))
      [mkRatQ 1 2] [RatQ.one] [RatQ.one]
      [RatQ.ofInt 5] [RatQ.ofInt 3]
  ]

/-! ### 2. Pillar 2 (`CS-5..CS-6`): Gateaux Neyman Orthogonality vs. SC Asymmetry (24 vectors) -/

private def p2GateauxVec (id : String)
    (p1 mDelta dm : RatQ)
    (pDonors rRatios ws deltas drs dws : List RatQ) : String :=
  let gm := evalGateauxMList p1 dm pDonors rRatios ws
  let gr := evalGateauxRList mDelta pDonors ws deltas drs
  let gw := evalGateauxWList mDelta pDonors rRatios deltas dws
  let rem2 := evalSecondOrderRMList dm pDonors ws drs
  let allZero := RatQ.beqRat gm RatQ.zero && RatQ.beqRat gr RatQ.zero && RatQ.beqRat gw RatQ.zero
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P2_neyman_asymmetry")
    , jField "p1" (jRatQ p1)
    , jField "m_delta" (jRatQ mDelta)
    , jField "dm" (jRatQ dm)
    , jField "p_donors" (jRatQList pDonors)
    , jField "r_ratios" (jRatQList rRatios)
    , jField "ws" (jRatQList ws)
    , jField "deltas" (jRatQList deltas)
    , jField "drs" (jRatQList drs)
    , jField "dws" (jRatQList dws)
    , jField "gateaux_m" (jRatQ gm)
    , jField "gateaux_r" (jRatQ gr)
    , jField "gateaux_w" (jRatQ gw)
    , jField "second_order_rm" (jRatQ rem2)
    , jField "all_three_zero" (jBool allZero)
    ]

private def p2Vectors : List String :=
  [ -- CS-5: Under PT (deltas == m_delta), all 3 Gateaux derivatives vanish
    p2GateauxVec "p2_01_cs5_pt_ortho" (mkRatQ 1 3) RatQ.one (mkRatQ 1 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.one, mkRatQ (-1) 2] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_02_cs5_pt_uneq_p" (mkRatQ 1 4) (RatQ.ofInt 2) (mkRatQ 3 4)
      [mkRatQ 1 2, mkRatQ 1 4] [mkRatQ 1 2, RatQ.one] [mkRatQ 1 5, mkRatQ 4 5]
      [RatQ.ofInt 2, RatQ.ofInt 2] [mkRatQ 2 3, mkRatQ (-1) 3] [mkRatQ 1 2, mkRatQ (-1) 2]
  , p2GateauxVec "p2_03_cs5_pt_3donors" (mkRatQ 1 5) (RatQ.ofInt (-1)) (RatQ.ofInt 2)
      [mkRatQ 1 5, mkRatQ 2 5, mkRatQ 1 5] [RatQ.one, mkRatQ 1 2, RatQ.one] [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4]
      [RatQ.ofInt (-1), RatQ.ofInt (-1), RatQ.ofInt (-1)] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt (-3)]
      [RatQ.one, mkRatQ (-1) 2, mkRatQ (-1) 2]
  , p2GateauxVec "p2_04_cs5_pt_zero_dm" (mkRatQ 1 3) RatQ.zero RatQ.zero
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 3 4, mkRatQ 1 4]
      [RatQ.zero, RatQ.zero] [RatQ.ofInt 5, RatQ.ofInt (-2)] [RatQ.ofInt 3, RatQ.ofInt (-3)]
  , p2GateauxVec "p2_05_cs5_pt_neg_w" (mkRatQ 2 5) (mkRatQ 3 2) (mkRatQ (-1) 4)
      [mkRatQ 1 5, mkRatQ 2 5] [RatQ.ofInt 2, RatQ.one] [mkRatQ 3 2, mkRatQ (-1) 2]
      [mkRatQ 3 2, mkRatQ 3 2] [mkRatQ 1 2, mkRatQ 1 2] [mkRatQ 2 3, mkRatQ (-2) 3]
  , p2GateauxVec "p2_06_cs5_pt_2nd_order" (mkRatQ 1 3) RatQ.one (mkRatQ 1 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.one, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_07_cs5_pt_2nd_cancel" (mkRatQ 1 3) RatQ.one (RatQ.ofInt 3)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.one, RatQ.neg RatQ.one] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_08_cs5_pt_non_tangent_dw" (mkRatQ 1 3) (RatQ.ofInt 4) (mkRatQ 1 5)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.ofInt 4, RatQ.ofInt 4] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
  -- CS-6: Under SC-only (v_Delta != 0), d_m = 0 while d_w and d_r are nonzero linear functionals
  , p2GateauxVec "p2_09_cs6_sc_asym_canon" (mkRatQ 1 3) (RatQ.ofInt 2) RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.zero] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_10_cs6_sc_asym_both_dr" (mkRatQ 1 3) (RatQ.ofInt 2) (mkRatQ 1 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.ofInt 2] [mkRatQ 1 2, mkRatQ (-1) 2]
  , p2GateauxVec "p2_11_cs6_sc_asym_uneq_p" (mkRatQ 1 5) (mkRatQ 3 2) (RatQ.ofInt 4)
      [mkRatQ 2 5, mkRatQ 2 5] [mkRatQ 1 2, mkRatQ 1 2] [mkRatQ 1 4, mkRatQ 3 4]
      [RatQ.ofInt 4, RatQ.zero] [mkRatQ 1 2, mkRatQ (-1) 2] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_12_cs6_sc_asym_3donors" (mkRatQ 1 4) (RatQ.ofInt 2) (mkRatQ (-1) 2)
      [mkRatQ 1 4, mkRatQ 1 4, mkRatQ 1 4] [RatQ.one, RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4]
      [RatQ.one, RatQ.ofInt 4, RatQ.ofInt (-2)] [RatQ.one, RatQ.zero, RatQ.neg RatQ.one]
      [RatQ.one, RatQ.neg RatQ.one, RatQ.zero]
  , p2GateauxVec "p2_13_cs6_sc_small_vdelta" (mkRatQ 1 3) RatQ.one (RatQ.ofInt 10)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [mkRatQ 9 10, mkRatQ 11 10] [RatQ.one, RatQ.zero] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_14_cs6_sc_equal_v_nonzero" (mkRatQ 1 3) RatQ.zero RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.ofInt 3, RatQ.ofInt 3] [RatQ.one, RatQ.zero] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_15_cs6_sc_dw_only" (mkRatQ 1 2) RatQ.one RatQ.zero
      [mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 2] [mkRatQ 2 3, mkRatQ 1 3]
      [RatQ.ofInt 5, RatQ.ofInt (-1)] [RatQ.zero, RatQ.zero] [mkRatQ 3 4, mkRatQ (-3) 4]
  , p2GateauxVec "p2_16_cs6_sc_dr_only" (mkRatQ 1 2) RatQ.one RatQ.zero
      [mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 2] [mkRatQ 2 3, mkRatQ 1 3]
      [RatQ.ofInt 5, RatQ.ofInt (-1)] [mkRatQ 1 2, mkRatQ 1 4] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_17_cs6_non_affine_dm" (mkRatQ 1 3) RatQ.one RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, RatQ.one]
      [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_18_cs6_bad_r_dm" (mkRatQ 1 3) RatQ.one RatQ.one
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.ofInt 2, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_19_cs6_large_v_3d" (mkRatQ 1 6) (mkRatQ 5 2) (RatQ.ofInt 3)
      [mkRatQ 1 3, mkRatQ 1 4, mkRatQ 1 4] [mkRatQ 1 2, mkRatQ 2 3, mkRatQ 2 3] [mkRatQ 1 3, mkRatQ 1 3, mkRatQ 1 3]
      [RatQ.zero, RatQ.ofInt 5, RatQ.ofInt 10] [mkRatQ 1 4, mkRatQ (-1) 2, mkRatQ 3 4]
      [mkRatQ 1 2, mkRatQ 1 2, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_20_cs6_neg_v_cancel_dr" (mkRatQ 1 3) (RatQ.ofInt 2) (mkRatQ 1 3)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
      [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
  , p2GateauxVec "p2_21_cs6_neg_m_tilde" (mkRatQ 1 4) (RatQ.ofInt (-10)) (RatQ.ofInt 7)
      [mkRatQ 3 8, mkRatQ 3 8] [mkRatQ 2 3, mkRatQ 2 3] [mkRatQ 3 5, mkRatQ 2 5]
      [RatQ.ofInt 2, RatQ.ofInt (-2)] [mkRatQ 1 3, mkRatQ 2 3] [mkRatQ (-1) 5, mkRatQ 1 5]
  , p2GateauxVec "p2_22_cs6_boundary_w" (mkRatQ 1 3) RatQ.one (RatQ.ofInt 2)
      [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, RatQ.zero]
      [RatQ.ofInt 3, RatQ.ofInt (-1)] [mkRatQ 1 2, RatQ.ofInt 5] [RatQ.one, RatQ.neg RatQ.one]
  , p2GateauxVec "p2_23_cs6_pt_zero_v_any_dr" (mkRatQ 2 9) (mkRatQ 7 4) (mkRatQ (-3) 2)
      [mkRatQ 1 3, mkRatQ 4 9] [mkRatQ 2 3, mkRatQ 1 2] [mkRatQ 5 8, mkRatQ 3 8]
      [mkRatQ 7 4, mkRatQ 7 4] [RatQ.ofInt 9, RatQ.ofInt (-7)] [mkRatQ (-5) 2, mkRatQ 5 2]
  , p2GateauxVec "p2_24_cs6_extrap_w_sc" (mkRatQ 1 5) (RatQ.ofInt 1) (mkRatQ 1 4)
      [mkRatQ 2 5, mkRatQ 2 5] [mkRatQ 1 2, mkRatQ 1 2] [mkRatQ 5 4, mkRatQ (-1) 4]
      [RatQ.ofInt 4, RatQ.ofInt (-2)] [mkRatQ 3 2, mkRatQ 1 2] [mkRatQ 1 4, mkRatQ (-1) 4]
  ]

/-! ### 3. Pillar 3 (`CS-7..CS-8`): Gram Normal Equations & SDiD Reduction (28 vectors) -/

private def p3Gram1DVec (id : String) (colD m1Vec : List RatQ) : String :=
  let gram := dotListRatQ colD colD
  let rhs := dotListRatQ colD m1Vec
  let res := evalGram1DWeight colD m1Vec
  let invertible := RatQ.bltRat RatQ.zero gram
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P3_gram_1d")
    , jField "col_d" (jRatQList colD)
    , jField "m1_vec" (jRatQList m1Vec)
    , jField "gram" (jRatQ gram)
    , jField "rhs" (jRatQ rhs)
    , jField "invertible" (jBool invertible)
    , jField "w2" (jRatQ res.1)
    , jField "w3" (jRatQ res.2)
    ]

private def p3Gram2x2Vec (id : String) (col1 col2 m1Vec : List RatQ) : String :=
  let res := evalGram2x2Weights col1 col2 m1Vec
  let detG := res.1
  let w2 := res.2.1
  let w3 := res.2.2.1
  let w4 := res.2.2.2
  let invertible := RatQ.bltRat RatQ.zero detG
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P3_gram_2x2")
    , jField "col1" (jRatQList col1)
    , jField "col2" (jRatQList col2)
    , jField "m1_vec" (jRatQList m1Vec)
    , jField "det_g" (jRatQ detG)
    , jField "invertible" (jBool invertible)
    , jField "w2" (jRatQ w2)
    , jField "w3" (jRatQ w3)
    , jField "w4" (jRatQ w4)
    ]

private def p3SDiDVec (id : String)
    (y1_1 y1_2 y1_3 a1 a2 mDelta : RatQ)
    (ws yD1 yD2 yD3 : List RatQ) : String :=
  let sdid := evalSDiDNoCovT3 y1_1 y1_2 y1_3 a1 a2 ws yD1 yD2 yD3
  let didsc := evalDiDSCNoCov y1_3 y1_2 mDelta ws yD3 yD2
  let eqOk := RatQ.beqRat sdid didsc
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P3_sdid_reduction")
    , jField "y1_1" (jRatQ y1_1)
    , jField "y1_2" (jRatQ y1_2)
    , jField "y1_3" (jRatQ y1_3)
    , jField "a1" (jRatQ a1)
    , jField "a2" (jRatQ a2)
    , jField "m_delta" (jRatQ mDelta)
    , jField "ws" (jRatQList ws)
    , jField "yd_1" (jRatQList yD1)
    , jField "yd_2" (jRatQList yD2)
    , jField "yd_3" (jRatQList yD3)
    , jField "sdid_val" (jRatQ sdid)
    , jField "did_sc_val" (jRatQ didsc)
    , jField "exact_reduction" (jBool eqOk)
    ]

private def p3Vectors : List String :=
  [ -- CS-7 1D Gram recovery (9 vectors)
    p3Gram1DVec "p3_01_gram1d_half" [RatQ.ofInt 2, RatQ.ofInt 4] [RatQ.one, RatQ.ofInt 2]
  , p3Gram1DVec "p3_02_gram1d_3qtr" [RatQ.ofInt 4, RatQ.ofInt (-2), RatQ.ofInt 2] [RatQ.ofInt 3, mkRatQ (-3) 2, mkRatQ 3 2]
  , p3Gram1DVec "p3_03_gram1d_neg_w" [RatQ.ofInt 3, RatQ.ofInt 1] [mkRatQ (-3) 4, mkRatQ (-1) 4]
  , p3Gram1DVec "p3_04_gram1d_overdet_ls" [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 3] [RatQ.one, RatQ.one, RatQ.ofInt 2]
  , p3Gram1DVec "p3_05_gram1d_4pre" [RatQ.one, RatQ.ofInt (-1), RatQ.ofInt 2, RatQ.ofInt (-2)]
      [mkRatQ 2 5, mkRatQ (-2) 5, mkRatQ 4 5, mkRatQ (-4) 5]
  , p3Gram1DVec "p3_06_gram1d_unit" [mkRatQ 3 2, mkRatQ 1 2] [mkRatQ 3 2, mkRatQ 1 2]
  , p3Gram1DVec "p3_07_gram1d_zero_w2" [RatQ.ofInt 5, RatQ.ofInt (-3)] [RatQ.zero, RatQ.zero]
  , p3Gram1DVec "p3_08_gram1d_singular" [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p3Gram1DVec "p3_09_gram1d_5pre" [RatQ.one, RatQ.ofInt 2, RatQ.ofInt (-1), RatQ.ofInt 3, RatQ.ofInt 0]
      [mkRatQ 1 3, mkRatQ 2 3, mkRatQ (-1) 3, RatQ.one, RatQ.zero]
  -- CS-7 2x2 Gram recovery (9 vectors)
  , p3Gram2x2Vec "p3_10_gram2x2_orth" [RatQ.one, RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.one, RatQ.zero]
      [mkRatQ 1 4, mkRatQ 1 2, RatQ.zero]
  , p3Gram2x2Vec "p3_11_gram2x2_gen" [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 1] [RatQ.ofInt 2, RatQ.one, RatQ.ofInt (-1)]
      [RatQ.one, RatQ.one, RatQ.zero]
  , p3Gram2x2Vec "p3_12_gram2x2_exact_sc" [RatQ.ofInt 2, RatQ.zero, RatQ.ofInt 1, RatQ.ofInt (-1)]
      [RatQ.zero, RatQ.ofInt 3, RatQ.ofInt 1, RatQ.ofInt 2]
      [RatQ.one, RatQ.one, mkRatQ 5 6, mkRatQ 1 6]
  , p3Gram2x2Vec "p3_13_gram2x2_frac" [mkRatQ 1 2, mkRatQ 3 2, RatQ.one] [RatQ.one, mkRatQ (-1) 2, mkRatQ 1 2]
      [mkRatQ 3 4, mkRatQ 1 4, mkRatQ 3 4]
  , p3Gram2x2Vec "p3_14_gram2x2_collinear" [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 3] [RatQ.ofInt 2, RatQ.ofInt 4, RatQ.ofInt 6]
      [RatQ.ofInt 3, RatQ.ofInt 6, RatQ.ofInt 9]
  , p3Gram2x2Vec "p3_15_gram2x2_illcond" [RatQ.one, RatQ.one, RatQ.one] [RatQ.one, RatQ.one, mkRatQ 101 100]
      [RatQ.one, RatQ.one, mkRatQ 201 200]
  , p3Gram2x2Vec "p3_16_gram2x2_5pre" [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 3, RatQ.ofInt 4, RatQ.ofInt 5]
      [RatQ.ofInt 1, RatQ.ofInt (-1), RatQ.ofInt 1, RatQ.ofInt (-1), RatQ.ofInt 1]
      [RatQ.ofInt 1, RatQ.zero, RatQ.ofInt 2, RatQ.one, RatQ.ofInt 3]
  , p3Gram2x2Vec "p3_17_gram2x2_neg_extrap" [RatQ.ofInt 3, RatQ.one] [RatQ.one, RatQ.ofInt 2]
      [RatQ.ofInt 4, RatQ.zero]
  , p3Gram2x2Vec "p3_18_gram2x2_zero_col" [RatQ.zero, RatQ.zero, RatQ.zero] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 3]
      [RatQ.zero, RatQ.zero, RatQ.zero]
  -- CS-8 SDiD / ASC reduction (10 vectors)
  , p3SDiDVec "p3_19_sdid_exact_reduce" (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6) RatQ.zero RatQ.one (RatQ.ofInt 7)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
  , p3SDiDVec "p3_20_sdid_unif_diverge" (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6) (mkRatQ 1 2) (mkRatQ 1 2) (RatQ.ofInt 7)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
  , p3SDiDVec "p3_21_sdid_reduce_3d" (RatQ.ofInt 2) (RatQ.ofInt 5) (RatQ.ofInt 9) RatQ.zero RatQ.one (RatQ.ofInt (-12))
      [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4] [RatQ.one, RatQ.ofInt 3, RatQ.ofInt 5]
      [RatQ.ofInt 2, RatQ.ofInt 4, RatQ.ofInt 6] [RatQ.ofInt 3, RatQ.ofInt 8, RatQ.ofInt 7]
  , p3SDiDVec "p3_22_sdid_reduce_neg_w" (RatQ.ofInt 10) (RatQ.ofInt 3) (RatQ.ofInt 7) RatQ.zero RatQ.one (mkRatQ 9 4)
      [mkRatQ 3 2, mkRatQ (-1) 2] [RatQ.ofInt 4, RatQ.ofInt 1] [RatQ.ofInt 2, RatQ.ofInt 5] [RatQ.ofInt 6, RatQ.ofInt 2]
  , p3SDiDVec "p3_23_sdid_flat_pre_agrees" (RatQ.ofInt 2) (RatQ.ofInt 2) (RatQ.ofInt 5) (mkRatQ 1 2) (mkRatQ 1 2) RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.ofInt 3] [RatQ.one, RatQ.ofInt 3] [RatQ.ofInt 2, RatQ.ofInt 4]
  , p3SDiDVec "p3_24_sdid_alpha1_only_div" (RatQ.ofInt 1) (RatQ.ofInt 5) (RatQ.ofInt 8) RatQ.one RatQ.zero RatQ.zero
      [mkRatQ 1 3, mkRatQ 2 3] [RatQ.zero, RatQ.ofInt 2] [RatQ.one, RatQ.ofInt 4] [RatQ.ofInt 2, RatQ.ofInt 6]
  , p3SDiDVec "p3_25_sdid_skew_alpha_div" (RatQ.ofInt 3) (RatQ.ofInt 1) (RatQ.ofInt 6) (mkRatQ 1 4) (mkRatQ 3 4) (RatQ.ofInt 2)
      [mkRatQ 2 5, mkRatQ 3 5] [RatQ.ofInt 2, RatQ.zero] [RatQ.ofInt 1, RatQ.ofInt 2] [RatQ.ofInt 4, RatQ.ofInt 3]
  , p3SDiDVec "p3_26_sdid_reduce_m0" (mkRatQ 1 2) (mkRatQ 3 2) (mkRatQ 7 2) RatQ.zero RatQ.one RatQ.zero
      [mkRatQ 3 4, mkRatQ 1 4] [RatQ.zero, RatQ.one] [RatQ.one, RatQ.ofInt 2] [RatQ.ofInt 2, RatQ.ofInt 5]
  , p3SDiDVec "p3_27_sdid_reduce_neg_y" (RatQ.ofInt (-5)) (RatQ.ofInt (-2)) (RatQ.ofInt 1) RatQ.zero RatQ.one (RatQ.ofInt 100)
      [mkRatQ 1 4, mkRatQ 3 4] [RatQ.ofInt (-3), RatQ.ofInt (-1)] [RatQ.ofInt (-2), RatQ.zero] [RatQ.zero, RatQ.ofInt 2]
  , p3SDiDVec "p3_28_sdid_nonaffine_div" (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6) RatQ.zero RatQ.one (RatQ.ofInt 7)
      [RatQ.one, mkRatQ 1 2] [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
  ]

/-! ### 4. Pillar 4 (`CS-9`): RCS `phi_rc` & Staggered Forbidden-Donor Trap (26 vectors) -/

private def p4RcsVec (id : String)
    (y1Post1 y1Post0 y1Pre muPostTilde muPreTilde lamPost lamPre : RatQ)
    (ws yDPost yDPre : List RatQ) : String :=
  let phiRc := evalNormalizedPhiRC y1Post1 y1Pre muPostTilde muPreTilde lamPost lamPre ws yDPost yDPre
  let theta := RatQ.sub y1Post1 y1Post0
  let unbiased := RatQ.beqRat phiRc theta
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P4_rcs_phi")
    , jField "y1_post1" (jRatQ y1Post1)
    , jField "y1_post0" (jRatQ y1Post0)
    , jField "y1_pre" (jRatQ y1Pre)
    , jField "mu_post_tilde" (jRatQ muPostTilde)
    , jField "mu_pre_tilde" (jRatQ muPreTilde)
    , jField "lam_post" (jRatQ lamPost)
    , jField "lam_pre" (jRatQ lamPre)
    , jField "ws" (jRatQList ws)
    , jField "yd_post" (jRatQList yDPost)
    , jField "yd_pre" (jRatQList yDPre)
    , jField "expected_phi_rc" (jRatQ phiRc)
    , jField "theta" (jRatQ theta)
    , jField "unbiased" (jBool unbiased)
    ]

private def p4StagVec (id : String)
    (adoptTime eventE eBar : Nat) (donorAdopts : List Nat)
    (y1Post1 y1Post0 y1Pre mDelta : RatQ)
    (ws yDPost yDPre tauPost tauPre : List RatQ) : String :=
  let est := evalStaggeredPhiContam y1Post1 y1Pre mDelta ws yDPost yDPre tauPost tauPre
  let clean := evalStaggeredPhiContam y1Post1 y1Pre mDelta ws yDPost yDPre
                 (tauPost.map (fun _ => RatQ.zero)) (tauPre.map (fun _ => RatQ.zero))
  let bias := evalForbiddenDonorBias ws tauPost tauPre
  let theta := RatQ.sub y1Post1 y1Post0
  let poolValid := checkFixedDonorPool adoptTime eventE eBar donorAdopts
  let signFlip := RatQ.bltRat RatQ.zero theta && RatQ.bltRat est RatQ.zero
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P4_staggered_trap")
    , jField "adopt_time" (jNat adoptTime)
    , jField "event_e" (jNat eventE)
    , jField "e_bar" (jNat eBar)
    , jField "donor_adopts" (jNatList donorAdopts)
    , jField "y1_post1" (jRatQ y1Post1)
    , jField "y1_post0" (jRatQ y1Post0)
    , jField "y1_pre" (jRatQ y1Pre)
    , jField "m_delta" (jRatQ mDelta)
    , jField "ws" (jRatQList ws)
    , jField "yd_post" (jRatQList yDPost)
    , jField "yd_pre" (jRatQList yDPre)
    , jField "tau_post" (jRatQList tauPost)
    , jField "tau_pre" (jRatQList tauPre)
    , jField "est_phi" (jRatQ est)
    , jField "clean_phi" (jRatQ clean)
    , jField "forbidden_bias" (jRatQ bias)
    , jField "theta" (jRatQ theta)
    , jField "pool_valid" (jBool poolValid)
    , jField "sign_flip" (jBool signFlip)
    ]

private def p4Vectors : List String :=
  [ -- RCS phi_rc (12 vectors)
    p4RcsVec "p4_01_rcs_sc_bal" (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 7) (RatQ.ofInt 2) (mkRatQ 1 2) (mkRatQ 1 2)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p4RcsVec "p4_02_rcs_sc_unbal_lam" (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 11) (RatQ.ofInt (-4)) (mkRatQ 1 6) (mkRatQ 1 3)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p4RcsVec "p4_03_rcs_pt_arb_mu" (RatQ.ofInt 8) (RatQ.ofInt 5) (RatQ.ofInt 3) (RatQ.ofInt 50) (RatQ.ofInt 12) (mkRatQ 1 4) (mkRatQ 3 4)
      [mkRatQ 1 3, mkRatQ 2 3] [RatQ.ofInt 4, RatQ.ofInt 9] [RatQ.ofInt 2, RatQ.ofInt 7]
  , p4RcsVec "p4_04_rcs_3donors_sc" (mkRatQ 9 2) (mkRatQ 5 2) (mkRatQ 3 2) (RatQ.ofInt 3) (RatQ.ofInt 9) (mkRatQ 1 5) (mkRatQ 2 5)
      [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 6, RatQ.zero] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 2]
  , p4RcsVec "p4_05_rcs_cps_6yr_lam" (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 2) (mkRatQ 5 6) (mkRatQ 1 3) (mkRatQ 1 6) (mkRatQ 1 6)
      [mkRatQ 1 4, mkRatQ 1 4, mkRatQ 1 4, mkRatQ 1 4]
      [RatQ.ofInt 3, RatQ.ofInt 5, RatQ.ofInt 4, RatQ.ofInt 4]
      [RatQ.one, RatQ.ofInt 3, RatQ.ofInt 2, RatQ.ofInt 2]
  , p4RcsVec "p4_06_rcs_zero_att" (RatQ.ofInt 3) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 9) (RatQ.ofInt 1) (mkRatQ 2 5) (mkRatQ 3 5)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p4RcsVec "p4_07_rcs_neg_att" (RatQ.ofInt 1) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt (-5)) (RatQ.ofInt 5) (mkRatQ 1 3) (mkRatQ 2 3)
      [mkRatQ 3 5, mkRatQ 2 5] [RatQ.ofInt 5, RatQ.ofInt 10] [RatQ.ofInt 3, RatQ.ofInt 8]
  , p4RcsVec "p4_08_rcs_wrong_w_bias" (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 1) (RatQ.ofInt 1) (mkRatQ 1 2) (mkRatQ 1 2)
      [RatQ.one, RatQ.zero] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p4RcsVec "p4_09_rcs_non_affine_bias" (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 4) (RatQ.zero) (mkRatQ 1 2) (mkRatQ 1 2)
      [RatQ.one, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
  , p4RcsVec "p4_10_rcs_extrap_w" (RatQ.ofInt 10) (RatQ.ofInt 7) (RatQ.ofInt 2) (RatQ.ofInt 2) (RatQ.ofInt 3) (mkRatQ 3 10) (mkRatQ 7 10)
      [mkRatQ 3 2, mkRatQ (-1) 2] [RatQ.ofInt 5, RatQ.one] [RatQ.ofInt 2, RatQ.ofInt 2]
  , p4RcsVec "p4_11_rcs_pt_only" (RatQ.ofInt 13) (RatQ.ofInt 11) (RatQ.ofInt 10) (RatQ.ofInt 7) (RatQ.ofInt 3) (mkRatQ 1 4) (mkRatQ 1 4)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
  , p4RcsVec "p4_12_rcs_frac_theta" (mkRatQ 15 4) (mkRatQ 11 4) (mkRatQ 7 4) (mkRatQ 9 5) (mkRatQ 2 5) (mkRatQ 2 7) (mkRatQ 5 7)
      [mkRatQ 1 4, mkRatQ 3 4] [RatQ.ofInt 5, RatQ.ofInt 2] [RatQ.one, RatQ.ofInt 2]
  -- Staggered fixed-donor vs forbidden-donor trap (14 vectors)
  , p4StagVec "p4_13_stag_clean_fixed" 4 0 2 [99, 99] (RatQ.ofInt 4) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_14_stag_forbid_signflip" 4 0 2 [2, 99] (RatQ.ofInt 4) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.ofInt 3, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_15_stag_forbid_const_tau" 4 1 2 [2, 99] (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 7)
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.ofInt 2, RatQ.zero] [RatQ.ofInt 2, RatQ.zero]
  , p4StagVec "p4_16_stag_forbid_growing" 4 2 2 [3, 99] (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one (RatQ.ofInt 2)
      [mkRatQ 3 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 4]
      [RatQ.ofInt 4, RatQ.zero] [RatQ.one, RatQ.zero]
  , p4StagVec "p4_17_stag_forbid_both" 5 1 2 [2, 3] (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.ofInt 4, RatQ.ofInt 6] [RatQ.one, RatQ.ofInt 2]
  , p4StagVec "p4_18_stag_clean_e2" 4 2 2 [7, 99] (RatQ.ofInt 7) (RatQ.ofInt 4) (RatQ.ofInt 2) (RatQ.ofInt 11)
      [mkRatQ 1 3, mkRatQ 2 3] [RatQ.ofInt 3, RatQ.ofInt 5] [RatQ.one, RatQ.ofInt 3]
      [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_19_stag_e_exceeds_ebar" 4 3 2 [8, 99] (RatQ.ofInt 7) (RatQ.ofInt 4) (RatQ.ofInt 2) RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.ofInt 3, RatQ.ofInt 5] [RatQ.one, RatQ.ofInt 3]
      [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_20_stag_boundary_adopt_eq" 4 0 2 [6, 99] (RatQ.ofInt 5) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.ofInt 2, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_21_stag_3donors_1contam" 4 1 2 [2, 8, 99] (mkRatQ 9 2) (mkRatQ 5 2) (mkRatQ 3 2) RatQ.one
      [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 6, RatQ.zero] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 2]
      [RatQ.ofInt 5, RatQ.zero, RatQ.zero] [RatQ.one, RatQ.zero, RatQ.zero]
  , p4StagVec "p4_22_stag_3donors_clean" 4 1 2 [7, 8, 99] (mkRatQ 9 2) (mkRatQ 5 2) (mkRatQ 3 2) (RatQ.ofInt (-3))
      [mkRatQ 1 2, mkRatQ 1 4, mkRatQ 1 4] [RatQ.ofInt 2, RatQ.ofInt 6, RatQ.zero] [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 2]
      [RatQ.zero, RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero, RatQ.zero]
  , p4StagVec "p4_23_stag_decaying_tau" 5 1 2 [3, 99] (RatQ.ofInt 4) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.one, RatQ.zero] [RatQ.ofInt 4, RatQ.zero]
  , p4StagVec "p4_24_stag_zero_att_phantom" 4 0 1 [2, 99] (RatQ.ofInt 3) (RatQ.ofInt 3) RatQ.one RatQ.zero
      [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
      [RatQ.ofInt 2, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_25_stag_pt_clean" 3 0 1 [5, 99] (RatQ.ofInt 13) (RatQ.ofInt 11) (RatQ.ofInt 10) RatQ.one
      [mkRatQ 1 4, mkRatQ 3 4] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
      [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero]
  , p4StagVec "p4_26_stag_forbid_neg_w" 4 0 2 [2, 99] (RatQ.ofInt 10) (RatQ.ofInt 7) (RatQ.ofInt 2) RatQ.zero
      [mkRatQ 3 2, mkRatQ (-1) 2] [RatQ.ofInt 5, RatQ.one] [RatQ.ofInt 2, RatQ.ofInt 2]
      [RatQ.ofInt 3, RatQ.zero] [RatQ.zero, RatQ.zero]
  ]

/-! ### 5. Pillar 5 (`CS-10` & Diagnostics): Multiplier Bootstrap & Conditioning Gate (26 vectors) -/

private def p5BootVec (id : String)
    (varW psi vPT vAdj covPTAdj : RatQ)
    (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) : String :=
  let condVar := evalBootstrapCondVar varW psi
  let psiSq := RatQ.sq psi
  let varPreserved := RatQ.beqRat condVar psiSq
  let scPair := evalSCVarianceGap vPT vAdj covPTAdj
  let vSC := scPair.1
  let vGap := scPair.2
  let strictShortfall := RatQ.bltRat vPT vSC
  let diagPass := checkDiagnosticGate nLoc kappa kappaMax minP pFloor
  jObj
    [ jField "id" (jStr id)
    , jField "pillar" (jStr "P5_bootstrap_diag")
    , jField "var_w" (jRatQ varW)
    , jField "psi" (jRatQ psi)
    , jField "v_pt" (jRatQ vPT)
    , jField "v_adj" (jRatQ vAdj)
    , jField "cov_pt_adj" (jRatQ covPTAdj)
    , jField "n_loc" (jNat nLoc)
    , jField "kappa" (jRatQ kappa)
    , jField "kappa_max" (jRatQ kappaMax)
    , jField "min_p" (jRatQ minP)
    , jField "p_floor" (jRatQ pFloor)
    , jField "boot_cond_var" (jRatQ condVar)
    , jField "psi_sq" (jRatQ psiSq)
    , jField "var_preserved" (jBool varPreserved)
    , jField "v_sc" (jRatQ vSC)
    , jField "v_gap" (jRatQ vGap)
    , jField "strict_shortfall" (jBool strictShortfall)
    , jField "diagnostic_gate_pass" (jBool diagPass)
    ]

private def p5Vectors : List String :=
  [ p5BootVec "p5_01_bw_unit_sc_gap" RatQ.one (RatQ.ofInt 3) RatQ.one (mkRatQ 7 9) (mkRatQ 1 2) 95 (mkRatQ 1307 100) (RatQ.ofInt 100) (mkRatQ 167 1000) (mkRatQ 1 20)
  , p5BootVec "p5_02_bw_half_distort" (mkRatQ 1 2) (RatQ.ofInt 3) RatQ.one (mkRatQ 7 9) (mkRatQ 1 2) 95 (mkRatQ 1307 100) (RatQ.ofInt 100) (mkRatQ 167 1000) (mkRatQ 1 20)
  , p5BootVec "p5_03_bw_double_distort" (RatQ.ofInt 2) (mkRatQ 5 2) (mkRatQ 4 5) (mkRatQ 3 10) RatQ.zero 157 (RatQ.ofInt 10) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_04_bw_pt_zero_adj" RatQ.one (mkRatQ (-7) 4) (mkRatQ 3 2) RatQ.zero RatQ.zero 50 (RatQ.ofInt 5) (RatQ.ofInt 100) (mkRatQ 1 4) (mkRatQ 1 20)
  , p5BootVec "p5_05_bw_zero_psi" (mkRatQ 1 3) RatQ.zero RatQ.one (mkRatQ 1 4) RatQ.zero 21 (RatQ.ofInt 100) (RatQ.ofInt 100) (mkRatQ 1 20) (mkRatQ 1 20)
  , p5BootVec "p5_06_diag_reject_nloc20" RatQ.one RatQ.one RatQ.one (mkRatQ 1 2) RatQ.zero 20 (RatQ.ofInt 10) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_07_diag_reject_nloc0" RatQ.one (RatQ.ofInt 2) RatQ.one (mkRatQ 1 2) RatQ.zero 0 (RatQ.ofInt 10) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_08_diag_reject_kappa200" RatQ.one (RatQ.ofInt 2) RatQ.one (RatQ.ofInt 4) RatQ.one 80 (RatQ.ofInt 200) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_09_diag_reject_kappa1000" RatQ.one (mkRatQ 3 2) (mkRatQ 1 2) (RatQ.ofInt 25) (RatQ.ofInt 2) 100 (RatQ.ofInt 1000) (RatQ.ofInt 100) (mkRatQ 1 4) (mkRatQ 1 20)
  , p5BootVec "p5_10_diag_reject_low_p" RatQ.one (RatQ.ofInt 4) RatQ.one (mkRatQ 1 3) RatQ.zero 60 (RatQ.ofInt 12) (RatQ.ofInt 100) (mkRatQ 1 50) (mkRatQ 1 20)
  , p5BootVec "p5_11_diag_reject_kappa0" RatQ.one RatQ.one RatQ.one (mkRatQ 1 4) RatQ.zero 40 RatQ.zero (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_12_diag_reject_pfloor0" RatQ.one RatQ.one RatQ.one (mkRatQ 1 4) RatQ.zero 40 (RatQ.ofInt 10) (RatQ.ofInt 100) (mkRatQ 1 5) RatQ.zero
  , p5BootVec "p5_13_sc_neg_cov_still_pos" RatQ.one (mkRatQ 2 3) RatQ.one (RatQ.ofInt 2) (mkRatQ (-1) 2) 35 (RatQ.ofInt 15) (RatQ.ofInt 100) (mkRatQ 1 10) (mkRatQ 1 20)
  , p5BootVec "p5_14_sc_neg_cov_cancel" RatQ.one (mkRatQ 2 3) RatQ.one (RatQ.ofInt 1) (mkRatQ (-1) 2) 35 (RatQ.ofInt 15) (RatQ.ofInt 100) (mkRatQ 1 10) (mkRatQ 1 20)
  , p5BootVec "p5_15_sc_neg_cov_net_neg" RatQ.one (mkRatQ 2 3) (RatQ.ofInt 2) (mkRatQ 1 2) (mkRatQ (-1) 2) 35 (RatQ.ofInt 15) (RatQ.ofInt 100) (mkRatQ 1 10) (mkRatQ 1 20)
  , p5BootVec "p5_16_bw_unit_neg_psi" RatQ.one (RatQ.ofInt (-5)) (mkRatQ 9 4) (mkRatQ 5 4) (mkRatQ 1 4) 120 (RatQ.ofInt 2) (RatQ.ofInt 100) (mkRatQ 1 3) (mkRatQ 1 20)
  , p5BootVec "p5_17_bw_exp_var_frac" RatQ.one (mkRatQ 7 10) (mkRatQ 1 10) (mkRatQ 3 10) (mkRatQ 1 20) 25 (RatQ.ofInt 50) (RatQ.ofInt 100) (mkRatQ 1 10) (mkRatQ 1 20)
  , p5BootVec "p5_18_bw_var_3_4" (mkRatQ 3 4) (RatQ.ofInt 2) (mkRatQ 1 2) (mkRatQ 1 2) RatQ.zero 30 (RatQ.ofInt 20) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_19_bw_var_5_4" (mkRatQ 5 4) (RatQ.ofInt 2) (mkRatQ 1 2) (mkRatQ 1 2) RatQ.zero 30 (RatQ.ofInt 20) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_20_diag_boundary_ok" RatQ.one (RatQ.ofInt 1) (mkRatQ 3 4) (mkRatQ 1 4) (mkRatQ 1 8) 21 (RatQ.ofInt 50) (RatQ.ofInt 50) (mkRatQ 1 10) (mkRatQ 1 10)
  , p5BootVec "p5_21_diag_just_over_k" RatQ.one (RatQ.ofInt 1) (mkRatQ 3 4) (mkRatQ 1 4) (mkRatQ 1 8) 21 (mkRatQ 501 10) (RatQ.ofInt 50) (mkRatQ 1 10) (mkRatQ 1 10)
  , p5BootVec "p5_22_diag_just_under_p" RatQ.one (RatQ.ofInt 1) (mkRatQ 3 4) (mkRatQ 1 4) (mkRatQ 1 8) 21 (RatQ.ofInt 50) (RatQ.ofInt 50) (mkRatQ 99 1000) (mkRatQ 1 10)
  , p5BootVec "p5_23_sc_large_vadj" RatQ.one (mkRatQ 11 3) (mkRatQ 2 3) (RatQ.ofInt 9) (RatQ.ofInt 1) 200 (RatQ.ofInt 4) (RatQ.ofInt 100) (mkRatQ 1 4) (mkRatQ 1 20)
  , p5BootVec "p5_24_bw_rademacher_2" (RatQ.ofInt 4) (mkRatQ 3 5) RatQ.one (mkRatQ 1 5) RatQ.zero 42 (RatQ.ofInt 8) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20)
  , p5BootVec "p5_25_bw_unit_small_psi" RatQ.one (mkRatQ 1 100) (mkRatQ 1 100) (mkRatQ 1 100) (mkRatQ 1 200) 64 (RatQ.ofInt 13) (RatQ.ofInt 100) (mkRatQ 1 6) (mkRatQ 1 20)
  , p5BootVec "p5_26_diag_kappa_strict" RatQ.one (RatQ.ofInt 6) (RatQ.ofInt 2) (RatQ.ofInt 3) (mkRatQ 1 2) 150 (mkRatQ 999 10) (RatQ.ofInt 100) (mkRatQ 1 20) (mkRatQ 1 20)
  ]

private def allVectors : List String :=
  p1Vectors ++ p2Vectors ++ p3Vectors ++ p4Vectors ++ p5Vectors

private def renderJson : String :=
  let body :=
    jObj
      [ jField "schema_version" (jStr "causalsynthcert.golden_vectors.v1")
      , jField "paper_arxiv" (jStr "2503.11375")
      , jField "lean_toolchain" (jStr "leanprover/lean4:v4.37.0")
      , jField "constellation_core_version" (jStr "1.5.0")
      , jField "total_vectors" (jNat allVectors.length)
      , jField "pillar_counts"
          (jObj
            [ jField "P1_dr_id_bias" (jNat p1Vectors.length)
            , jField "P2_neyman_asymmetry" (jNat p2Vectors.length)
            , jField "P3_gram_sdid" (jNat p3Vectors.length)
            , jField "P4_rcs_staggered" (jNat p4Vectors.length)
            , jField "P5_bootstrap_diag" (jNat p5Vectors.length)
            ])
      , jField "vectors" (jArr allVectors)
      ]
  body ++ "\n"

def main (args : List String) : IO Unit := do
  match args with
  | ["--stdout"] => IO.print renderJson
  | [outPath] => IO.FS.writeFile outPath renderJson
  | _ => IO.print renderJson
