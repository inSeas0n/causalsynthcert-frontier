/-
  CausalSynthCert.Compositional — Capstone 5-Pillar Composition, Diagnostic Gate & WireJson Hygiene
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.DoublyRobustID
import CausalSynthCert.NeymanAsymmetry
import CausalSynthCert.GramAndSDiD
import CausalSynthCert.RCSAndStaggered
import CausalSynthCert.MultiplierBootstrap

namespace CausalSynthCert.Compositional

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open CausalSynthCert
open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID
open CausalSynthCert.NeymanAsymmetry
open CausalSynthCert.GramAndSDiD
open CausalSynthCert.RCSAndStaggered
open CausalSynthCert.MultiplierBootstrap

/-! ### Fail-Closed Empirical Diagnostic Gate Soundness & Rejections -/

private theorem bool_and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem bltRat_true_iff (a b : RatQ) : RatQ.bltRat a b = true ↔ RatQ.lt a b := by
  unfold RatQ.bltRat RatQ.lt
  exact decide_eq_true_iff

private theorem bleRat_true_iff (a b : RatQ) : RatQ.bleRat a b = true ↔ RatQ.le a b := by
  unfold RatQ.bleRat RatQ.le
  exact decide_eq_true_iff

/-- Exact biconditional soundness of `checkDiagnosticGate` against Tier-1 `DiagnosticGateSpec`. -/
theorem diagnosticGate_iff_spec (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = true ↔
    DiagnosticGateSpec nLoc kappa kappaMax minP pFloor := by
  unfold checkDiagnosticGate DiagnosticGateSpec
  constructor
  · intro h
    have h1 := (bool_and_true_iff _ _).mp h
    have h2 := (bool_and_true_iff _ _).mp h1.1
    have h3 := (bool_and_true_iff _ _).mp h2.1
    have h4 := (bool_and_true_iff _ _).mp h3.1
    exact ⟨decide_eq_true_iff.mp h4.1,
           (bltRat_true_iff _ _).mp h4.2,
           (bleRat_true_iff _ _).mp h3.2,
           (bltRat_true_iff _ _).mp h2.2,
           (bleRat_true_iff _ _).mp h1.2⟩
  · intro h
    rcases h with ⟨hn, hkPos, hkLe, hpPos, hpLe⟩
    exact (bool_and_true_iff _ _).mpr
      ⟨(bool_and_true_iff _ _).mpr
        ⟨(bool_and_true_iff _ _).mpr
          ⟨(bool_and_true_iff _ _).mpr ⟨decide_eq_true_iff.mpr hn, (bltRat_true_iff _ _).mpr hkPos⟩,
           (bleRat_true_iff _ _).mpr hkLe⟩,
         (bltRat_true_iff _ _).mpr hpPos⟩,
       (bleRat_true_iff _ _).mpr hpLe⟩

theorem diagnosticGate_reject_small_nloc (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ)
    (hSmall : nLoc < 21) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = false := by
  unfold checkDiagnosticGate
  have hf : decide (21 ≤ nLoc) = false := decide_eq_false (Nat.not_le_of_gt hSmall)
  rw [hf]
  rfl

theorem diagnosticGate_reject_high_kappa (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ)
    (hHigh : RatQ.lt kappaMax kappa) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = false := by
  cases h : checkDiagnosticGate nLoc kappa kappaMax minP pFloor with
  | false => rfl
  | true =>
    have hspec := (diagnosticGate_iff_spec nLoc kappa kappaMax minP pFloor).mp h
    exact False.elim (RatQBridge.csRatNotLtOfLe hspec.2.2.1 hHigh)

theorem diagnosticGate_reject_low_propensity (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ)
    (hLow : RatQ.lt minP pFloor) :
    checkDiagnosticGate nLoc kappa kappaMax minP pFloor = false := by
  cases h : checkDiagnosticGate nLoc kappa kappaMax minP pFloor with
  | false => rfl
  | true =>
    have hspec := (diagnosticGate_iff_spec nLoc kappa kappaMax minP pFloor).mp h
    exact False.elim (RatQBridge.csRatNotLtOfLe hspec.2.2.2.2 hLow)

/-! ### Five-Pillar Crown Composition & `ConstellationCore.WireJson` LF Hygiene -/

/-- Unified 5-pillar certificate combining Pillar 1 (CS-4 strict PT vs. SC non-nestedness),
    Pillar 2 (CS-6 SC Neyman-orthogonality asymmetry), Pillar 3 (CS-8 SDiD uniform-alpha divergence),
    Pillar 4 (CS-9 staggered forbidden-donor sign flip), and Pillar 5 (CS-10 Assumption BW + SC shortfall). -/
theorem causalsynthcert_five_pillar_crown :
    (ParallelTrendsHold ptOnlyStratum RatQ.one ∧
      ∀ w : Fin 2 → RatQ, AffineWeights w → ¬ SyntheticControlHold ptOnlyStratum w) ∧
    (SyntheticControlHold scOnlyStratum halfWeights ∧
      ∀ mDelta : RatQ, ¬ ParallelTrendsHold scOnlyStratum mDelta) ∧
    (let dm := evalGateauxMList (mkRatQ 1 3) RatQ.one [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
     let dw := evalGateauxWList (RatQ.ofInt 2) [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.neg RatQ.one]
     let dr := evalGateauxRList (RatQ.ofInt 2) [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.zero]
     RatQ.eqv dm RatQ.zero ∧ ¬ RatQ.eqv dw RatQ.zero ∧ ¬ RatQ.eqv dr RatQ.zero) ∧
    (let sdid := evalSDiDNoCovT3 (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6)
                   (mkRatQ 1 2) (mkRatQ 1 2) [mkRatQ 1 2, mkRatQ 1 2]
                   [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one]
     let didsc := evalDiDSCNoCov (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 7)
                   [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]
     RatQ.eqv sdid (RatQ.ofInt 3) ∧ RatQ.eqv didsc RatQ.one ∧ ¬ RatQ.eqv sdid didsc) ∧
    (let cleanEst := evalStaggeredPhiContam (RatQ.ofInt 4) RatQ.one RatQ.zero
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
     RatQ.lt RatQ.zero cleanEst) ∧
    AssumpBWMoments twoPointBWDist ∧
    (let vUnit := evalBootstrapCondVar RatQ.one (RatQ.ofInt 3)
     let vBad := evalBootstrapCondVar (mkRatQ 1 2) (RatQ.ofInt 3)
     let scPair := evalSCVarianceGap RatQ.one (mkRatQ 7 9) (mkRatQ 1 2)
     RatQ.eqv vUnit (RatQ.ofInt 9) ∧
     ¬ RatQ.eqv vBad (RatQ.ofInt 9) ∧
     RatQ.eqv scPair.1 (mkRatQ 25 9) ∧
     RatQ.lt RatQ.one scPair.1) :=
  ⟨cs4_non_nested_pt_without_sc,
   cs4_non_nested_sc_without_pt,
   cs6_concrete_sc_only_asymmetry_witness,
   cs8_uniform_alpha_diverges_witness,
   cs9_forbidden_donor_sign_flip_witness,
   cs10_two_point_bw_witness,
   cs10_concrete_bootstrap_and_shortfall_witness⟩

/-- `ConstellationCore.WireJson` golden-vector LF hygiene theorem (zero axioms `[]`). -/
theorem causalsynthcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (escapeJsonChars cs) = true :=
  escapeJsonChars_noRawCrLf cs

end CausalSynthCert.Compositional
