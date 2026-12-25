/-
  CausalSynthCert.MultiplierBootstrap — Pillar 5: Assumption BW Invariance & SC Shortfall
  Covers Law CS-10 (Sun, Xie & Zhang, arXiv:2503.11375, Sec. 3.2, Assump. BW & Thm. 4).
  Proves exact conditional multiplier variance invariance, unit-variance witness, non-unit
  distortion counterexample, and strict SC fixed-nuisance variance shortfall V_SC > V_PT.
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
-/
import CausalSynthCert.RatQBridge
import CausalSynthCert.Spec.CoreSpec
import CausalSynthCert.Spec.VectorSchema

namespace CausalSynthCert.MultiplierBootstrap

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open CausalSynthCert
open CausalSynthCert.RatQBridge
open CausalSynthCert.Spec

/-! ### CS-10 Part A (Assump. BW & Thm. 4): Exact Conditional Variance Invariance -/

/-- Exact factorization: for ANY finite multiplier weight distribution `d` and influence score `psi`,
    `E*[((W - 1) * psi)^2] = Var*(W) * psi^2`. -/
theorem cs10_multiplier_cond_var_factorization {k : Nat} (d : MultiplierDist k) (psi : RatQ) :
    RatQ.eqv (d.condBootVar psi) (RatQ.mul d.varAroundOne (RatQ.sq psi)) := by
  unfold MultiplierDist.condBootVar MultiplierDist.varAroundOne
  have hterm : ∀ j : Fin k,
      RatQ.eqv
        (RatQ.mul (d.prob j) (RatQ.sq (RatQ.mul (RatQ.sub (d.weight j) RatQ.one) psi)))
        (RatQ.mul (RatQ.mul (d.prob j) (RatQ.sq (RatQ.sub (d.weight j) RatQ.one))) (RatQ.sq psi)) := by
    intro j
    have hsq : RatQ.eqv
        (RatQ.sq (RatQ.mul (RatQ.sub (d.weight j) RatQ.one) psi))
        (RatQ.mul (RatQ.sq (RatQ.sub (d.weight j) RatQ.one)) (RatQ.sq psi)) := by
      unfold RatQ.sq
      have s1 := csRatMulAssoc (RatQ.sub (d.weight j) RatQ.one) psi
        (RatQ.mul (RatQ.sub (d.weight j) RatQ.one) psi)
      have s2 := csRatMulCongr (RatQ.eqv_refl (RatQ.sub (d.weight j) RatQ.one))
        (csRatMulLeftComm psi (RatQ.sub (d.weight j) RatQ.one) psi)
      have s3 := RatQ.eqv_symm (csRatMulAssoc (RatQ.sub (d.weight j) RatQ.one)
        (RatQ.sub (d.weight j) RatQ.one) (RatQ.mul psi psi))
      exact RatQ.eqv_trans (RatQ.eqv_trans s1 s2) s3
    exact RatQ.eqv_trans (csRatMulCongr (RatQ.eqv_refl (d.prob j)) hsq)
      (RatQ.eqv_symm (csRatMulAssoc (d.prob j) _ (RatQ.sq psi)))
  exact RatQ.eqv_trans (csSumFinRatQ_congr hterm) (csSumFinRatQ_mul_right _ (RatQ.sq psi))

/-- CS-10 (Assumption BW exact invariance): when `E*[W] = 1` and `Var*(W) = 1`,
    conditional multiplier variance equals `psi^2` identically. -/
theorem cs10_assump_bw_variance_invariance {k : Nat} (d : MultiplierDist k) (psi : RatQ)
    (hbw : AssumpBWMoments d) :
    RatQ.eqv (d.condBootVar psi) (RatQ.sq psi) :=
  RatQ.eqv_trans (cs10_multiplier_cond_var_factorization d psi)
    (RatQ.eqv_trans (csRatMulCongr hbw.2.2 (RatQ.eqv_refl (RatQ.sq psi))) (csRatOneMul (RatQ.sq psi)))

/-- CS-10 non-unit multiplier variance distortion: whenever `Var*(W) != 1` and `psi != 0`,
    `E*[((W - 1) * psi)^2]` strictly disagrees with `psi^2`. -/
theorem cs10_non_unit_multiplier_distorts_variance {k : Nat} (d : MultiplierDist k) (psi : RatQ)
    (hBadVar : ¬ RatQ.eqv d.varAroundOne RatQ.one) (hPsiNe : ¬ RatQ.eqv psi RatQ.zero) :
    ¬ RatQ.eqv (d.condBootVar psi) (RatQ.sq psi) := by
  intro heq
  have h1 : RatQ.eqv (RatQ.mul d.varAroundOne (RatQ.sq psi)) (RatQ.mul RatQ.one (RatQ.sq psi)) :=
    RatQ.eqv_trans (RatQ.eqv_symm (cs10_multiplier_cond_var_factorization d psi))
      (RatQ.eqv_trans heq (RatQ.eqv_symm (csRatOneMul (RatQ.sq psi))))
  have hpsi2Pos := csRatSqPosOfNeZero hPsiNe
  exact hBadVar (csRatMulCancelRightPos hpsi2Pos h1)

/-- Constructive unit-variance 2-point multiplier distribution `W in {0, 2}` with probs `(1/2, 1/2)`. -/
def twoPointBWDist : MultiplierDist 2 :=
  { prob := fun _ => mkRatQ 1 2
    weight := fun j => match j.val with | 0 => RatQ.zero | _ => RatQ.ofInt 2 }

theorem cs10_two_point_bw_witness : AssumpBWMoments twoPointBWDist := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-! ### CS-10 Part B (Thm. 3 & Sec. 3.2): SC Fixed-Nuisance Variance Shortfall (`V_SC > V_PT`) -/

/-- Exact finite-sample quadratic variance expansion:
    `sum_i (psiPT_i + psiAdj_i)^2 = sum_i psiPT_i^2 + sum_i psiAdj_i^2 + 2 * sum_i psiPT_i * psiAdj_i`. -/
theorem cs10_finite_sample_variance_expansion {n : Nat} (psiPT psiAdj : Fin n → RatQ) :
    RatQ.eqv
      (sumFinRatQ (fun i => RatQ.sq (RatQ.add (psiPT i) (psiAdj i))))
      (RatQ.add
        (sumFinRatQ (fun i => RatQ.sq (psiPT i)))
        (RatQ.add
          (sumFinRatQ (fun i => RatQ.sq (psiAdj i)))
          (RatQ.mul (RatQ.ofInt 2) (sumFinRatQ (fun i => RatQ.mul (psiPT i) (psiAdj i)))))) := by
  have hterm : ∀ i : Fin n,
      RatQ.eqv
        (RatQ.sq (RatQ.add (psiPT i) (psiAdj i)))
        (RatQ.add (RatQ.sq (psiPT i))
          (RatQ.add (RatQ.sq (psiAdj i)) (RatQ.mul (RatQ.ofInt 2) (RatQ.mul (psiPT i) (psiAdj i))))) := by
    intro i
    let a := psiPT i
    let b := psiAdj i
    unfold RatQ.sq
    have e1 := csRatAddMul a b (RatQ.add a b)
    have e2 := csRatAddCongr (csRatMulAdd a a b) (csRatMulAdd b a b)
    have e3 := csRatAddSwap (RatQ.mul a a) (RatQ.mul a b) (RatQ.mul b a) (RatQ.mul b b)
    have h2ab : RatQ.eqv (RatQ.add (RatQ.mul a b) (RatQ.mul b a)) (RatQ.mul (RatQ.ofInt 2) (RatQ.mul a b)) := by
      have s1 := csRatAddCongr (RatQ.eqv_refl (RatQ.mul a b)) (RatQ.mul_comm_eqv b a)
      have s2 : RatQ.eqv (RatQ.add (RatQ.mul a b) (RatQ.mul a b))
                         (RatQ.mul (RatQ.add RatQ.one RatQ.one) (RatQ.mul a b)) :=
        RatQ.eqv_symm (RatQ.eqv_trans (csRatAddMul RatQ.one RatQ.one (RatQ.mul a b))
          (csRatAddCongr (csRatOneMul _) (csRatOneMul _)))
      have h11 : RatQ.eqv (RatQ.add RatQ.one RatQ.one) (RatQ.ofInt 2) := by decide
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (csRatMulCongr h11 (RatQ.eqv_refl _)))
    have e4 : RatQ.eqv
        (RatQ.add (RatQ.add (RatQ.mul a a) (RatQ.mul b a)) (RatQ.add (RatQ.mul a b) (RatQ.mul b b)))
        (RatQ.add (RatQ.mul a a) (RatQ.add (RatQ.mul b b) (RatQ.add (RatQ.mul a b) (RatQ.mul b a)))) := by
      have r1 := csRatAddAssoc (RatQ.mul a a) (RatQ.mul b a) (RatQ.add (RatQ.mul a b) (RatQ.mul b b))
      have r2 := csRatAddCongr (RatQ.eqv_refl (RatQ.mul a a))
        (RatQ.eqv_trans
          (csRatAddCongr (RatQ.eqv_refl (RatQ.mul b a)) (RatQ.add_comm_eqv (RatQ.mul a b) (RatQ.mul b b)))
          (csRatAddLeftComm (RatQ.mul b a) (RatQ.mul b b) (RatQ.mul a b)))
      have r3 := csRatAddCongr (RatQ.eqv_refl (RatQ.mul a a))
        (csRatAddCongr (RatQ.eqv_refl (RatQ.mul b b)) (RatQ.add_comm_eqv (RatQ.mul b a) (RatQ.mul a b)))
      exact RatQ.eqv_trans r1 (RatQ.eqv_trans r2 r3)
    exact RatQ.eqv_trans e1 (RatQ.eqv_trans e2 (RatQ.eqv_trans e3
      (RatQ.eqv_trans e4 (csRatAddCongr (RatQ.eqv_refl _) (csRatAddCongr (RatQ.eqv_refl _) h2ab)))))
  have s1 := csSumFinRatQ_congr hterm
  have s2 := csSumFinRatQ_add (fun i => RatQ.sq (psiPT i))
    (fun i => RatQ.add (RatQ.sq (psiAdj i)) (RatQ.mul (RatQ.ofInt 2) (RatQ.mul (psiPT i) (psiAdj i))))
  have s3 := csSumFinRatQ_add (fun i => RatQ.sq (psiAdj i))
    (fun i => RatQ.mul (RatQ.ofInt 2) (RatQ.mul (psiPT i) (psiAdj i)))
  have s4 := csSumFinRatQ_mul_left (RatQ.ofInt 2) (fun i => RatQ.mul (psiPT i) (psiAdj i))
  exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2
    (csRatAddCongr (RatQ.eqv_refl _) (RatQ.eqv_trans s3 (csRatAddCongr (RatQ.eqv_refl _) s4))))

/-- CS-10 strict fixed-nuisance variance shortfall:
    When first-stage adjustment variance `vAdj > 0` and `covPTAdj >= 0`,
    full SC variance `vSC = vPT + vAdj + 2*covPTAdj` strictly exceeds fixed-nuisance `vPT`. -/
theorem cs10_sc_fixed_nuisance_strict_shortfall (vPT vAdj covPTAdj : RatQ)
    (hAdjPos : RatQ.lt RatQ.zero vAdj) (hCovNonneg : RatQ.le RatQ.zero covPTAdj) :
    let vSC := RatQ.add vPT (RatQ.add vAdj (RatQ.mul (RatQ.ofInt 2) covPTAdj))
    RatQ.lt vPT vSC := by
  intro vSC
  have h2Pos : RatQ.le RatQ.zero (RatQ.ofInt 2) := by decide
  have h2CovNonneg : RatQ.le RatQ.zero (RatQ.mul (RatQ.ofInt 2) covPTAdj) := by
    have hm := RatQ.mul_le_mul_of_nonneg_left hCovNonneg h2Pos
    exact csRatLeCongr (csRatMulZero (RatQ.ofInt 2)) (RatQ.eqv_refl _) hm
  have hGapPos : RatQ.lt RatQ.zero (RatQ.add vAdj (RatQ.mul (RatQ.ofInt 2) covPTAdj)) := by
    have h1 := csRatAddLtAddLe h2CovNonneg hAdjPos
    exact csRatLtCongr (csRatAddZero RatQ.zero) (RatQ.add_comm_eqv _ _) h1
  have hAdd := csRatAddLtAddLeft (c := vPT) hGapPos
  exact csRatLtCongr (csRatAddZero vPT) (RatQ.eqv_refl vSC) hAdd

/-- When `psiAdj = 0` (i.e., `v_Delta = 0` under PT), `V_SC` reduces identically to `V_PT`. -/
theorem cs10_sc_reduces_to_pt_when_adj_zero (vPT : RatQ) :
    RatQ.eqv (RatQ.add vPT (RatQ.add RatQ.zero (RatQ.mul (RatQ.ofInt 2) RatQ.zero))) vPT := by
  have h1 := RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl RatQ.zero) (csRatMulZero (RatQ.ofInt 2)))
    (csRatAddZero RatQ.zero)
  exact RatQ.eqv_trans (csRatAddCongr (RatQ.eqv_refl vPT) h1) (csRatAddZero vPT)

/-- Concrete CS-10 witness: non-unit multiplier `varW = 1/2` distorts variance, while
    SC first-stage adjustment `vAdj = 7/9, cov = 1/2` yields `V_SC = 25/9 > 1 = V_PT`. -/
theorem cs10_concrete_bootstrap_and_shortfall_witness :
    let vUnit := evalBootstrapCondVar RatQ.one (RatQ.ofInt 3)
    let vBad := evalBootstrapCondVar (mkRatQ 1 2) (RatQ.ofInt 3)
    let scPair := evalSCVarianceGap RatQ.one (mkRatQ 7 9) (mkRatQ 1 2)
    RatQ.eqv vUnit (RatQ.ofInt 9) ∧
    ¬ RatQ.eqv vBad (RatQ.ofInt 9) ∧
    RatQ.eqv scPair.1 (mkRatQ 25 9) ∧
    RatQ.lt RatQ.one scPair.1 := by
  decide

end CausalSynthCert.MultiplierBootstrap
