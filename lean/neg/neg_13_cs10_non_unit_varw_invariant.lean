/-
  neg_13_cs10_non_unit_varw_invariant.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-10 false claim: multiplier weights with `Var*(W) = 1/2 != 1` preserve conditional variance `psi^2`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv (evalBootstrapCondVar (mkRatQ 1 2) (RatQ.ofInt 3)) (RatQ.sq (RatQ.ofInt 3)) := by
  decide
