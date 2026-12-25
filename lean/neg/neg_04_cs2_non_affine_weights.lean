/-
  neg_04_cs2_non_affine_weights.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-2 false claim: non-affine weights (`w2 + w3 = 3/2 != 1`) still cancel misspecified `m_tilde = 5`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 3) RatQ.zero (RatQ.ofInt 5)
        [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, mkRatQ 1 2]
        [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero])
      (RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 3) RatQ.one)) := by
  decide
