/-
  neg_08_cs5_second_order_rm_zero.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-5 false claim: simultaneous `(r, m_Delta)` perturbation has zero second-order remainder.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalSecondOrderRMList (mkRatQ 1 2) [mkRatQ 1 3, mkRatQ 1 3] [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.zero])
      RatQ.zero := by
  decide
