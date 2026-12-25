/-
  neg_03_cs1_broken_pt_treated.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-1 false claim: violating treated-group PT (`mu1_0 - mu1_pre = 2 != 1`) still identifies ATT.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 4) RatQ.zero RatQ.one
        [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
        [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero])
      (RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 4) (RatQ.ofInt 2))) := by
  decide
