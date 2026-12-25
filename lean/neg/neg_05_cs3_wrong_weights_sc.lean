/-
  neg_05_cs3_wrong_weights_sc.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-3 false claim: misspecified weights `(1, 0)` still identify ATT under SC-only when PT fails.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 5) RatQ.one RatQ.zero
        [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [RatQ.one, RatQ.zero]
        [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2])
      (RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 5) (RatQ.ofInt 3))) := by
  decide
