/-
  neg_11_cs8_uniform_alpha_equals_didsc.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-8 false claim: SDiD with uniform temporal weights `(1/2, 1/2)` equals DiD-SC on non-flat pre-trends.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalSDiDNoCovT3 (RatQ.ofInt 0) (RatQ.ofInt 4) (RatQ.ofInt 6)
        (mkRatQ 1 2) (mkRatQ 1 2) [mkRatQ 1 2, mkRatQ 1 2]
        [RatQ.zero, RatQ.zero] [RatQ.zero, RatQ.zero] [RatQ.one, RatQ.one])
      (evalDiDSCNoCov (RatQ.ofInt 6) (RatQ.ofInt 4) (RatQ.ofInt 7)
        [mkRatQ 1 2, mkRatQ 1 2] [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero]) := by
  decide
