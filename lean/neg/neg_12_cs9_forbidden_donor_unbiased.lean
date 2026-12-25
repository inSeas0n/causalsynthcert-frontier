/-
  neg_12_cs9_forbidden_donor_unbiased.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-9 false claim: staggered DiD-SC including an already-treated donor (`tau_Delta = +3`) recovers ATT `+1`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalStaggeredPhiContam (RatQ.ofInt 4) RatQ.one RatQ.zero
        [mkRatQ 1 2, mkRatQ 1 2] [RatQ.zero, RatQ.ofInt 6] [RatQ.zero, RatQ.ofInt 2]
        [RatQ.ofInt 3, RatQ.zero] [RatQ.zero, RatQ.zero])
      RatQ.one := by
  decide
