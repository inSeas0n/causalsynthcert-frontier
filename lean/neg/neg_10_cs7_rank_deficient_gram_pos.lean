/-
  neg_10_cs7_rank_deficient_gram_pos.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-7 false claim: collinear donor columns have strictly positive Gram determinant `det(M'M) > 0`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.lt RatQ.zero
      (evalGram2x2Weights
        [RatQ.one, RatQ.ofInt 2, RatQ.ofInt 3]
        [RatQ.ofInt 2, RatQ.ofInt 4, RatQ.ofInt 6]
        [RatQ.ofInt 3, RatQ.ofInt 6, RatQ.ofInt 9]).1 := by
  decide
