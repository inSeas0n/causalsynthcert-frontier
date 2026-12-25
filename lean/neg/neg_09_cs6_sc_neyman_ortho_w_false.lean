/-
  neg_09_cs6_sc_neyman_ortho_w_false.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-6 false claim: weight Gateaux derivative vanishes under SC-only when `v_2 != v_3`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    RatQ.eqv
      (evalGateauxWList (RatQ.ofInt 2) [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one]
        [RatQ.zero, RatQ.ofInt 4] [RatQ.one, RatQ.neg RatQ.one])
      RatQ.zero := by
  decide
