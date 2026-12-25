/-
  neg_01_sorry_rejected.lean — Negative Control (MUST FAIL `rc = 1` under `-Dwarn.sorry=true -DwarningAsError=true`)
  Intended violation: incomplete proof using `sorry` on a false ATT identification claim.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

theorem neg_01_forged_pt_identification :
    RatQ.eqv
      (evalExpectedPi1PhiList (mkRatQ 1 3) (RatQ.ofInt 4) RatQ.zero RatQ.one
        [mkRatQ 1 3, mkRatQ 1 3] [RatQ.one, RatQ.one] [mkRatQ 1 2, mkRatQ 1 2]
        [RatQ.one, RatQ.one] [RatQ.zero, RatQ.zero])
      (RatQ.mul (mkRatQ 1 3) (RatQ.sub (RatQ.ofInt 4) (RatQ.ofInt 2))) := by
  sorry
