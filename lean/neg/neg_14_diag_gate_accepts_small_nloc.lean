/-
  neg_14_diag_gate_accepts_small_nloc.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  False claim: empirical diagnostic gate accepts `n_loc = 20 < 21` (Calonico et al. 2019 floor).
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec

example :
    checkDiagnosticGate 20 (RatQ.ofInt 10) (RatQ.ofInt 100) (mkRatQ 1 5) (mkRatQ 1 20) = true := by
  decide
