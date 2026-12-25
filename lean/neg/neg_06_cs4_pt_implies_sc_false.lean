/-
  neg_06_cs4_pt_implies_sc_false.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-4 false claim: `ptOnlyStratum` (where PT holds) satisfies `SyntheticControlHold` with `halfWeights`.
-/
import CausalSynthCert

open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID

example : SyntheticControlHold ptOnlyStratum halfWeights := by
  unfold SyntheticControlHold AffineWeights
  decide
