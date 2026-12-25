/-
  neg_07_cs4_sc_implies_pt_false.lean — Negative Kernel-Refutation Control (MUST FAIL `rc = 1`)
  CS-4 false claim: `scOnlyStratum` (where SC holds) satisfies `ParallelTrendsHold` for `m_Delta = 2`.
-/
import CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open CausalSynthCert.Spec
open CausalSynthCert.DoublyRobustID

example : RatQ.eqv (scOnlyStratum.deltaDonor ⟨0, by decide⟩) (RatQ.ofInt 2) := by
  decide
