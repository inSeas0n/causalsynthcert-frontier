/-
  CausalSynthCert — Root Aggregator Module (Palomar `solution_module`)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formally certifies all 5 pillars (CS-1..CS-10) of Sun, Xie & Zhang (arXiv:2503.11375),
  "Difference-in-Differences Meets Synthetic Control: Doubly Robust Identification and Estimation".
-/
import Vendor.ConstellationCoreSingle
import CausalSynthCert.Types
import CausalSynthCert.RatQBridge
import CausalSynthCert.Spec.CoreSpec
import CausalSynthCert.Spec.VectorSchema
import CausalSynthCert.DoublyRobustID
import CausalSynthCert.NeymanAsymmetry
import CausalSynthCert.GramAndSDiD
import CausalSynthCert.RCSAndStaggered
import CausalSynthCert.MultiplierBootstrap
import CausalSynthCert.Compositional
