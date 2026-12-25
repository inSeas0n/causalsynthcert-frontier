/-
  neg_02_custom_axiom_caught.lean — Negative Control (MUST FAIL `rc = 1` via `#guard_msgs`)
  Intended violation: injecting an unauthorized custom `axiom` trips `#guard_msgs` axiom auditing.
-/
import CausalSynthCert

axiom forged_causal_oracle : False

theorem neg_02_uses_forged_axiom : True := by
  have _ := forged_causal_oracle
  exact trivial

/-- info: 'neg_02_uses_forged_axiom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms neg_02_uses_forged_axiom
