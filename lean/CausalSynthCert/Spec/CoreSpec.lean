/-
  CausalSynthCert.Spec.CoreSpec — Tier-1 Normative Specification Surface (`<= 5.0%` Project LOC)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Defines independent mathematical specifications for the 5-pillar CausalSynthCert tower
  grounded in Sun, Xie & Zhang (arXiv:2503.11375):
    P1 (CS-1..CS-4): Doubly robust identification, exact bias decomposition & PT/SC non-nestedness
    P2 (CS-5..CS-6): 3-way PT Gateaux Neyman orthogonality vs. SC linear-in-v_Delta asymmetry
    P3 (CS-7..CS-8): Gram M'M exact weight recovery & SDiD/ASC temporal-weight reduction
    P4 (CS-9):       RCS phi_rc & staggered fixed-donor phi^{g,e} DR ID + forbidden-donor trap
    P5 (CS-10):      Assumption BW multiplier variance invariance, SC shortfall & diagnostic gate
-/
import Vendor.ConstellationCoreSingle
import CausalSynthCert.Types

namespace CausalSynthCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- Affine synthetic-control weight normalization `sum_g w_g(x) = 1`. -/
def AffineWeights {nG : Nat} (w : Fin nG → RatQ) : Prop :=
  RatQ.eqv (sumFinRatQ w) RatQ.one

/-- Exact propensity-ratio specification `r_{1,g}(x) * p_g(x) = p_1(x)`. -/
def TruePropensityRatio {nG : Nat} (s : PanelStratum nG) (r : Fin nG → RatQ) : Prop :=
  ∀ g : Fin nG, RatQ.eqv (RatQ.mul (r g) (s.pDonor g)) s.p1

/-- Assumption PT (Sec. 2.2): All groups share common untreated trend `m_Delta(x)`. -/
def ParallelTrendsHold {nG : Nat} (s : PanelStratum nG) (mDelta : RatQ) : Prop :=
  RatQ.eqv s.delta1Untreated mDelta ∧ ∀ g : Fin nG, RatQ.eqv (s.deltaDonor g) mDelta

/-- Assumption SC (Sec. 2.2, Eq. 1): Treated untreated pre & post means match weighted donors. -/
def SyntheticControlHold {nG : Nat} (s : PanelStratum nG) (w : Fin nG → RatQ) : Prop :=
  AffineWeights w ∧
  RatQ.eqv s.mu1Pre (sumFinRatQ (fun g => RatQ.mul (w g) (s.muDonorPre g))) ∧
  RatQ.eqv s.mu1Post0 (sumFinRatQ (fun g => RatQ.mul (w g) (s.muDonorPost g)))

/-- Unbiased stratum ATT identification: `E[pi_1 * phi | X] = p_1 * theta(x)`. -/
def IdentifiesATT {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) : Prop :=
  RatQ.eqv (expectedPi1Phi s nu) (RatQ.mul s.p1 s.theta)

/-- P2 (CS-5, Thm. 2): Complete 3-way Gateaux Neyman orthogonality at truth. -/
def ThreeWayNeymanOrthogonal {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) : Prop :=
  (∀ dm : RatQ, RatQ.eqv (gateauxDerivM s nu dm) RatQ.zero) ∧
  (∀ dr : Fin nG → RatQ, RatQ.eqv (gateauxDerivR s nu dr) RatQ.zero) ∧
  (∀ dw : Fin nG → RatQ, RatQ.eqv (sumFinRatQ dw) RatQ.zero →
    RatQ.eqv (gateauxDerivW s nu dw) RatQ.zero)

/-- P3 (CS-7, Eqs. 10-11): Exact `2 x 2` Gram normal-equation recovery `G w0 = M^T m1`. -/
def GramNormalEq2x2 (g11 g12 g22 rhs1 rhs2 w2 w3 : RatQ) : Prop :=
  RatQ.eqv (RatQ.add (RatQ.mul g11 w2) (RatQ.mul g12 w3)) rhs1 ∧
  RatQ.eqv (RatQ.add (RatQ.mul g12 w2) (RatQ.mul g22 w3)) rhs2

/-- P4 (CS-9, Cor. 9): Fixed untreated donor pool `D_{g, eBar}` exclusion invariant. -/
def ValidFixedDonorPool {nD : Nat} (sc : StaggeredCohort nD) : Prop :=
  sc.eventE ≤ sc.eBar ∧
  (∀ g : Fin nD, sc.adoptTime + sc.eBar < sc.donorAdoptTimes g) ∧
  (∀ g : Fin nD, RatQ.eqv (sc.donorTauPost g) RatQ.zero ∧ RatQ.eqv (sc.donorTauPre g) RatQ.zero)

/-- P5 (CS-10, Assump. BW): Multiplier weight moment contract `E*[W] = 1, Var*(W) = 1`. -/
def AssumpBWMoments {k : Nat} (d : MultiplierDist k) : Prop :=
  RatQ.eqv (sumFinRatQ d.prob) RatQ.one ∧
  RatQ.eqv d.mean RatQ.one ∧
  RatQ.eqv d.varAroundOne RatQ.one

/-- Fail-closed empirical conditioning & local-support diagnostic contract (Thm. 3(iii), Calonico 2019). -/
def DiagnosticGateSpec (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) : Prop :=
  21 ≤ nLoc ∧
  RatQ.lt RatQ.zero kappa ∧
  RatQ.le kappa kappaMax ∧
  RatQ.lt RatQ.zero pFloor ∧
  RatQ.le pFloor minP

end CausalSynthCert.Spec
