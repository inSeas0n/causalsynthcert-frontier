/-
  CausalSynthCert.Types — Finite Strata, RatQ Moments & Panel/RCS/Staggered Data Structures
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Formalizes the population-stratum moment objects of Sun, Xie & Zhang (arXiv:2503.11375):
    - Short micro-panel with 1 treated group (g=1) and nG donor groups (g=2..nG+1)
    - Repeated cross-sectional (RCS) stratum with time-share weights (lambda_T, lambda_{T-1})
    - Staggered adoption cohort with fixed untreated donor pool D_{g, eBar} and contamination terms
    - Multiplier bootstrap distribution & Gram / SDiD structures
-/
import Vendor.ConstellationCoreSingle

namespace CausalSynthCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg

/-- Conditional-mean panel stratum at covariate value `x` with `nG` donor groups. -/
structure PanelStratum (nG : Nat) where
  p1 : RatQ
  pDonor : Fin nG → RatQ
  mu1Post1 : RatQ
  mu1Post0 : RatQ
  mu1Pre : RatQ
  muDonorPost : Fin nG → RatQ
  muDonorPre : Fin nG → RatQ

/-- Nuisance tuple `(m_Delta, r_{1,g}, w_g)` evaluated at covariate value `x`. -/
structure NuisanceSpec (nG : Nat) where
  mDelta : RatQ
  rRatio : Fin nG → RatQ
  weights : Fin nG → RatQ

/-- True stratum-level ATT: `theta(x) = E[Y_T(1) - Y_T(0) | G = 1, X = x]`. -/
def PanelStratum.theta {nG : Nat} (s : PanelStratum nG) : RatQ :=
  RatQ.sub s.mu1Post1 s.mu1Post0

/-- Observed treated first difference `E[Y_T(1) - Y_{T-1}(0) | G = 1, X = x]`. -/
def PanelStratum.delta1Obs {nG : Nat} (s : PanelStratum nG) : RatQ :=
  RatQ.sub s.mu1Post1 s.mu1Pre

/-- Counterfactual untreated treated-group trend `E[Y_T(0) - Y_{T-1}(0) | G = 1, X = x]`. -/
def PanelStratum.delta1Untreated {nG : Nat} (s : PanelStratum nG) : RatQ :=
  RatQ.sub s.mu1Post0 s.mu1Pre

/-- Donor `g`'s untreated trend `E[Y_T(0) - Y_{T-1}(0) | G = g, X = x]`. -/
def PanelStratum.deltaDonor {nG : Nat} (s : PanelStratum nG) (g : Fin nG) : RatQ :=
  RatQ.sub (s.muDonorPost g) (s.muDonorPre g)

/-- Parallel-trends deviation `v_{Delta,g}(x) = mu_{g,Delta}(x) - m_Delta(x)` (Theorem 3). -/
def PanelStratum.vDelta {nG : Nat} (s : PanelStratum nG) (mDelta : RatQ) (g : Fin nG) : RatQ :=
  RatQ.sub (s.deltaDonor g) mDelta

/-- True propensity ratios `r_{1,g}(x) = p_1(x) / p_g(x)` under Overlap (`p_g(x) > 0`). -/
def PanelStratum.trueRatios {nG : Nat} (s : PanelStratum nG)
    (hp : ∀ g : Fin nG, RatQ.lt RatQ.zero (s.pDonor g)) : Fin nG → RatQ :=
  fun g => RatQ.divPos s.p1 (s.pDonor g) (hp g)

/-- Conditional moment `E[pi_1 * phi(S; m_Delta, r, w; pi_1) | X = x]` (Eq. 2). -/
def expectedPi1Phi {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) : RatQ :=
  RatQ.sub
    (RatQ.mul s.p1 (RatQ.sub s.delta1Obs nu.mDelta))
    (sumFinRatQ (fun g =>
      RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g))
               (RatQ.mul (s.pDonor g) (RatQ.sub (s.deltaDonor g) nu.mDelta))))

/-- Exact first-order Gateaux derivative of `E[pi_1 * phi | X]` along `dm`. -/
def gateauxDerivM {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG) (dm : RatQ) : RatQ :=
  RatQ.neg (RatQ.mul
    (RatQ.sub s.p1 (sumFinRatQ (fun g =>
      RatQ.mul (RatQ.mul (nu.weights g) (nu.rRatio g)) (s.pDonor g))))
    dm)

/-- Exact first-order Gateaux derivative of `E[pi_1 * phi | X]` along `dr`. -/
def gateauxDerivR {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (dr : Fin nG → RatQ) : RatQ :=
  RatQ.neg (sumFinRatQ (fun g =>
    RatQ.mul (RatQ.mul (nu.weights g) (dr g))
             (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))

/-- Exact first-order Gateaux derivative of `E[pi_1 * phi | X]` along `dw`. -/
def gateauxDerivW {nG : Nat} (s : PanelStratum nG) (nu : NuisanceSpec nG)
    (dw : Fin nG → RatQ) : RatQ :=
  RatQ.neg (sumFinRatQ (fun g =>
    RatQ.mul (RatQ.mul (dw g) (nu.rRatio g))
             (RatQ.mul (s.pDonor g) (s.vDelta nu.mDelta g))))

/-- Repeated cross-sectional (RCS) stratum under Assumptions RCS and TI (Section 4, Cor. 5). -/
structure RCSStratum (nG : Nat) where
  panel : PanelStratum nG
  lamPost : RatQ
  lamPre : RatQ
  hLamPost : RatQ.lt RatQ.zero lamPost
  hLamPre : RatQ.lt RatQ.zero lamPre

/-- RCS effective outcome nuisance `m_rc(x) = mu_{G!=1,T}/lambda_T - mu_{G!=1,T-1}/lambda_{T-1}`. -/
def RCSStratum.effectiveMDelta {nG : Nat} (rc : RCSStratum nG)
    (muPostTilde muPreTilde : RatQ) : RatQ :=
  RatQ.sub (RatQ.divPos muPostTilde rc.lamPost rc.hLamPost)
           (RatQ.divPos muPreTilde rc.lamPre rc.hLamPre)

/-- Expected scaled RCS moment `E[pi_1 * phi_rc | X = x]` under TI (Cor. 5). -/
def expectedPi1PhiRC {nG : Nat} (rc : RCSStratum nG)
    (muPostTilde muPreTilde : RatQ) (r w : Fin nG → RatQ) : RatQ :=
  let mRc := rc.effectiveMDelta muPostTilde muPreTilde
  let d1Rc := RatQ.sub
    (RatQ.divPos (RatQ.mul rc.lamPost rc.panel.mu1Post1) rc.lamPost rc.hLamPost)
    (RatQ.divPos (RatQ.mul rc.lamPre rc.panel.mu1Pre) rc.lamPre rc.hLamPre)
  let dDonorRc : Fin nG → RatQ := fun g =>
    RatQ.sub
      (RatQ.divPos (RatQ.mul rc.lamPost (rc.panel.muDonorPost g)) rc.lamPost rc.hLamPost)
      (RatQ.divPos (RatQ.mul rc.lamPre (rc.panel.muDonorPre g)) rc.lamPre rc.hLamPre)
  RatQ.sub
    (RatQ.mul rc.panel.p1 (RatQ.sub d1Rc mRc))
    (sumFinRatQ (fun g =>
      RatQ.mul (RatQ.mul (w g) (r g))
               (RatQ.mul (rc.panel.pDonor g) (RatQ.sub (dDonorRc g) mRc))))

/-- Staggered adoption cohort with optional donor dynamic treatment contamination (Sec. 5, Cor. 9). -/
structure StaggeredCohort (nD : Nat) where
  adoptTime : Nat
  eventE : Nat
  eBar : Nat
  donorAdoptTimes : Fin nD → Nat
  stratum : PanelStratum nD
  donorTauPost : Fin nD → RatQ
  donorTauPre : Fin nD → RatQ

/-- Observed staggered panel stratum incorporating any donor treatment effects `tau_{g',t}`. -/
def StaggeredCohort.observedStratum {nD : Nat} (sc : StaggeredCohort nD) : PanelStratum nD :=
  { p1 := sc.stratum.p1
    pDonor := sc.stratum.pDonor
    mu1Post1 := sc.stratum.mu1Post1
    mu1Post0 := sc.stratum.mu1Post0
    mu1Pre := sc.stratum.mu1Pre
    muDonorPost := fun g => RatQ.add (sc.stratum.muDonorPost g) (sc.donorTauPost g)
    muDonorPre := fun g => RatQ.add (sc.stratum.muDonorPre g) (sc.donorTauPre g) }

/-- Donor `g'`'s dynamic treatment-effect change `tau_{g', gamma(g)+e} - tau_{g', gamma(g)-1}`. -/
def StaggeredCohort.donorTauDelta {nD : Nat} (sc : StaggeredCohort nD) (g : Fin nD) : RatQ :=
  RatQ.sub (sc.donorTauPost g) (sc.donorTauPre g)

/-- Expected scaled staggered moment `E[pi_g * phi^{g,e} | X = x]`. -/
def expectedPiGPhiStaggered {nD : Nat} (sc : StaggeredCohort nD) (nu : NuisanceSpec nD) : RatQ :=
  expectedPi1Phi sc.observedStratum nu

/-- Finite discrete multiplier bootstrap weight distribution `{ (prob_k, weight_k) }`. -/
structure MultiplierDist (k : Nat) where
  prob : Fin k → RatQ
  weight : Fin k → RatQ

/-- Mean `E*[W]` of a finite discrete multiplier weight distribution. -/
def MultiplierDist.mean {k : Nat} (d : MultiplierDist k) : RatQ :=
  sumFinRatQ (fun j => RatQ.mul (d.prob j) (d.weight j))

/-- Variance `Var*(W) = E*[(W - 1)^2]` centered at `1` (Assumption BW). -/
def MultiplierDist.varAroundOne {k : Nat} (d : MultiplierDist k) : RatQ :=
  sumFinRatQ (fun j => RatQ.mul (d.prob j) (RatQ.sq (RatQ.sub (d.weight j) RatQ.one)))

/-- Conditional multiplier variance `E*[((W - 1) * psi)^2]`. -/
def MultiplierDist.condBootVar {k : Nat} (d : MultiplierDist k) (psi : RatQ) : RatQ :=
  sumFinRatQ (fun j => RatQ.mul (d.prob j) (RatQ.sq (RatQ.mul (RatQ.sub (d.weight j) RatQ.one) psi)))

end CausalSynthCert
