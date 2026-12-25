/-
  CausalSynthCert.Spec.VectorSchema — Tier-2 Executable Rational Evaluators & WireJson Schemas
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorry, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Provides exact `RatQ` executable models mirrored 1:1 by `python/verify_parity.py`
  and serialized deterministically via `ConstellationCore.WireJson` in `EmitGoldenVectors.lean`.
-/
import Vendor.ConstellationCoreSingle
import CausalSynthCert.Spec.CoreSpec

namespace CausalSynthCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.WireJson

/-- Construct an exact `RatQ` from `(num, den)`, clamping `den = 0` to `1`. -/
def mkRatQ (num : Int) (den : Nat) : RatQ :=
  match den with
  | 0 => RatQ.ofInt num
  | d + 1 => ⟨num, d + 1, Nat.succ_pos d⟩

/-- Exact canonical reduced `(num, den)` pair for JSON serialization (`gcd`-reduced, `den > 0`). -/
def reduceRatQ (x : RatQ) : Int × Nat :=
  let g : Nat := Nat.gcd x.num.natAbs x.den
  let g' : Nat := match g with | 0 => 1 | k + 1 => k + 1
  (x.num / (g' : Int), Nat.div x.den g')

/-- Serialize a reduced `RatQ` as `{"num": ..., "den": ...}` using `ConstellationCore.WireJson`. -/
def jRatQ (x : RatQ) : String :=
  let r := reduceRatQ x
  jObj [jField "num" (jInt r.1), jField "den" (jNat r.2)]

/-- Serialize a `List RatQ` via `ConstellationCore.WireJson`. -/
def jRatQList (xs : List RatQ) : String :=
  jArr (xs.map jRatQ)

/-- Exact `RatQ` sign classification (`-1`, `0`, `1`). -/
def ratQSignInt (x : RatQ) : Int :=
  if RatQ.bltRat x RatQ.zero then -1
  else if RatQ.bltRat RatQ.zero x then 1
  else 0

/-- Exact sum of a `List RatQ`. -/
def sumListRatQ : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (sumListRatQ xs)

/-- Exact dot product of two `List RatQ`s (single-arg structural recursion). -/
def dotListRatQ : List RatQ → List RatQ → RatQ
  | [], _ => RatQ.zero
  | a :: as, bs =>
    match bs with
    | [] => RatQ.zero
    | b :: bs' => RatQ.add (RatQ.mul a b) (dotListRatQ as bs')

/-- Exact elementwise difference of two `List RatQ`s. -/
def subListRatQ : List RatQ → List RatQ → List RatQ
  | [], _ => []
  | a :: as, bs =>
    match bs with
    | [] => []
    | b :: bs' => RatQ.sub a b :: subListRatQ as bs'

/-- Exact check that weights sum to `1`. -/
def checkAffineWeightsList (ws : List RatQ) : Bool :=
  RatQ.beqRat (sumListRatQ ws) RatQ.one

/-! ### Pillar 1 Executable Models (`CS-1..CS-4`): DiD-SC Moment & Exact Bias -/

/-- Exact scaled moment `E[pi_1 * phi | X]` over list-encoded donors. -/
def evalExpectedPi1PhiList
    (p1 mu1Post1 mu1Pre mDelta : RatQ)
    (pDonors rRatios ws muDPost muDPre : List RatQ) : RatQ :=
  let rec donorSum : List RatQ → List RatQ → List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _, _, _ => RatQ.zero
    | pg :: pgs, rs, ws', posts, pres =>
      match rs with
      | [] => RatQ.zero
      | rg :: rs' =>
        match ws' with
        | [] => RatQ.zero
        | wg :: ws'' =>
          match posts with
          | [] => RatQ.zero
          | yp :: posts' =>
            match pres with
            | [] => RatQ.zero
            | y0 :: pres' =>
              let term := RatQ.mul (RatQ.mul wg rg) (RatQ.mul pg (RatQ.sub (RatQ.sub yp y0) mDelta))
              RatQ.add term (donorSum pgs rs' ws'' posts' pres')
  RatQ.sub
    (RatQ.mul p1 (RatQ.sub (RatQ.sub mu1Post1 mu1Pre) mDelta))
    (donorSum pDonors rRatios ws muDPost muDPre)

/-- Exact bias formula `(mu1Post0 - mu1Pre) - sum_g w_g * (muDPost_g - muDPre_g)` (CS-4). -/
def evalExactBiasList (mu1Post0 mu1Pre : RatQ) (ws muDPost muDPre : List RatQ) : RatQ :=
  RatQ.sub (RatQ.sub mu1Post0 mu1Pre) (dotListRatQ ws (subListRatQ muDPost muDPre))

/-! ### Pillar 2 Executable Models (`CS-5..CS-6`): Gateaux Derivatives & Second-Order Remainder -/

/-- Exact Gateaux derivative `d/dm E[pi_1 * phi | X]` along `dm`. -/
def evalGateauxMList (p1 dm : RatQ) (pDonors rRatios ws : List RatQ) : RatQ :=
  let rec sumWRP : List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _ => RatQ.zero
    | pg :: pgs, rs, ws' =>
      match rs with
      | [] => RatQ.zero
      | rg :: rs' =>
        match ws' with
        | [] => RatQ.zero
        | wg :: ws'' =>
          RatQ.add (RatQ.mul (RatQ.mul wg rg) pg) (sumWRP pgs rs' ws'')
  RatQ.neg (RatQ.mul (RatQ.sub p1 (sumWRP pDonors rRatios ws)) dm)

/-- Exact Gateaux derivative `d/dr E[pi_1 * phi | X]` along `dr`. -/
def evalGateauxRList (mDelta : RatQ) (pDonors ws deltas drs : List RatQ) : RatQ :=
  let rec go : List RatQ → List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _, _ => RatQ.zero
    | pg :: pgs, ws', ds, drs' =>
      match ws' with
      | [] => RatQ.zero
      | wg :: ws'' =>
        match ds with
        | [] => RatQ.zero
        | dg :: ds' =>
          match drs' with
          | [] => RatQ.zero
          | drg :: drs'' =>
            let term := RatQ.mul (RatQ.mul wg drg) (RatQ.mul pg (RatQ.sub dg mDelta))
            RatQ.add term (go pgs ws'' ds' drs'')
  RatQ.neg (go pDonors ws deltas drs)

/-- Exact Gateaux derivative `d/dw E[pi_1 * phi | X]` along `dw`. -/
def evalGateauxWList (mDelta : RatQ) (pDonors rRatios deltas dws : List RatQ) : RatQ :=
  let rec go : List RatQ → List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _, _ => RatQ.zero
    | pg :: pgs, rs, ds, dws' =>
      match rs with
      | [] => RatQ.zero
      | rg :: rs' =>
        match ds with
        | [] => RatQ.zero
        | dg :: ds' =>
          match dws' with
          | [] => RatQ.zero
          | dwg :: dws'' =>
            let term := RatQ.mul (RatQ.mul dwg rg) (RatQ.mul pg (RatQ.sub dg mDelta))
            RatQ.add term (go pgs rs' ds' dws'')
  RatQ.neg (go pDonors rRatios deltas dws)

/-- Exact second-order cross remainder `(sum_g w_g * p_g * dr_g) * dm` (CS-5). -/
def evalSecondOrderRMList (dm : RatQ) (pDonors ws drs : List RatQ) : RatQ :=
  let rec go : List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _ => RatQ.zero
    | pg :: pgs, ws', drs' =>
      match ws' with
      | [] => RatQ.zero
      | wg :: ws'' =>
        match drs' with
        | [] => RatQ.zero
        | drg :: drs'' =>
          RatQ.add (RatQ.mul (RatQ.mul wg pg) drg) (go pgs ws'' drs'')
  RatQ.mul (go pDonors ws drs) dm

/-! ### Pillar 3 Executable Models (`CS-7..CS-8`): Gram Normal Equations & SDiD Reduction -/

/-- Exact 1D Gram OLS weight `w2 = (d' m1) / (d' d)` when `d' d > 0` (2 donors, `T-1` periods). -/
def evalGram1DWeight (colD m1Vec : List RatQ) : RatQ × RatQ :=
  let gram := dotListRatQ colD colD
  let rhs := dotListRatQ colD m1Vec
  if h : RatQ.lt RatQ.zero gram then
    let w2 := RatQ.divPos rhs gram h
    (w2, RatQ.sub RatQ.one w2)
  else
    (RatQ.zero, RatQ.one)

/-- Exact `2 x 2` Gram OLS weights `(w2, w3, w4 = 1 - w2 - w3)` when `det(M'M) > 0` (3 donors). -/
def evalGram2x2Weights (col1 col2 m1Vec : List RatQ) : RatQ × RatQ × RatQ × RatQ :=
  let g11 := dotListRatQ col1 col1
  let g12 := dotListRatQ col1 col2
  let g22 := dotListRatQ col2 col2
  let r1 := dotListRatQ col1 m1Vec
  let r2 := dotListRatQ col2 m1Vec
  let detG := RatQ.sub (RatQ.mul g11 g22) (RatQ.sq g12)
  if h : RatQ.lt RatQ.zero detG then
    let w2 := RatQ.divPos (RatQ.sub (RatQ.mul g22 r1) (RatQ.mul g12 r2)) detG h
    let w3 := RatQ.divPos (RatQ.sub (RatQ.mul g11 r2) (RatQ.mul g12 r1)) detG h
    let w4 := RatQ.sub RatQ.one (RatQ.add w2 w3)
    (detG, w2, w3, w4)
  else
    (detG, RatQ.zero, RatQ.zero, RatQ.one)

/-- No-covariate DiD-SC Eq. (4): `(y1Post - y1LastPre - m) - sum_g w_g (ygPost - ygLastPre - m)`. -/
def evalDiDSCNoCov (y1Post y1LastPre mDelta : RatQ) (ws yDPost yDLastPre : List RatQ) : RatQ :=
  let rec go : List RatQ → List RatQ → List RatQ → RatQ
    | [], _, _ => RatQ.zero
    | wg :: ws', posts, pres =>
      match posts with
      | [] => RatQ.zero
      | yp :: posts' =>
        match pres with
        | [] => RatQ.zero
        | y0 :: pres' =>
          RatQ.add (RatQ.mul wg (RatQ.sub (RatQ.sub yp y0) mDelta)) (go ws' posts' pres')
  RatQ.sub (RatQ.sub (RatQ.sub y1Post y1LastPre) mDelta) (go ws yDPost yDLastPre)

/-- No-covariate SDiD / ASC Eq. (5) for `T = 3` (2 pre-periods, temporal weights `a1, a2`). -/
def evalSDiDNoCovT3
    (y1_1 y1_2 y1_3 a1 a2 : RatQ)
    (ws yD1 yD2 yD3 : List RatQ) : RatQ :=
  let term1 := RatQ.sub y1_3 (dotListRatQ ws yD3)
  let term2 := RatQ.add (RatQ.mul a1 y1_1) (RatQ.mul a2 y1_2)
  let term3 := RatQ.add
    (RatQ.mul a1 (dotListRatQ ws yD1))
    (RatQ.mul a2 (dotListRatQ ws yD2))
  RatQ.add (RatQ.sub term1 term2) term3

/-! ### Pillar 4 Executable Models (`CS-9`): RCS `phi_rc` & Staggered Forbidden-Donor Trap -/

/-- Normalized RCS moment `E[phi_rc | X]` under TI (`p_g` exact, `lamPost > 0, lamPre > 0`). -/
def evalNormalizedPhiRC
    (y1Post1 y1Pre muPostTilde muPreTilde lamPost lamPre : RatQ)
    (ws yDPost yDPre : List RatQ) : RatQ :=
  let mRc :=
    if h1 : RatQ.lt RatQ.zero lamPost then
      if h2 : RatQ.lt RatQ.zero lamPre then
        RatQ.sub (RatQ.divPos muPostTilde lamPost h1) (RatQ.divPos muPreTilde lamPre h2)
      else RatQ.zero
    else RatQ.zero
  evalDiDSCNoCov y1Post1 y1Pre mRc ws yDPost yDPre

/-- Normalized staggered moment `E[phi^{g,e} | X]` with donor dynamic effects `tauPost - tauPre`. -/
def evalStaggeredPhiContam
    (y1Post1 y1Pre mDelta : RatQ)
    (ws yDPost yDPre tauPost tauPre : List RatQ) : RatQ :=
  let rec addList : List RatQ → List RatQ → List RatQ
    | [], _ => []
    | a :: as, bs =>
      match bs with
      | [] => []
      | b :: bs' => RatQ.add a b :: addList as bs'
  let obsPost := addList yDPost tauPost
  let obsPre := addList yDPre tauPre
  evalDiDSCNoCov y1Post1 y1Pre mDelta ws obsPost obsPre

/-- Exact staggered forbidden-donor bias `- sum_g w_g * (tauPost_g - tauPre_g)`. -/
def evalForbiddenDonorBias (ws tauPost tauPre : List RatQ) : RatQ :=
  RatQ.neg (dotListRatQ ws (subListRatQ tauPost tauPre))

/-- Executable fixed-donor pool check `e <= eBar ∧ ∀ g', adoptTime + eBar < donorAdopt[g']`. -/
def checkFixedDonorPool (adoptTime eventE eBar : Nat) (donorAdopts : List Nat) : Bool :=
  let rec allAfter : List Nat → Bool
    | [] => true
    | t :: ts => decide (adoptTime + eBar < t) && allAfter ts
  decide (eventE ≤ eBar) && allAfter donorAdopts

/-! ### Pillar 5 Executable Models (`CS-10` & Diagnostics): Multiplier Bootstrap & Conditioning Gate -/

/-- Exact conditional multiplier variance `varW * psi^2` (CS-10). -/
def evalBootstrapCondVar (varW psi : RatQ) : RatQ :=
  RatQ.mul varW (RatQ.sq psi)

/-- Exact SC total variance `V_PT + V_adj + 2 * Cov` and shortfall `V_SC - V_PT`. -/
def evalSCVarianceGap (vPT vAdj covPTAdj : RatQ) : RatQ × RatQ :=
  let gap := RatQ.add vAdj (RatQ.mul (RatQ.ofInt 2) covPTAdj)
  (RatQ.add vPT gap, gap)

/-- Fail-closed empirical diagnostic gate (`nLoc >= 21`, `0 < kappa <= kappaMax`, `0 < pFloor <= minP`). -/
def checkDiagnosticGate (nLoc : Nat) (kappa kappaMax minP pFloor : RatQ) : Bool :=
  decide (21 ≤ nLoc) &&
  RatQ.bltRat RatQ.zero kappa &&
  RatQ.bleRat kappa kappaMax &&
  RatQ.bltRat RatQ.zero pFloor &&
  RatQ.bleRat pFloor minP

end CausalSynthCert.Spec
