# Independent Adversarial Blind Review Report: CausalSynthCert v1.0.0 (`arXiv:2503.11375`)

**Review Type:** Independent adversarial blind formal, empirical, and hygiene audit (strictly read-only; initial pass + two remediation re-verification passes)  
**Target:** `CausalSynthCert v1.0.0` (certifying Yixiao Sun, Haitian Xie, and Yuhang Zhang, `arXiv:2503.11375`, *Difference-in-Differences Meets Synthetic Control: Doubly Robust Identification and Estimation*)  
**Audit Date:** `2026-12-25`

---

## Executive Verdict

**Verdict: `PASS — 0 Unresolved Code, Proof, or Documentation Blockers`**

All **4 code/proof/documentation blockers** (`B-2`, `B-3`/`B-3b`, `B-4`), all **4 major findings** (`M-1`, `M-2`, `M-3`, `M-4`), and all **5 actionable minor findings** (`m-1`, `m-2`, `m-3`, `m-4`, `m-6`) surfaced during independent adversarial inspection and execution-proven counterexample testing have been remediated and independently re-verified on disk and via live execution:

- **Pure-`Init` Lean `4.37.0` Tower:** `15` positive modules (`14` project-owned + `1` verbatim vendored `ConstellationCore v1.5.0`), `122` audited project-owned public theorems (`57` domain + `65` `RatQBridge`; `15 []`, `107 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`) + `4` private lemmas + `305` vendored canon (`254` public + `51` private) = **`431` total theorems**; `26` anonymous `example`s and `57` `#guard_msgs` axiom pins in `lean/Challenge.lean` (`12 []`, `45 [propext]`), matching `comparator.json` (`5/5` kernels `KERNEL_PARANOID`).
- **Negative Controls & Exact Rational Parity:** `14/14` lowercase `lean/neg/neg_01..14_*.lean` files genuinely fail (`rc = 1`); `132/132` Lean-emitted `WireJson` golden vectors (`738` exact `fractions.Fraction` checks, `r = 1.0`, `0.0` drift, `PASS_EXACT_PARITY`).
- **Engine, Red-Team & Tooling Gates:** Live counterexamples confirm `matrix_condition_number` returns `inf` on exact rank-1 matrices across scales `1.0..1e-12`, default-ridge `estimate_did_sc` fails closed on both 80%-singular and 20%-singular strata (`ill_conditioned_flag = True`, `diagnostic_gate_pass = False`), `_quantile` is immune to IEEE-754 `inf * 0.0 -> nan`, and `analytic_ci_pt` strictly widens across `alpha in (0.20, 0.05, 0.01)` via `statistics.NormalDist().inv_cdf(1 - alpha / 2)`. All automated checks pass: `14/14` pytest, `0` `ruff`, `0` `ty`, `6/6` `scripts/trust_audit.py --self-test`, and `scripts/verify_all.py --strict --skip-lean-build` (`ok = True`).
- **Dual-TCB & Pre-Seal Step:** Anti-Goodhart Dual-TCB passes both normative Tier-1 (`41 / 6,491 = 0.6316% <= 5.00%`) and transitive Tier-1 import closure (`CoreSpec.lean + Types.lean = 147 / 6,491 = 2.2647% <= 5.00%`; `10,600` full-repo LOC excluding `4,109` vendor LOC from the project denominator, `0`-LOC delta vs. `artifacts/rc_trust_boundary_receipt.json`). Operational pre-commit sealing step (by design, to avoid circular hashing): generate `SHA256SUMS.txt` (`B-1`, required by `.github/workflows/ci.yml:22`) in the final 2-pass `agy-verify --write-sha256sums` seal covering `artifacts/deep_review_report.md` and `artifacts/prepublish_gate_receipt.json`.

---

## Section-by-Section Audit Findings

### 1. Pure-`Init` Lean 4.37.0 Five-Pillar Tower & Axiom Hygiene

- **Vendored Canon Pin & Axiom Ceiling:**
  - `lean/Vendor/ConstellationCoreSingle.lean` matches `artifacts/constellation_core_pin.json` byte-for-byte (`225,993` B, `5,019` raw lines / `4,109` code LOC, LF-only, SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`).
  - `lean/VerifyAxioms.lean` (`122` pins: `15 []`, `107 [propext]`) and `lean/Challenge.lean` (`26` examples, `57` pins: `12 []`, `45 [propext]`) compile cleanly under `-DwarningAsError=true -Dwarn.sorry=true` with zero forbidden axioms.
- **Mathematical Faithfulness Across `CS-1..CS-10`:**
  - **Pillar 1 (`lean/CausalSynthCert/DoublyRobustID.lean`, `15` thms):** Exact Eq. (2) conditional moment (`expectedPi1Phi`), all three Theorem 1 identification branches (`cs1_pt_true_outcome_dr`, `cs2_pt_true_propensity_dr`, `cs3_sc_dr`), Eq. (3) contrast vanishing, unified bias decomposition (`cs4_exact_bias_decomposition`), strict `PT` vs. `SC` non-nestedness witnesses (`cs4_non_nested_pt_without_sc`, `cs4_non_nested_sc_without_pt`), and three dropped-hypothesis bias witnesses. Non-vacuous and faithful to `arXiv:2503.11375`.
  - **Pillar 2 (`lean/CausalSynthCert/NeymanAsymmetry.lean`, `12` thms):** Proves 3-way PT Gateaux orthogonality (`cs5_pt_three_way_neyman_orthogonality`), exact simultaneous `(r, m_Delta)` second-order expansion (`cs5_simultaneous_rm_exact_expansion`), exact weight-perturbation identity (`cs5_gateaux_w_exact_perturbation`, closing `M-4`), 2-donor Eq. (7) indicator variance identity (`cs5_eq7_weighted_if_variance_two_donors`), universal `d/dm = 0` under true propensity + affine weights (`cs6_gateaux_m_always_zero`), SC weight non-orthogonality (`cs6_two_donor_sc_asymmetry`, `cs6_sc_breaks_neyman_orthogonality_when_vdelta_differs`), and general-`N_G` SC propensity-ratio non-orthogonality (`cs6_gateaux_r_indicator_nonzero`, closing `M-4`).
  - **Pillar 3 (`lean/CausalSynthCert/GramAndSDiD.lean`, `8` thms):** Arbitrary finite pre-treatment horizon `Tpre` exact Gram recovery in 1D (`cs7_gram_1d_exact_recovery`, `cs7_gram_1d_uniqueness`) and `2 x 2` (`cs7_gram_2x2_exact_recovery`), `ConstellationCore.LinAlg.cauchy_schwarz_int` bridge (`cs7_gram_det_nonneg_int`), general-`nG` general-`Tpre` SDiD point-mass reduction (`cs8_sdid_reduces_to_did_sc`), and sharpness witnesses.
  - **Pillar 4 (`lean/CausalSynthCert/RCSAndStaggered.lean`, `8` thms):** Exact RCS reduction (`cs9_rcs_reduces_to_panel_moment`) and all 3 Corollary 5 DR identification laws, staggered exact forbidden-donor bias decomposition (`cs9_staggered_forbidden_donor_exact_bias`), fixed-donor Corollary 9 DR identification (`cs9_staggered_fixed_donor_dr`), `ES(e)` aggregation (`cs9_event_study_aggregation`), and `+1 -> -1/2` sign-flip witness (`cs9_forbidden_donor_sign_flip_witness`).
  - **Pillar 5 & Capstone (`lean/CausalSynthCert/MultiplierBootstrap.lean`, `8` thms; `lean/CausalSynthCert/Compositional.lean`, `6` thms):** Exact conditional multiplier variance factorization and Assumption BW invariance (`cs10_multiplier_cond_var_factorization`, `cs10_assump_bw_variance_invariance`), non-unit distortion (`cs10_non_unit_multiplier_distorts_variance`), finite-sample variance expansion, SC strict shortfall under `covPTAdj >= 0` (`cs10_sc_fixed_nuisance_strict_shortfall`), fail-closed diagnostic gate biconditional (`diagnosticGate_iff_spec` + 3 rejection proofs), genuine 5-pillar conjunction (`causalsynthcert_five_pillar_crown`, closing `M-1`), and `WireJson` LF hygiene (`causalsynthcert_wire_json_lf_hygiene`).

### 2. Negative Controls & Golden Vector Parity

- **Negative Controls (`lean/neg/neg_01..14_*.lean`):** All `14/14` lowercase files exit `rc = 1` on genuine Lean `4.37.0` refutations (`sorry` error, forged-axiom `#guard_msgs` failure, and `Tactic decide proved that the proposition ... is false` across `CS-1..CS-10` and `n_loc = 20 < 21`). Zero uppercase `Neg*.lean` files exist.
- **Golden Vector Parity (`lean/EmitGoldenVectors.lean`, `python/verify_parity.py`, `artifacts/golden_vectors.json`):** Live Lean emission matches `artifacts/golden_vectors.json` (`82,877` B, LF SHA-256 `4fe0cff4d4a74d0427372bd4c38f31a1b699a595422bf79726e356b0d1dc0586`) byte-for-byte, achieving `132/132` vectors and `738/738` exact `Fraction` comparisons (`agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`), with hard-negative mutation rejection verified in `test_02`.

### 3. Pure-Python Cross-Fitted Engine & 4-Class Red-Team Suite

- **Cross-Fitted Engine (`python/did_sc_engine.py`):**
  - Strictly out-of-fold $`L`$-fold cross-fitting (`_SortedWindowIndex` scoped strictly to `train_indices`), exact local-linear normal equations for pooled control $`m_\Delta(x)`$, pre-treatment $`m_{g,t}(x)`$, and Eq. (9) direct propensity ratio, Duchi simplex projection, exact PT influence function, and full Eq. (13) `Exp(1)` multiplier bootstrap.
  - **Remediation re-verification (`B-3`, `B-3b`, `B-4`):**
    - Scale-relative Jacobi stopping tolerance (`tol = 1e-14 * diag_scale`) and relative rank guard (`lam_min <= 1e-24 * lam_max`) independently verified: `matrix_condition_number([[s, 2*s], [s, 2*s], [s, 2*s]])` returns `inf` for `s in (1.0, 1e-6, 1e-8, 1e-12)`.
    - Default-ridge (`ridge = 1e-6`) live runs on 80%-singular and 20%-singular identical-donor panels both fail closed (`ill_conditioned_flag = True`, `kappa_p95 = None`, `kappa_max = None`, `diagnostic_gate_pass = False`), while preserving finite `kappa_median = 1.0000000068` on the 20%-singular panel.
    - `_quantile([1.0, 2.0, float("inf")], 0.5)` returns `2.0` (zero `nan` propagation).
    - `NormalDist().inv_cdf(1.0 - alpha / 2.0)` with `0.0 < alpha < 1.0` validation verified live (`w(0.20) = 0.312774 < w(0.05) = 0.478347 < w(0.01) = 0.628654`; `alpha = 1.0` raises `ValueError`).
- **4-Class Red-Team Suite (`python/redteam_suite.py`, `artifacts/redteam_suite_receipt.json`):** All `4/4` stress classes genuinely test distinct econometric failure modes (3-DGP double robustness vs. DiD and naive SC; SC fixed-nuisance coverage collapse `48.0%` vs. full Eq. (13) `100.0%`, `4.25x` SE ratio; $`\kappa(M) \in \{2..1000\}`$ sweep with analytic PT coverage collapse `100.0% -> 50.0%`; staggered forbidden-donor `-2.108` bias and `100.0%` sign-flip vs. fixed donor `D_{2,2}` recovery `1.0068`). Both live fast suite (`test_09`) and full receipt pass; 11-point `X` grid and stratum-level RCS/staggered scope are explicitly documented in `docs/REPORT.md` §3.2.

### 4. Channel-1 Strictly Read-Only Audit

- `python/channel1_connectome_audit.py` copies `.sqlite` + `-wal` + `-shm` into an ephemeral `TemporaryDirectory`, reads strictly via `file:<dst>?mode=ro` (`uri=True`), enforces byte-exact pre/post SHA-256 and `mtime_ns` zero-mutation proofs, and scrubs host paths/usernames fail-closed (`0` leaks verified across `artifacts/channel1_connectome_audit.json`).
- **Remediation re-verification (`M-3`):** `cohort_09` now records `"wave_date": "unscheduled"`; `artifacts/channel1_connectome_audit.json` explicitly emits `placebo_gram_ill_conditioned: true`, `ill_conditioned_flag: true` on both staggered comparisons, `diagnostic_gate_pass: false`, and `conditioning_disclosure`; and `docs/REPORT.md` §3.3 transparently discloses the rank-0 placebo donor-difference matrix (`kappa_m = null` / $`\infty`$) and `18 < 21` thin placebo support.

### 5. Cross-Document Numerical, Dual-TCB & Metadata Reconciliation

- **Docs & Theorem Identifiers (`B-2`, `m-1`):** `51 / 51` backticked Lean identifiers in `docs/REPORT.md` §2.2 match exact declarations in `lean/VerifyAxioms.lean` (`0` missing, guarded by `test_14_*`). Reference [9] aligns to Calonico, Cattaneo & Farrell (2019, *JSS* 91(8), 1–33).
- **Dual-TCB & Cross-File Numbers (`M-2`):** Live `scripts/trust_audit.py` matches `artifacts/trust_boundary_report.json`, `artifacts/verify_all_report.json`, and `artifacts/rc_trust_boundary_receipt.json` with `0`-LOC delta (`41 / 6,491 = 0.6316%` normative Tier-1, `147 / 6,491 = 2.2647%` transitive `CoreSpec + Types`, `206` Tier-2, `3,189` proofs, `3,055` Python, `4,109` excluded vendor, `10,600` full repo = `0.3868%`). All tracked docs, metadata files (`formalization.yaml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `comparator.json`, `comparator/causalsynthcert.json`), SVGs (`assets/hero-{light,dark}.svg`), and receipts reconcile with `0` stale metrics.
- **Hygiene, Budgets & Attribution:** `README.md` (`7,984 / 8,192 B`), `llms.txt` (`2,338 / 2,560 B`), and `AGENTS.md` (`2,030 / 2,048 B`) fit all byte budgets; zero root `lean-toolchain`, zero CRLF, zero UTF-8 BOM, zero host paths/usernames; consistent MIT / CC0-1.0 / CC-BY-4.0 licensing, authorship, AI assistance disclosure, and non-affiliation disclaimers throughout.

---

## Resolution Summary & Residual Observations

### Blockers

- **`0` unresolved code, proof, or documentation blockers.**
- **Pre-Commit Seal Step (Operational — executed in final `agy-verify` seal):** Generate `SHA256SUMS.txt` via the 2-pass `agy-verify publish-audit --write-sha256sums` sealing step so `.github/workflows/ci.yml:22` (`sha256sum -c SHA256SUMS.txt`) passes and covers `artifacts/deep_review_report.md` and `artifacts/prepublish_gate_receipt.json` without a circular dependency.

### Resolved Blockers & Major Findings (Audit Trail)

- **`B-2` (Resolved):** Updated all `51/51` Lean identifiers in `docs/REPORT.md:48-57` to exact declarations + added automated guard in `python/tests/test_causalsynthcert.py`.
- **`B-3` & `B-3b` (Resolved):** Preserved `float("inf")` in `kappas`, added `any_nonfinite_kap` fail-closed flag, upgraded `_jacobi_symmetric_eigenvalues` to scale-relative tolerance `1e-14 * diag_scale` and `matrix_condition_number` to `lam_min <= 1e-24 * lam_max`, eliminated `_quantile` `inf * 0.0 -> nan`, and guarded default-ridge 80%-singular strata + `1e-8` rank-1 checks in `python/tests/test_causalsynthcert.py` (`test_06`, `test_08`).
- **`B-4` (Resolved):** Replaced hardcoded `z_crit` with `NormalDist().inv_cdf(1.0 - alpha / 2.0)` + `0 < alpha < 1` guard + regression test in `test_08`.
- **`M-1` (Resolved):** Expanded `causalsynthcert_five_pillar_crown` (`lean/CausalSynthCert/Compositional.lean`) to conjoin all 5 pillars (`CS-4`, `CS-6`, `CS-8`, `CS-9`, `CS-10`).
- **`M-2` (Resolved):** Added enforced `transitive_tier1_import_closure` (`CoreSpec.lean + Types.lean = 147 / 6,491 = 2.2647% <= 5.00%`) in `scripts/trust_audit.py`, `docs/TRUSTED_BASE.md`, and `artifacts/trust_boundary_report.json`.
- **`M-3` (Resolved):** Fixed `"unscheduled"` truncation (`python/channel1_connectome_audit.py`), surfaced `ill_conditioned_flag`, `placebo_gram_ill_conditioned`, `diagnostic_gate_pass`, and `conditioning_disclosure` in `artifacts/channel1_connectome_audit.json`, and documented the rank-0 placebo disclosure in `docs/REPORT.md` §3.3.
- **`M-4` (Resolved):** Proved `cs5_gateaux_w_exact_perturbation` and `cs6_gateaux_r_indicator_nonzero` (`<= {propext}`) in `lean/CausalSynthCert/NeymanAsymmetry.lean` and pinned them in `lean/VerifyAxioms.lean`, `lean/Challenge.lean`, and `comparator.json`.
- **`m-1`, `m-2`, `m-3`, `m-4`, `m-6` (Resolved):** Aligned Calonico (2019, *JSS*) Ref [9], corrected ridge comment, disclosed stratum-level RCS/staggered scope and 11-point `X` grid, and expanded Z3 SMT coverage in `test_13_*` across CS-1, CS-2, CS-3, CS-5, CS-6, and CS-10.

### Minor / Benign Residual Observations (Non-Blocking)

- **`m-5` (Benign):** `ValidFixedDonorPool` (`lean/CausalSynthCert/Spec/CoreSpec.lean:54-57`) bundles `donorTauPost = 0 ∧ donorTauPre = 0` directly as its 3rd conjunct (sound finite-stratum encoding of No Anticipation; `cs9_staggered_fixed_donor_dr` consumes that conjunct directly).
- **`m-7` (Benign):** The 4th conjunct of `cs7_gram_2x2_exact_recovery` (`lean/CausalSynthCert/GramAndSDiD.lean:67`) is an unconditional affine-sum identity; conjuncts 1–3 carry the substantive Gram normal-equation recovery proof.
- **`m-8` (Benign):** `artifacts/rc_trust_boundary_receipt.json` carries a point-in-time `generated_utc` timestamp from the external CLI snapshot, whereas `artifacts/verify_all_report.json` remains strictly timestamp-free.
