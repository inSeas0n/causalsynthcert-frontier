<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="CausalSynthCert v1.0.0: Pure-Init Lean 4.37.0 Certification and Cross-Fitted DiD-SC Engine for arXiv:2503.11375" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# CausalSynthCert: Pure-Init Lean 4.37.0 Certification & Cross-Fitted DiD-SC Engine (`arXiv:2503.11375`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Exact Parity](https://img.shields.io/badge/Exact%20Oracle-132%2F132%20(r%3D1.0)-7C3AED)](artifacts/exact_oracle_parity_receipt.json)
[![Red-Team Suite](https://img.shields.io/badge/Red--Team-4%2F4%20Stress%20Classes-0D7A44)](artifacts/redteam_suite_receipt.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.6316%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

> **Zenodo Archival DOI (`v1.0.0`):** [10.5281/zenodo.25635942](https://doi.org/10.5281/zenodo.25635942) · Concept DOI: [10.5281/zenodo.25635941](https://doi.org/10.5281/zenodo.25635941)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`) formal certification, stdlib-only cross-fitted local-polynomial engine (Eqs. 6, 9–13), 4-class Monte Carlo red-team stress suite, and strictly read-only Channel-1 causal audit for **Yixiao Sun, Haitian Xie, and Yuhang Zhang (`arXiv:2503.11375`)**, *"Difference-in-Differences Meets Synthetic Control: Doubly Robust Identification and Estimation"*. Consumes verbatim vendored `ConstellationCore v1.5.0` (`RatQ`, `LinAlg`, `WireJson`; `26` refs, `0` duplicates) and verifies `132/132` Lean-emitted exact rational golden vectors (`738` `Fraction` checks, `r = 1.0`, `0.0` drift).

## Key Verified Results (`0 B` GPU)

| Gate | Measured Result | Artifact / Command |
|---|---|---|
| **Lean 4.37.0 Tower (`lean/`)** | **53/53** Lake jobs (`15` positive modules: `14` project + `1` vendored `ConstellationCore v1.5.0`), **122** project public theorems (**57** domain + **65** `RatQBridge`; `15 []`, `107 [propext]`) + `4` private + `305` canon = **431** total | `cd lean && lake build` · [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar 5-Kernel Replay** | **5/5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **26** `example`s, **57** `#guard_msgs` pins (`12 []`, `45 [propext]`) | [`comparator.json`](comparator.json) · [`lean/Challenge.lean`](lean/Challenge.lean) |
| **Exact Rational Parity** | **132/132** golden vectors via `ConstellationCore.WireJson` (`738` exact `Fraction` checks, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`) | [`artifacts/exact_oracle_parity_receipt.json`](artifacts/exact_oracle_parity_receipt.json) · [`python/verify_parity.py`](python/verify_parity.py) |
| **Engine & 4-Class Red-Team** | **4/4** classes passed (`14/14` pytest, `0` `ruff`/`ty`): 3-DGP (`PT`, `SC`, `Both`), SC fixed-nuisance cov collapse (`48%` vs `100%`), $`\kappa(M)`$ sweep (`2..1000`), staggered forbidden-donor (`100%` sign-flip) | [`python/did_sc_engine.py`](python/did_sc_engine.py) · [`artifacts/redteam_suite_receipt.json`](artifacts/redteam_suite_receipt.json) |
| **Anti-Goodhart Dual TCB** | **Tier-1:** `41` LOC (**`0.6316%`**; transitive `CoreSpec+Types` `147` LOC / **`2.2647%`** `<= 5.00%` of `6,491` project LOC) · **Vendor (`4,109`):** excluded (`10,600` full, `0`-LOC delta vs `rc`) | [`docs/TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) · [`artifacts/trust_boundary_report.json`](artifacts/trust_boundary_report.json) |
| **Negs & Channel-1 Bridge** | **14/14** lowercase `lean/neg/neg_01..14.lean` rejections (`rc = 1`); **6/6** `trust_audit` self-tests; read-only Channel-1 audit (`?mode=ro`, `0` host writes) | [`scripts/verify_all.py`](scripts/verify_all.py) · [`artifacts/channel1_connectome_audit.json`](artifacts/channel1_connectome_audit.json) |

## Five-Pillar Mathematical Tower (`lean/CausalSynthCert/`)

| Pillar | Lean Module | Certified Laws & Witnesses (`arXiv:2503.11375`) | Thms (`[]`/`[propext]`) |
| :---: | :--- | :--- | :---: |
| **P1** | [`DoublyRobustID.lean`](lean/CausalSynthCert/DoublyRobustID.lean) | **Thm. 1 (`CS-1..CS-4`):** General-$`N_G`$ DR ATT ID (`PT`+$`m_\Delta`$, `PT`+$`p`$, `SC`+$`p,w`$), Eq. (3) contrast, exact bias decomposition, strict PT vs. SC non-nestedness & 3 dropped-hypothesis witnesses | `15` (`3`/`12`) |
| **P2** | [`NeymanAsymmetry.lean`](lean/CausalSynthCert/NeymanAsymmetry.lean) | **Thms. 2–3 (`CS-5..CS-6`):** 3-way PT Gateaux orthogonality, exact $`w`$-perturbation & $`(r, m_\Delta)`$ remainder, Eq. (7) variance, and SC asymmetry ($`\partial_m=0`$, $`\partial_w,\partial_r \propto v_\Delta`$) | `12` (`2`/`10`) |
| **P3** | [`GramAndSDiD.lean`](lean/CausalSynthCert/GramAndSDiD.lean) | **Eqs. 4–5, 10–11 (`CS-7..CS-8`):** Exact 1D & $`2\times 2`$ rational Gram normal-equation recovery/uniqueness, `LinAlg` Cauchy–Schwarz det nonnegativity, SDiD point-mass reduction & uniform-weight divergence | `8` (`2`/`6`) |
| **P4** | [`RCSAndStaggered.lean`](lean/CausalSynthCert/RCSAndStaggered.lean) | **Cors. 5 & 9 (`CS-9`):** RCS $`\phi_{\mathrm{rc}}`$ reduction/DR ID, staggered fixed-donor $`\phi^{g,e}`$, `ES(e)`, and Forbidden-Donor Trap bias $`-\sum w_{g'}\tau_{g',\Delta}`$ (`+1` to `-1/2` sign flip) | `8` (`1`/`7`) |
| **P5** | [`MultiplierBootstrap.lean`](lean/CausalSynthCert/MultiplierBootstrap.lean) | **Assump. BW & Thm. 4 (`CS-10`):** Multiplier conditional variance factorization & unit-variance invariance, non-unit distortion, and strict SC fixed-nuisance shortfall $`V_{\mathrm{PT}} < V_{\mathrm{SC}}`$ | `8` (`2`/`6`) |
| **Cap** | [`Compositional.lean`](lean/CausalSynthCert/Compositional.lean) + [`RatQBridge.lean`](lean/CausalSynthCert/RatQBridge.lean) | Fail-closed diagnostic gate biconditional ($`n_{\mathrm{loc}} \ge 21`$, $`\kappa`$, $`p_{\min}`$), 5-pillar capstone, `WireJson` LF hygiene, and 65 constructive `RatQ` lemmas | `71` (`5`/`66`) |

## Quick Local Verification (`0 B` GPU)

```powershell
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B scripts/trust_audit.py boundary --repo . --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build
pytest python/tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/
ty check python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com))
- **AI Verification Assistance:** Developed with AI assistance from **Gemini 4 Neon (XHigh)**; all Lean `4.37.0` proofs, negative controls, exact `fractions.Fraction` oracle parity checks, 4-class red-team simulations, and `5/5` independent kernel replays were machine-verified.
- **Licenses:** Code: [`MIT`](LICENSE) · Data & receipts: [`CC0-1.0`](LICENSE-DATA-CC0) · Documentation: [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Affiliation Disclaimer:** Independent research by Jordan D. Endres; not affiliated with, endorsed by, sponsored by, or connected to Yixiao Sun, Haitian Xie, Yuhang Zhang, UCSD, Peking University, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
