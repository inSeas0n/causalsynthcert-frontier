# Trusted Codebase & Anti-Goodhart Dual-TCB Audit (`CausalSynthCert`)

**Audit Status:** `PASS` (`0.6316% <= 5.00%` normative Tier-1 predicate surface · `2.2647% <= 5.00%` transitive Tier-1 import closure · `0` Lean holes · `0` Python violations · `6/6` hard-negative scanner self-tests · `0`-LOC delta vs. `rc trust-audit boundary`).

## 1. Anti-Goodhart Dual-TCB Accounting (`24` Code Files)

To prevent vendored proof libraries from artificially inflating the denominator and masking a bloated Tier-1 specification, `scripts/trust_audit.py` enforces the `<= 5.00%` Tier-1 budget strictly over **4 disjoint project-owned strata**, while reporting both the **Transitive Tier-1 Import Closure** (`CoreSpec.lean + Types.lean`, since `CoreSpec.lean` imports `Types.lean`) and **Stratum 5** (verbatim vendored `ConstellationCoreSingle.lean v1.5.0`) transparently.

| Stratum | Scope | Files | Code LOC | Share of Project (`6,491`) | Share of Full Repo (`10,600`) |
| :---: | :--- | :---: | :---: | :---: | :---: |
| **1** | **Tier-1 Normative Spec** (`lean/CausalSynthCert/Spec/CoreSpec.lean`) | `1` | `41` | **`0.6316%`** | `0.3868%` |
| **1*** | **Transitive Tier-1 Import Closure** (`CoreSpec.lean` + `Types.lean`) | `2` | `147` | **`2.2647%`** | `1.3868%` |
| **2** | **Tier-2 Executable Models** (`lean/CausalSynthCert/Spec/VectorSchema.lean`) | `1` | `206` | `3.1736%` | `1.9434%` |
| **3** | **Disjoint Lean Proofs & Harness** (`lean/CausalSynthCert/*.lean`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors`) | `12` | `3,189` | `49.1296%` | `30.0849%` |
| **4** | **Safe Host Python** (`python/**/*.py`, `scripts/*.py`) | `9` | `3,055` | `47.0652%` | `28.8208%` |
| — | **4-Strata Project-Owned Subtotal (`anti_goodhart_vendor_excluded = true`)** | **`23`** | **`6,491`** | **`100.0000%`** | `61.2358%` |
| **5** | **Vendored Shared Canon** (`lean/Vendor/ConstellationCoreSingle.lean`, `v1.5.0 @ a48bb7a`) | `1` | `4,109` | *excluded* | `38.7642%` |
| — | **5-Strata Full-Repository Total** | **`24`** | **`10,600`** | — | **`100.0000%`** |

### Reconciliation with `rc trust-audit boundary`
- **`scripts/trust_audit.py`:** `24` files scanned, `10,600` total code LOC (`7,545` Lean LOC = `41 + 206 + 3,189 + 4,109`, `3,055` Python LOC), `0` Lean holes, `0` Python violations.
- **`rc trust-audit boundary . --exclude-dir neg`:** `24` files scanned (`15` Lean, `9` Python), `10,600` total LOC (`7,545` machine-verified Lean, `3,055` safe-host Python, `0` boundary items, `beta_audit = 0.0`, `sorry_count = 0`).
- **Measured Delta:** **`0` LOC across every language and file (`100%` exact parity).**

## 2. Per-File Code LOC Inventory (Populated From `artifacts/trust_boundary_report.json`)

| File | Stratum | Code LOC |
|---|---|---:|
| `lean/CausalSynthCert/Spec/CoreSpec.lean` | Stratum 1 (Tier-1 Spec) | `41` |
| `lean/CausalSynthCert/Spec/VectorSchema.lean` | Stratum 2 (Tier-2 Model) | `206` |
| `lean/CausalSynthCert.lean` | Stratum 3 (Disjoint Proofs) | `11` |
| `lean/CausalSynthCert/Compositional.lean` | Stratum 3 (Disjoint Proofs) | `117` |
| `lean/CausalSynthCert/DoublyRobustID.lean` | Stratum 3 (Disjoint Proofs) | `284` |
| `lean/CausalSynthCert/GramAndSDiD.lean` | Stratum 3 (Disjoint Proofs) | `269` |
| `lean/CausalSynthCert/MultiplierBootstrap.lean` | Stratum 3 (Disjoint Proofs) | `132` |
| `lean/CausalSynthCert/NeymanAsymmetry.lean` | Stratum 3 (Disjoint Proofs) | `575` |
| `lean/CausalSynthCert/RCSAndStaggered.lean` | Stratum 3 (Disjoint Proofs) | `199` |
| `lean/CausalSynthCert/RatQBridge.lean` | Stratum 3 (Disjoint Proofs) | `414` |
| `lean/CausalSynthCert/Types.lean` | Stratum 3 (Transitive Tier-1 Import) | `106` |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | `283` |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | `554` |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | `245` |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon) | `4,109` |
| `python/__init__.py` | Stratum 4 (Safe Host Python) | `7` |
| `python/channel1_connectome_audit.py` | Stratum 4 (Safe Host Python) | `357` |
| `python/did_sc_engine.py` | Stratum 4 (Safe Host Python) | `652` |
| `python/redteam_suite.py` | Stratum 4 (Safe Host Python) | `426` |
| `python/tests/test_causalsynthcert.py` | Stratum 4 (Safe Host Python) | `393` |
| `python/verify_parity.py` | Stratum 4 (Safe Host Python) | `328` |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | `101` |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | `367` |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | `424` |

## 3. Axiom Ceiling & Vendored Canon Pin

- **Vendored Canon:** `lean/Vendor/ConstellationCoreSingle.lean` (`v1.5.0`, commit `a48bb7a7f45f06b4008528ef8910ff870c16e7d2`, `225,993` bytes, LF SHA-256 `81612c0a66d0f6a78d5bf24e82d7f6deb6fae7819a8c57b4f40f1d01357256fc`). Verified verbatim by `rc trust-audit reuse-audit --require-core-pin --strict` (`26` canon refs across `RatQ`, `LinAlg`, `WireJson`; `0` duplicate candidates).
- **Zero Forbidden Axioms:** Every one of the `122` project-owned public theorems in `lean/VerifyAxioms.lean` (`15 []`, `107 [propext]`) and all `57` domain theorems in `lean/Challenge.lean` (`12 []`, `45 [propext]`) depends strictly on `<= {propext}` — `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 native_decide`.
- **5-Kernel Palomar Replay:** Replayed cleanly across `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, and `nanoda_bin` (`KERNEL_PARANOID`).

## 4. Modeling Boundaries & Explicit Assumptions

1. **Algebraic Finite-Stratum Formalization vs. Continuous Asymptotic Convergence:** The Pure-`Init` Lean `4.37.0` tower formally certifies all exact algebraic, directional-derivative (Gateaux), Gram normal-equation, repeated cross-section, staggered donor-pool, and finite-distribution multiplier-variance laws (`CS-1..CS-10`) over arbitrary finite donor counts $`N_G`$, finite pre-treatment horizons $`\mathcal{T}-1`$, and exact ordered rationals `RatQ`. Weak-convergence rates ($`o_p(n^{-1/4})`$, Masry uniform local-polynomial Bahadur representations, and empirical-process Donsker/Berry–Esseen asymptotics in Theorems 2–4 & 6–7 of Sun, Xie & Zhang 2025) lie outside Pure-`Init` algebra and are empirically stress-tested via the 4-class Monte Carlo red-team suite (`python/redteam_suite.py`).
2. **Gram Invertibility Dimension Scope:** `GramAndSDiD.lean` proves exact rational weight recovery and uniqueness for arbitrary pre-treatment horizon $`\mathcal{T}-1`$ in both `1D` ($`N_G = 2`$) and `2 x 2` ($`N_G = 3`$) donor-difference systems, paired with arbitrary-horizon Cauchy–Schwarz Gram determinant nonnegativity (`ConstellationCore.LinAlg.cauchy_schwarz_int`). Higher-dimensional $`N_G \ge 4`$ systems are handled numerically in `python/did_sc_engine.py` via Gaussian elimination with ridge regularization and fail-closed Jacobi spectral condition-number diagnostics $`\kappa(\hat{M}(x))`$.
3. **Read-Only Channel-1 Connectome Boundary:** `python/channel1_connectome_audit.py` copies `.sqlite` + `-wal` + `-shm` into an ephemeral `TemporaryDirectory()`, opens SQLite strictly with `?mode=ro`, asserts byte-exact pre/post SHA-256 and `mtime_ns` equality on every live source file, reports degenerate placebo conditioning (`kappa_m = null` / $`\infty`$) fail-closed, and scrubs all workstation paths and usernames before emitting `artifacts/channel1_connectome_audit.json`.
