#!/usr/bin/env python3
"""Four-Class Monte Carlo Red-Team Stress Suite for CausalSynthCert (arXiv:2503.11375).

Implements all 4 empirical & red-team stress suites from CausalSynthCert_Frontier_Spec.md §3.2
in pure Python stdlib (0 external dependencies, strictly 0 B GPU):
  1. 3-DGP Empirical Calibration (Sec. 7): PT-only, SC-only, and Both PT & SC vs DiD & naive SC.
  2. Fixed-Nuisance SC Under-Coverage Trap (Sec. 3.2 Footnote): fixed-nuisance bootstrap vs full Eq. (13).
  3. kappa(M(x)) Ill-Conditioning Sweep (Thm. 3(iii)): kappa in {2, 10, 50, 200, 1000}.
  4. Staggered Forbidden-Donor vs Fixed-Donor D_{g, eBar} Red-Team (Sec. 5, Cor. 9).
"""

from __future__ import annotations

import argparse
import json
import math
import random
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.did_sc_engine import (  # noqa: E402
    PanelObservation,
    StaggeredObservation,
    estimate_did_sc,
    estimate_naive_sc,
    estimate_staggered_cohort_att,
    estimate_standard_did,
)


def _true_weights_3donors(x: float) -> tuple[float, float, float]:
    """Smooth covariate-dependent SC weights summing to 1 (Eq. 20 style, N_G = 3 donors).

    Places higher mass on donor 2 (avg ~0.62) so asymmetric donor trends under SC-only
    produce a sharp bias in pooled-control DiD while DiD-SC remains unbiased.
    """
    raw = [math.exp(1.2 - 0.6 * x), math.exp(-0.2 + 0.4 * x), math.exp(-0.4 + 0.6 * x)]
    tot = sum(raw)
    w = [0.15 / 3.0 + 0.85 * (r / tot) for r in raw]
    return (w[0], w[1], w[2])


def _donor_means_3donors(
    x: float,
    *,
    regime: str,
    target_kappa: float = 4.0,
    pt_wedge: float = 2.0,
    s1_scale: float = 2.5,
) -> tuple[list[list[float]], list[float]]:
    """Construct T=4 period conditional means for 1 treated + 3 donor groups with exact kappa(M).

    Donor groups are g=2, 3, 4 (ref donor = 4). Pre-treatment periods t=0,1,2 (3 pre periods,
    2 non-ref donor columns -> 3x2 matrix M(x) with exact singular values (s1, s1 / target_kappa)).
    """
    inv_s6 = 1.0 / math.sqrt(6.0)
    inv_s2 = 1.0 / math.sqrt(2.0)
    inv_s3 = 1.0 / math.sqrt(3.0)
    s1 = s1_scale * (1.0 + 0.15 * x)
    s2 = s1 / max(target_kappa, 1.0)

    u1 = [inv_s6, inv_s6, -2.0 * inv_s6]
    u2 = [inv_s2, -inv_s2, 0.0]
    u_perp = [inv_s3, inv_s3, inv_s3]

    ref_base = [1.0 + 0.5 * x, 1.3 + 0.6 * x, 1.6 + 0.7 * x, 2.0 + 0.7 * x]
    ref_post_delta = ref_base[3] - ref_base[2]

    m_d2 = [ref_base[t] + s1 * u1[t] for t in range(3)]
    m_d3 = [ref_base[t] + s2 * u2[t] for t in range(3)]
    m_d4 = ref_base[:3]

    if regime == "SC_only":
        # Asymmetric post-treatment donor trends with v_3 != v_4 along the u2 (1/kappa) direction:
        # w2(x) ~ 0.62 >> w3(x) ~ 0.21 gives sharp pooled-DiD bias AND active SC weight variance psi_2.
        m_d2.append(m_d2[2] + ref_post_delta + pt_wedge)
        m_d3.append(m_d3[2] + ref_post_delta - pt_wedge)
        m_d4.append(ref_base[3])
    else:
        m_d2.append(m_d2[2] + ref_post_delta)
        m_d3.append(m_d3[2] + ref_post_delta)
        m_d4.append(ref_base[3])

    w2, w3, w4 = _true_weights_3donors(x)
    m_tr0 = [w2 * m_d2[t] + w3 * m_d3[t] + w4 * m_d4[t] for t in range(4)]

    if regime == "PT_only":
        # Perturbation orthogonal to col(M(x)) carried unchanged into t=3 -> PT exact, SC violated!
        perturb = [2.2 * u_perp[t] for t in range(3)]
        perturb.append(perturb[2])
        m_tr0 = [m_tr0[t] + perturb[t] for t in range(4)]

    return [m_tr0, m_d2, m_d3, m_d4], [w2, w3, w4]


def _sample_panel_dgp(
    n_obs: int,
    *,
    regime: str,
    seed: int,
    target_kappa: float = 4.0,
    pt_wedge: float = 2.0,
    s1_scale: float = 2.5,
    noise_sd: float = 0.30,
    n_grid: int = 11,
) -> tuple[list[PanelObservation], float]:
    """Generate a synthetic short micro-panel matching Sec. 7.1 calibration structure."""
    rng = random.Random(seed)
    grid = [k / (n_grid - 1) for k in range(n_grid)]
    means_by_x = {
        x: _donor_means_3donors(
            x, regime=regime, target_kappa=target_kappa, pt_wedge=pt_wedge, s1_scale=s1_scale
        )[0]
        for x in grid
    }
    obs: list[PanelObservation] = []
    p1_weights: list[float] = []
    taus_grid: list[float] = []
    for x in grid:
        logits = [0.2 * (x - 0.5), -0.15 * (x - 0.5), 0.1 * (x - 0.5), 0.0]
        exps = [math.exp(z) for z in logits]
        s_e = sum(exps)
        p1_weights.append(exps[0] / s_e)
        taus_grid.append(1.0 + 0.5 * math.sin(2.0 * math.pi * x))
    true_att = sum(p * tau for p, tau in zip(p1_weights, taus_grid, strict=True)) / sum(p1_weights)

    for _ in range(n_obs):
        x = grid[rng.randrange(n_grid)]
        logits = [0.2 * (x - 0.5), -0.15 * (x - 0.5), 0.1 * (x - 0.5), 0.0]
        exps = [math.exp(z) for z in logits]
        s_e = sum(exps)
        u = rng.random() * s_e
        cum = 0.0
        g = 4
        for idx, e_val in enumerate(exps, start=1):
            cum += e_val
            if u <= cum:
                g = idx
                break
        m_path = means_by_x[x][g - 1]
        ys = [m_path[t] + rng.gauss(0.0, noise_sd) for t in range(4)]
        if g == 1:
            ys[3] += 1.0 + 0.5 * math.sin(2.0 * math.pi * x)
        obs.append(PanelObservation(outcomes=(ys[0], ys[1], ys[2], ys[3]), group=g, x=x))

    return obs, true_att


def _summarize_mc(
    estimates: list[float],
    cis: list[tuple[float, float] | None],
    ses: list[float | None],
    true_att: float,
) -> dict[str, Any]:
    n = len(estimates)
    mean_est = sum(estimates) / n
    bias = mean_est - true_att
    rmse = math.sqrt(sum((e - true_att) ** 2 for e in estimates) / n)
    emp_sd = math.sqrt(sum((e - mean_est) ** 2 for e in estimates) / max(n - 1, 1))
    valid_cis = [ci for ci in cis if ci is not None]
    cov = (
        sum(1 for lo, hi in valid_cis if lo <= true_att <= hi) / len(valid_cis)
        if valid_cis
        else 0.0
    )
    mean_len = (
        sum(hi - lo for lo, hi in valid_cis) / len(valid_cis) if valid_cis else 0.0
    )
    valid_ses = [s for s in ses if s is not None and math.isfinite(s)]
    mean_se = sum(valid_ses) / len(valid_ses) if valid_ses else 0.0
    return {
        "n_mc": n,
        "true_att": round(true_att, 6),
        "mean_est": round(mean_est, 6),
        "bias": round(bias, 6),
        "rmse": round(rmse, 6),
        "emp_sd": round(emp_sd, 6),
        "mean_se": round(mean_se, 6),
        "coverage_95": round(cov, 4),
        "mean_ci_length": round(mean_len, 6),
    }


# ---------------------------------------------------------------------------
# Class 1: 3-DGP Empirical Calibration (PT-only, SC-only, Both PT & SC)
# ---------------------------------------------------------------------------


def run_class1_three_dgp_calibration(
    *, n_mc: int = 40, n_obs: int = 480, n_boot: int = 100, seed: int = 101
) -> dict[str, Any]:
    """Evaluate bias, RMSE, and 95% multiplier bootstrap coverage across all 3 DGPs (Sec. 7)."""
    regimes: dict[str, Any] = {}
    for idx_r, regime in enumerate(("PT_only", "SC_only", "Both_PT_SC")):
        did_sc_ests: list[float] = []
        did_sc_cis: list[tuple[float, float] | None] = []
        did_sc_ses: list[float | None] = []
        std_did_ests: list[float] = []
        naive_sc_ests: list[float] = []
        true_att = 1.0
        for rep in range(n_mc):
            obs, true_att = _sample_panel_dgp(
                n_obs,
                regime=regime,
                seed=seed + idx_r * 1000 + rep,
                target_kappa=4.0,
                pt_wedge=2.0,
                s1_scale=2.5,
                noise_sd=0.30,
            )
            # Per Sec. 7.2 of arXiv:2503.11375, project ridge-stabilized weights onto simplex
            res = estimate_did_sc(
                obs,
                n_folds=2,
                bandwidth=0.45,
                simplex_project=True,
                n_boot=n_boot,
                reestimate_nuisances=True,
                seed=seed + 50000 + idx_r * 1000 + rep,
            )
            did_sc_ests.append(res.theta_hat)
            did_sc_cis.append(res.boot_ci)
            did_sc_ses.append(res.boot_se)
            std_did_ests.append(estimate_standard_did(obs))
            naive_sc_ests.append(estimate_naive_sc(obs))

        sc_sum = _summarize_mc(did_sc_ests, did_sc_cis, did_sc_ses, true_att)
        did_bias = (sum(std_did_ests) / n_mc) - true_att
        nsc_bias = (sum(naive_sc_ests) / n_mc) - true_att
        regimes[regime] = {
            "did_sc": sc_sum,
            "standard_did_bias": round(did_bias, 6),
            "naive_sc_bias": round(nsc_bias, 6),
        }

    ok = (
        abs(regimes["PT_only"]["did_sc"]["bias"]) < 0.08
        and abs(regimes["SC_only"]["did_sc"]["bias"]) < 0.08
        and abs(regimes["Both_PT_SC"]["did_sc"]["bias"]) < 0.08
        and regimes["PT_only"]["did_sc"]["coverage_95"] >= 0.85
        and regimes["SC_only"]["did_sc"]["coverage_95"] >= 0.85
        and regimes["Both_PT_SC"]["did_sc"]["coverage_95"] >= 0.85
        and abs(regimes["SC_only"]["standard_did_bias"]) > 0.50
        and abs(regimes["PT_only"]["naive_sc_bias"]) > 0.50
    )
    return {"class": "1_three_dgp_calibration", "ok": ok, "regimes": regimes}


# ---------------------------------------------------------------------------
# Class 2: Fixed-Nuisance SC Under-Coverage Trap vs Full Eq. (13) Bootstrap
# ---------------------------------------------------------------------------


def run_class2_fixed_nuisance_sc_trap(
    *, n_mc: int = 50, n_obs: int = 440, n_boot: int = 120, seed: int = 202
) -> dict[str, Any]:
    """Compare fixed-nuisance bootstrap vs full Eq. (13) re-estimation under SC-only (v_Delta != 0)."""
    ests: list[float] = []
    full_cis: list[tuple[float, float] | None] = []
    full_ses: list[float | None] = []
    fixed_cis: list[tuple[float, float] | None] = []
    fixed_ses: list[float | None] = []
    true_att = 1.0

    for rep in range(n_mc):
        obs, true_att = _sample_panel_dgp(
            n_obs,
            regime="SC_only",
            seed=seed + rep,
            target_kappa=15.0,
            pt_wedge=4.5,
            s1_scale=2.5,
            noise_sd=0.35,
        )
        res_full = estimate_did_sc(
            obs,
            n_folds=2,
            bandwidth=0.45,
            simplex_project=False,
            n_boot=n_boot,
            reestimate_nuisances=True,
            seed=seed + 10000 + rep,
        )
        res_fixed = estimate_did_sc(
            obs,
            n_folds=2,
            bandwidth=0.45,
            simplex_project=False,
            n_boot=n_boot,
            reestimate_nuisances=False,
            seed=seed + 10000 + rep,
        )
        ests.append(res_full.theta_hat)
        full_cis.append(res_full.boot_ci)
        full_ses.append(res_full.boot_se)
        fixed_cis.append(res_fixed.boot_ci)
        fixed_ses.append(res_fixed.boot_se)

    full_sum = _summarize_mc(ests, full_cis, full_ses, true_att)
    fixed_sum = _summarize_mc(ests, fixed_cis, fixed_ses, true_att)
    se_ratio = full_sum["mean_se"] / max(fixed_sum["mean_se"], 1e-12)
    coverage_gain = full_sum["coverage_95"] - fixed_sum["coverage_95"]
    ok = (
        full_sum["coverage_95"] >= 0.86
        and fixed_sum["coverage_95"] < full_sum["coverage_95"]
        and fixed_sum["coverage_95"] <= 0.75
        and se_ratio > 1.35
    )
    return {
        "class": "2_fixed_nuisance_sc_undercoverage_trap",
        "ok": ok,
        "full_eq13_bootstrap": full_sum,
        "fixed_nuisance_bootstrap": fixed_sum,
        "se_ratio_full_over_fixed": round(se_ratio, 4),
        "coverage_restoration_gain": round(coverage_gain, 4),
    }


# ---------------------------------------------------------------------------
# Class 3: kappa(M(x)) Ill-Conditioning Sweep ({2, 10, 50, 200, 1000})
# ---------------------------------------------------------------------------


def run_class3_kappa_ill_conditioning_sweep(
    *, n_mc: int = 30, n_obs: int = 480, n_boot: int = 100, seed: int = 303
) -> dict[str, Any]:
    """Sweep kappa(M) in {2, 10, 50, 200, 1000} verifying analytic SE collapse vs bootstrap + high-kappa gate."""
    kappa_grid = (2.0, 10.0, 50.0, 200.0, 1000.0)
    sweep: list[dict[str, Any]] = []
    for k_idx, target_k in enumerate(kappa_grid):
        ests: list[float] = []
        boot_cis: list[tuple[float, float] | None] = []
        boot_ses: list[float | None] = []
        analytic_cis: list[tuple[float, float] | None] = []
        analytic_ses: list[float | None] = []
        k_p95_vals: list[float] = []
        ill_flag_count = 0
        true_att = 1.0

        for rep in range(n_mc):
            # High signal-to-noise s1_scale=12.0, noise_sd=0.10 so realized kappa(M_hat) tracks
            # target_kappa accurately across 2..1000 without being masked by finite-sample noise floor.
            obs, true_att = _sample_panel_dgp(
                n_obs,
                regime="SC_only",
                seed=seed + k_idx * 1000 + rep,
                target_kappa=target_k,
                pt_wedge=3.5,
                s1_scale=12.0,
                noise_sd=0.10,
            )
            res = estimate_did_sc(
                obs,
                n_folds=2,
                bandwidth=0.45,
                simplex_project=False,
                n_boot=n_boot,
                reestimate_nuisances=True,
                kappa_max=100.0,
                seed=seed + 30000 + k_idx * 1000 + rep,
            )
            ests.append(res.theta_hat)
            boot_cis.append(res.boot_ci)
            boot_ses.append(res.boot_se)
            analytic_cis.append(res.analytic_ci_pt)
            analytic_ses.append(res.analytic_se_pt)
            if res.diagnostics.kappa_p95 is not None:
                k_p95_vals.append(res.diagnostics.kappa_p95)
            if res.diagnostics.ill_conditioned_flag:
                ill_flag_count += 1

        b_sum = _summarize_mc(ests, boot_cis, boot_ses, true_att)
        a_sum = _summarize_mc(ests, analytic_cis, analytic_ses, true_att)
        sweep.append(
            {
                "target_kappa": target_k,
                "mean_realized_kappa_p95": round(sum(k_p95_vals) / max(len(k_p95_vals), 1), 4),
                "ill_conditioned_trigger_rate": round(ill_flag_count / n_mc, 4),
                "boot_rmse": b_sum["rmse"],
                "boot_mean_se": b_sum["mean_se"],
                "boot_coverage_95": b_sum["coverage_95"],
                "analytic_pt_mean_se": a_sum["mean_se"],
                "analytic_pt_coverage_95": a_sum["coverage_95"],
            }
        )

    well_cond = sweep[0]
    ill_200 = sweep[3]
    ill_1000 = sweep[4]
    ok = (
        well_cond["ill_conditioned_trigger_rate"] == 0.0
        and well_cond["boot_coverage_95"] >= 0.85
        and ill_200["mean_realized_kappa_p95"] > 100.0
        and ill_1000["mean_realized_kappa_p95"] > ill_200["mean_realized_kappa_p95"]
        and ill_200["ill_conditioned_trigger_rate"] >= 0.80
        and ill_1000["ill_conditioned_trigger_rate"] >= 0.90
        and ill_200["boot_coverage_95"] > ill_200["analytic_pt_coverage_95"]
        and ill_1000["boot_coverage_95"] > ill_1000["analytic_pt_coverage_95"]
    )
    return {"class": "3_kappa_ill_conditioning_sweep", "ok": ok, "sweep": sweep}


# ---------------------------------------------------------------------------
# Class 4: Staggered Forbidden-Donor vs Fixed-Donor D_{g, eBar} Red-Team
# ---------------------------------------------------------------------------


def run_class4_staggered_forbidden_donor(
    *, n_mc: int = 50, n_per_group: int = 120, n_boot: int = 100, seed: int = 404
) -> dict[str, Any]:
    """Expose deterministic sign-flip bias from already-treated donors vs fixed-donor D_{g, eBar}."""
    # T = 6 periods (1..6), target cohort g=2 (adopt_time = 4), target ATT(2, 5) = +1.0 (e=1, e_bar=2):
    #   Untreated paths satisfy PT-stg (common untreated change +0.5 from t=3 to t=5 across all cohorts):
    #     g=4 (never treated, ref): [0.0, 0.0, 0.0, 0.2, 0.5, 0.7]
    #     g=3 (never treated):      [2.0, 0.0, 2.0, 2.2, 2.5, 2.7]  (M col: [2, 0, 2])
    #     g=1 (early adopter t=2):  [0.0, 2.0, 0.0, 0.2, 0.5, 0.7]  (M col: [0, 2, 0] - orthogonal!)
    #     g=2 (target cohort t=4):  [0.6, 1.2, 0.6, 0.8, 1.1, 1.3]  (= 0.6*g1 + 0.3*g3 + 0.1*g4 in pre!)
    #   Dynamic treatment effect of early adopter g=1 ramps from 0 in pre-periods to +3.5 at t=5:
    #     - Under fixed donor pool D_{2,2} = {3, 4}: PT-stg holds -> DiD-SC recovers +1.0 cleanly!
    #     - Under forbidden donor pool {1, 3, 4}: well-conditioned Gram (kappa=sqrt(2)) assigns
    #       w_1 = 0.6 -> exact bias = -0.6 * 3.5 = -2.1 -> flips ATT from +1.0 to -1.1 (100% sign-flip)!
    true_att = 1.0
    fixed_ests: list[float] = []
    fixed_cis: list[tuple[float, float] | None] = []
    fixed_ses: list[float | None] = []
    forbid_ests: list[float] = []
    forbid_cis: list[tuple[float, float] | None] = []
    forbid_ses: list[float | None] = []

    mu4 = [0.0, 0.0, 0.0, 0.2, 0.5, 0.7]
    mu3 = [2.0, 0.0, 2.0, 2.2, 2.5, 2.7]
    mu1_unt = [0.0, 2.0, 0.0, 0.2, 0.5, 0.7]
    mu2_unt = [0.6 * mu1_unt[t] + 0.3 * mu3[t] + 0.1 * mu4[t] for t in range(6)]
    tau1 = [0.0, 0.0, 0.0, 2.0, 3.5, 4.5]

    for rep in range(n_mc):
        rng = random.Random(seed + rep)
        obs: list[StaggeredObservation] = []
        specs = [
            (1, 2, [mu1_unt[t] + tau1[t] for t in range(6)]),
            (2, 4, [mu2_unt[t] + (true_att if t >= 3 else 0.0) for t in range(6)]),
            (3, None, mu3),
            (4, None, mu4),
        ]
        for g, adm, path in specs:
            for _ in range(n_per_group):
                ys = tuple(path[t] + rng.gauss(0.0, 0.35) for t in range(6))
                obs.append(StaggeredObservation(outcomes=ys, group=g, adopt_time=adm, x=0.5))

        res_fix = estimate_staggered_cohort_att(
            obs, treated_group=2, event_e=1, e_bar=2, donor_mode="fixed", n_boot=n_boot, seed=seed + 5000 + rep
        )
        res_bad = estimate_staggered_cohort_att(
            obs, treated_group=2, event_e=1, e_bar=2, donor_mode="forbidden", n_boot=n_boot, seed=seed + 5000 + rep
        )
        fixed_ests.append(res_fix["theta_hat"])
        fixed_cis.append(tuple(res_fix["boot_ci"]) if res_fix["boot_ci"] else None)
        fixed_ses.append(res_fix["boot_se"])
        forbid_ests.append(res_bad["theta_hat"])
        forbid_cis.append(tuple(res_bad["boot_ci"]) if res_bad["boot_ci"] else None)
        forbid_ses.append(res_bad["boot_se"])

    fix_sum = _summarize_mc(fixed_ests, fixed_cis, fixed_ses, true_att)
    bad_sum = _summarize_mc(forbid_ests, forbid_cis, forbid_ses, true_att)
    sign_flip_rate = sum(1 for e in forbid_ests if e < 0.0) / n_mc
    ok = (
        abs(fix_sum["bias"]) < 0.06
        and fix_sum["coverage_95"] >= 0.88
        and bad_sum["mean_est"] < -0.5
        and bad_sum["bias"] < -1.5
        and sign_flip_rate >= 0.95
    )
    return {
        "class": "4_staggered_forbidden_donor_trap",
        "ok": ok,
        "fixed_donor_cor9": fix_sum,
        "forbidden_donor_contaminated": bad_sum,
        "forbidden_sign_flip_rate": round(sign_flip_rate, 4),
    }


def run_all_redteam_classes(
    *, fast: bool = False, seed: int = 20261225
) -> dict[str, Any]:
    if fast:
        c1 = run_class1_three_dgp_calibration(n_mc=15, n_obs=360, n_boot=60, seed=seed + 100)
        c2 = run_class2_fixed_nuisance_sc_trap(n_mc=20, n_obs=360, n_boot=60, seed=seed + 200)
        c3 = run_class3_kappa_ill_conditioning_sweep(n_mc=12, n_obs=360, n_boot=60, seed=seed + 300)
        c4 = run_class4_staggered_forbidden_donor(n_mc=25, n_per_group=100, n_boot=80, seed=seed + 400)
    else:
        c1 = run_class1_three_dgp_calibration(n_mc=40, n_obs=480, n_boot=100, seed=seed + 100)
        c2 = run_class2_fixed_nuisance_sc_trap(n_mc=50, n_obs=440, n_boot=120, seed=seed + 200)
        c3 = run_class3_kappa_ill_conditioning_sweep(n_mc=30, n_obs=480, n_boot=100, seed=seed + 300)
        c4 = run_class4_staggered_forbidden_donor(n_mc=50, n_per_group=120, n_boot=100, seed=seed + 400)

    classes = [c1, c2, c3, c4]
    passed = sum(1 for c in classes if c["ok"])
    return {
        "schema_version": "causalsynthcert.redteam_suite.v1",
        "ok": passed == len(classes),
        "verdict": "PASS_4_OF_4_REDTEAM" if passed == len(classes) else "FAIL_REDTEAM",
        "classes_passed": passed,
        "classes_total": len(classes),
        "mode": "fast" if fast else "full",
        "gpu_vram_mib": 0,
        "results": {
            "class1_three_dgp_calibration": c1,
            "class2_fixed_nuisance_sc_trap": c2,
            "class3_kappa_ill_conditioning_sweep": c3,
            "class4_staggered_forbidden_donor": c4,
        },
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="CausalSynthCert 4-Class Monte Carlo Red-Team Stress Suite")
    ap.add_argument("--fast", action="store_true", help="Compact fast mode for unit tests")
    ap.add_argument("--write", default="", help="Optional path to write deterministic JSON receipt")
    args = ap.parse_args(argv)

    rep = run_all_redteam_classes(fast=args.fast)
    text = json.dumps(rep, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if rep["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
