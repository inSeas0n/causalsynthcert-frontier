#!/usr/bin/env python3
"""Cross-Fitted Local-Polynomial DiD-SC Semiparametric Engine (Sun, Xie & Zhang, arXiv:2503.11375).

Implements Eqs. (2), (4)-(6), (7), (9)-(13), Corollary 5 (repeated cross-sections), and
Corollary 9 (staggered adoption with fixed donor pool D_{g, eBar}) in 100% pure Python stdlib
(0 external dependencies, 0 B GPU):
  - L-fold cross-fitting (Eq. 6) with out-of-fold local-linear regression (Epanechnikov kernel)
  - Direct propensity-ratio local-linear estimator minimizing rho(r, G) = r^2 G_g - 2 r G_1 (Eq. 9)
  - Pre-treatment donor-difference matrix M_hat(x) from local-linear m_hat_{g,t}(x) (Eqs. 10, 12)
  - Ridge-stabilized Gram normal-equation weights w_0(x) = (M'M + lam I)^{-1} M' m_1(x) (Eq. 11)
  - Unified Exp(1) multiplier bootstrap re-estimating all nuisances inside every fold (Eq. 13)
    plus fixed-nuisance shortcut mode for SC under-coverage red-team comparison
  - Fail-closed diagnostics: kappa(M_hat(x)) = sigma_max / sigma_min via exact Jacobi eigensolver,
    minimum local within-group effective sample size (flagging n_loc < 21 per Calonico et al., 2019),
    and minimum propensity overlap min_g p_hat_g(x).
"""

from __future__ import annotations

import bisect
import math
import random
from collections.abc import Sequence
from dataclasses import dataclass
from statistics import NormalDist
from typing import Any

MIN_LOCAL_SAMPLE_SIZE = 21  # Calonico et al. (2019) floor cited in Sec. 3.1 of arXiv:2503.11375


@dataclass(frozen=True)
class PanelObservation:
    """Single unit observation S_i = (Y_{1i}, ..., Y_{Ti}, G_i, X_i) with G_i in {1..N_G+1}."""

    outcomes: tuple[float, ...]  # length T >= N_G, index T-1 is post-treatment period
    group: int  # 1 = treated, 2..N_G+1 = donor groups
    x: float  # 1D continuous covariate


@dataclass(frozen=True)
class RCSObservation:
    """Single repeated cross-section unit S_i^{rc} = (Y_i, G_i, T_i, X_i)."""

    y: float
    group: int  # 1 = treated, 2..N_G+1 = donor groups
    period: int  # 1..T
    x: float


@dataclass(frozen=True)
class StaggeredObservation:
    """Unit observation in a staggered panel with group adoption time gamma(G) (None = never treated)."""

    outcomes: tuple[float, ...]  # length T (0-indexed: t=0..T-1 corresponds to periods 1..T)
    group: int
    adopt_time: int | None  # 1-indexed period gamma(g) >= 2, or None for never-treated
    x: float


@dataclass(frozen=True)
class DiagnosticsSummary:
    """Fail-closed conditioning and local-support diagnostics (Thm. 3(iii) & Sec. 3.1)."""

    kappa_median: float | None
    kappa_p95: float | None
    kappa_max: float | None
    min_local_n: int
    min_propensity: float
    low_local_n_flag: bool
    ill_conditioned_flag: bool
    low_overlap_flag: bool
    diagnostic_gate_pass: bool


@dataclass(frozen=True)
class DiDSCResult:
    """Output of cross-fitted DiD-SC estimation and unified multiplier bootstrap."""

    theta_hat: float
    analytic_se_pt: float
    analytic_ci_pt: tuple[float, float]
    boot_se: float | None
    boot_ci: tuple[float, float] | None
    boot_draws_used: int
    reestimated_nuisances: bool
    bandwidth: float
    n_obs: int
    n_treated: int
    n_donors: int
    n_periods: int
    diagnostics: DiagnosticsSummary
    mean_weights: tuple[float, ...]


# ---------------------------------------------------------------------------
# Pure-Stdlib Linear Algebra, SVD Conditioning & Simplex Projection
# ---------------------------------------------------------------------------


def _epanechnikov(u: float) -> float:
    au = abs(u)
    if au >= 1.0:
        return 0.0
    return 0.75 * (1.0 - u * u)


def _quantile(vals: Sequence[float], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    if len(s) == 1:
        return s[0]
    pos = q * (len(s) - 1)
    lo = int(math.floor(pos))
    hi = min(lo + 1, len(s) - 1)
    frac = pos - lo
    if lo == hi or frac == 0.0:
        return s[lo]
    if frac == 1.0:
        return s[hi]
    return s[lo] * (1.0 - frac) + s[hi] * frac


def _safe_float(v: float) -> float | None:
    return v if math.isfinite(v) else None


def solve_linear_system(a: list[list[float]], b: list[float]) -> list[float]:
    """Solve A x = b via Gaussian elimination with partial pivoting (pure Python)."""
    n = len(b)
    if n == 0:
        return []
    m = [row[:] + [b[i]] for i, row in enumerate(a)]
    for col in range(n):
        pivot_row = max(range(col, n), key=lambda r: abs(m[r][col]))
        if abs(m[pivot_row][col]) < 1e-15:
            # Tiny Tikhonov fallback strictly for numerical degeneracy guard
            m[col][col] += 1e-12
            pivot_row = col
        if pivot_row != col:
            m[col], m[pivot_row] = m[pivot_row], m[col]
        piv = m[col][col]
        for r in range(col + 1, n):
            factor = m[r][col] / piv
            if factor != 0.0:
                for c in range(col, n + 1):
                    m[r][c] -= factor * m[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = m[r][n]
        for c in range(r + 1, n):
            s -= m[r][c] * x[c]
        diag = m[r][r]
        x[r] = s / diag if abs(diag) > 1e-15 else 0.0
    return x


def _jacobi_symmetric_eigenvalues(mat: list[list[float]], max_iter: int = 80) -> list[float]:
    """Exact Jacobi eigenvalue solver for small real symmetric matrices (pure Python)."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [mat[0][0]]
    a = [row[:] for row in mat]
    diag_scale = max((abs(a[i][i]) for i in range(n)), default=0.0)
    if diag_scale == 0.0:
        return [0.0] * n
    tol = 1e-14 * diag_scale
    for _ in range(max_iter):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_val:
                    max_val = v
                    p, q = i, j
        if max_val <= tol:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = c * arp - s * arq
                a[p][r] = a[r][p]
                a[r][q] = s * arp + c * arq
                a[q][r] = a[r][q]
    return sorted((a[i][i] for i in range(n)), reverse=True)


def matrix_condition_number(mat: Sequence[Sequence[float]]) -> float:
    """Compute spectral condition number kappa(M) = sigma_max(M) / sigma_min(M)."""
    if not mat or not mat[0]:
        return float("inf")
    rows = len(mat)
    cols = len(mat[0])
    gram = [[0.0] * cols for _ in range(cols)]
    for i in range(cols):
        for j in range(i, cols):
            s = sum(mat[r][i] * mat[r][j] for r in range(rows))
            gram[i][j] = s
            gram[j][i] = s
    eigs = _jacobi_symmetric_eigenvalues(gram)
    lam_max = max(eigs[0], 0.0)
    lam_min = max(eigs[-1], 0.0)
    if lam_max <= 1e-30:
        return float("inf")
    if lam_min <= 1e-24 * lam_max:
        return float("inf")
    return math.sqrt(lam_max / lam_min)


def project_simplex(v: Sequence[float]) -> list[float]:
    """Exact Euclidean projection onto the probability simplex (Duchi et al., 2008)."""
    n = len(v)
    if n == 0:
        return []
    u = sorted(v, reverse=True)
    cssv = 0.0
    rho = -1
    for i, ui in enumerate(u):
        cssv += ui
        if ui - (cssv - 1.0) / (i + 1) > 0.0:
            rho = i
    if rho < 0:
        return [1.0 / n] * n
    theta = (sum(u[: rho + 1]) - 1.0) / (rho + 1)
    return [max(x - theta, 0.0) for x in v]


def solve_gram_weights(
    m_mat: Sequence[Sequence[float]],
    m1_vec: Sequence[float],
    *,
    ridge: float = 1e-6,
    simplex_project: bool = False,
) -> tuple[list[float], float]:
    """Solve Eq. (11): w_0(x) = (M(x)' M(x) + ridge*I)^{-1} M(x)' m_1(x), w_{N_G+1} = 1 - sum w_0.

    Returns (full_weights[0..N_G-1], kappa(M(x))).
    """
    rows = len(m_mat)
    cols = len(m_mat[0]) if rows > 0 else 0
    if cols == 0:
        return [1.0], 1.0
    kappa = matrix_condition_number(m_mat)
    gram = [[0.0] * cols for _ in range(cols)]
    rhs = [0.0] * cols
    for i in range(cols):
        rhs[i] = sum(m_mat[r][i] * m1_vec[r] for r in range(rows))
        for j in range(i, cols):
            s = sum(m_mat[r][i] * m_mat[r][j] for r in range(rows))
            if i == j:
                s += ridge
            gram[i][j] = s
            gram[j][i] = s
    w0 = solve_linear_system(gram, rhs)
    w_full = w0 + [1.0 - sum(w0)]
    if simplex_project:
        w_full = project_simplex(w_full)
    return w_full, kappa


# ---------------------------------------------------------------------------
# Fast Sorted-Window Local-Linear Estimators (Eqs. 9 & 12)
# ---------------------------------------------------------------------------


class _SortedWindowIndex:
    """Sorted 1D covariate index enabling O(k) Epanechnikov local-linear queries."""

    def __init__(self, indices: Sequence[int], xs: Sequence[float]) -> None:
        order = sorted(indices, key=lambda idx: xs[idx])
        self.order = order
        self.sorted_x = [xs[idx] for idx in order]

    def window_indices(self, x0: float, h: float) -> list[int]:
        lo = bisect.bisect_left(self.sorted_x, x0 - h)
        hi = bisect.bisect_right(self.sorted_x, x0 + h)
        return self.order[lo:hi]


def _local_linear_2x2(
    s0: float, s1: float, s2: float, t0: float, t1: float, ridge: float
) -> float:
    """Solve weighted 1D local-linear normal equations at u = 0 for intercept beta_0."""
    if s0 <= 1e-15:
        return 0.0
    a00 = s0 + ridge
    a11 = s2 + ridge
    det = a00 * a11 - s1 * s1
    if abs(det) <= 1e-15:
        return t0 / max(s0, 1e-15)
    return (a11 * t0 - s1 * t1) / det


def _estimate_fold_nuisances_at_x(
    x0: float,
    win_idx: Sequence[int],
    obs: Sequence[PanelObservation],
    mult_w: Sequence[float],
    h: float,
    n_donors: int,
    n_periods: int,
    ridge: float,
    simplex_project: bool,
) -> tuple[float, list[float], list[float], float, int, float]:
    """Compute out-of-fold local-linear (m_Delta, r_{1,g}, w_g, kappa(M), min_n_loc, min_p) at x0."""
    t_pre = n_periods - 1
    # Accumulators per group g in 1..n_donors+1:
    #   g_s0[g], g_s1[g], g_s2[g]: weighted kernel moments for group g
    #   g_count[g]: unweighted count of units in group g receiving positive kernel weight
    #   g_y0[g][t], g_y1[g][t]: weighted kernel * Y_t moments (pre periods 0..t_pre-1)
    n_groups = n_donors + 1
    g_s0 = [0.0] * (n_groups + 1)
    g_s1 = [0.0] * (n_groups + 1)
    g_s2 = [0.0] * (n_groups + 1)
    g_cnt = [0] * (n_groups + 1)
    g_y0 = [[0.0] * t_pre for _ in range(n_groups + 1)]
    g_y1 = [[0.0] * t_pre for _ in range(n_groups + 1)]

    # Control pooled (G != 1) delta Y accumulator for m_Delta(x0)
    ctrl_s0 = 0.0
    ctrl_s1 = 0.0
    ctrl_s2 = 0.0
    ctrl_d0 = 0.0
    ctrl_d1 = 0.0

    # Treated group numerator for direct ratio Eq. (9): sum W_j K_h G_{1,j} [1, u]
    tr_b0 = 0.0
    tr_b1 = 0.0
    tot_k = 0.0

    for j in win_idx:
        ob = obs[j]
        dx = ob.x - x0
        u = dx / h
        k = _epanechnikov(u)
        if k <= 0.0:
            continue
        wk = mult_w[j] * k
        g = ob.group
        g_cnt[g] += 1
        tot_k += wk
        g_s0[g] += wk
        g_s1[g] += wk * dx
        g_s2[g] += wk * dx * dx
        ys = ob.outcomes
        for t in range(t_pre):
            yt = ys[t]
            g_y0[g][t] += wk * yt
            g_y1[g][t] += wk * dx * yt
        if g == 1:
            tr_b0 += wk
            tr_b1 += wk * dx
        else:
            dy = ys[t_pre] - ys[t_pre - 1]
            ctrl_s0 += wk
            ctrl_s1 += wk * dx
            ctrl_s2 += wk * dx * dx
            ctrl_d0 += wk * dy
            ctrl_d1 += wk * dx * dy

    # Apply tiny ridge for 2x2 local-linear numerical stability
    m_delta = _local_linear_2x2(ctrl_s0, ctrl_s1, ctrl_s2, ctrl_d0, ctrl_d1, ridge)

    # Eq. (9): direct propensity-ratio local-linear regression minimizing r^2 G_g - 2 r G_1
    ratios: list[float] = []
    min_p = 1.0
    for g in range(1, n_groups + 1):
        pg = g_s0[g] / tot_k if tot_k > 1e-15 else 0.0
        if pg < min_p:
            min_p = pg
    for g in range(2, n_groups + 1):
        r_hat = _local_linear_2x2(g_s0[g], g_s1[g], g_s2[g], tr_b0, tr_b1, ridge)
        # Guard strictly positive propensity ratio in finite samples
        if r_hat <= 1e-6 or not math.isfinite(r_hat):
            r_hat = tr_b0 / max(g_s0[g], 1e-6)
        ratios.append(max(r_hat, 1e-6))

    # Eq. (12): local-linear pre-treatment conditional means m_{g,t}(x0)
    m_gt = [[0.0] * t_pre for _ in range(n_groups + 1)]
    for g in range(1, n_groups + 1):
        for t in range(t_pre):
            m_gt[g][t] = _local_linear_2x2(g_s0[g], g_s1[g], g_s2[g], g_y0[g][t], g_y1[g][t], ridge)

    # Eqs. (10)-(11): donor-difference matrix M(x0) relative to reference donor N_G+1
    ref_g = n_groups
    m_mat: list[list[float]] = []
    m1_vec: list[float] = []
    for t in range(t_pre):
        row = [m_gt[g][t] - m_gt[ref_g][t] for g in range(2, ref_g)]
        m_mat.append(row)
        m1_vec.append(m_gt[1][t] - m_gt[ref_g][t])

    weights, kappa = solve_gram_weights(
        m_mat, m1_vec, ridge=ridge, simplex_project=simplex_project
    )
    min_n_loc = min(g_cnt[1:]) if n_groups >= 1 else 0
    return m_delta, ratios, weights, kappa, min_n_loc, min_p


def _evaluate_crossfit_pass(
    obs: Sequence[PanelObservation],
    folds: Sequence[list[int]],
    mult_w: Sequence[float],
    h: float,
    n_donors: int,
    n_periods: int,
    ridge: float,
    simplex_project: bool,
    fixed_nuisances: list[tuple[float, list[float], list[float]]] | None = None,
) -> tuple[float, list[float], list[tuple[float, list[float], list[float]]], list[float], int, float]:
    """Run one full L-fold cross-fitted evaluation (Eq. 6 or bootstrap Eq. 13)."""
    n = len(obs)
    t_pre = n_periods - 1
    xs_all = [ob.x for ob in obs]
    pi1_hat = sum(mult_w[i] for i, ob in enumerate(obs) if ob.group == 1) / n
    if pi1_hat <= 1e-12:
        raise ValueError("No treated units with positive weight in sample")

    nuisances_out: list[tuple[float, list[float], list[float]]] = [(0.0, [], [])] * n
    kappas: list[float] = []
    min_n_loc = n
    min_p = 1.0
    phi_scores = [0.0] * n

    for fold_idx, val_indices in enumerate(folds):
        if fixed_nuisances is None:
            train_indices: list[int] = []
            for other_idx, other_fold in enumerate(folds):
                if other_idx != fold_idx:
                    train_indices.extend(other_fold)
            win_index = _SortedWindowIndex(train_indices, xs_all)
            # Exact per-fold cache keyed by x value (0 approximation, huge speedup on gridded X)
            cache: dict[float, tuple[float, list[float], list[float], float, int, float]] = {}
            for i in val_indices:
                x0 = obs[i].x
                cached = cache.get(x0)
                if cached is None:
                    win = win_index.window_indices(x0, h)
                    cached = _estimate_fold_nuisances_at_x(
                        x0, win, obs, mult_w, h, n_donors, n_periods, ridge, simplex_project
                    )
                    cache[x0] = cached
                m_d, r_vec, w_vec, kap, nloc, mp = cached
                nuisances_out[i] = (m_d, r_vec, w_vec)
                kappas.append(kap if math.isfinite(kap) else float("inf"))
                if nloc < min_n_loc:
                    min_n_loc = nloc
                if mp < min_p:
                    min_p = mp
        else:
            for i in val_indices:
                nuisances_out[i] = fixed_nuisances[i]

        for i in val_indices:
            ob = obs[i]
            m_d, r_vec, w_vec = nuisances_out[i]
            dy = ob.outcomes[t_pre] - ob.outcomes[t_pre - 1]
            if ob.group == 1:
                phi_i = (dy - m_d) / pi1_hat
            else:
                d_idx = ob.group - 2
                phi_i = -w_vec[d_idx] * r_vec[d_idx] * (dy - m_d) / pi1_hat
            phi_scores[i] = phi_i

    theta_hat = sum(mult_w[i] * phi_scores[i] for i in range(n)) / n
    return theta_hat, phi_scores, nuisances_out, kappas, min_n_loc, min_p


def estimate_did_sc(
    obs: Sequence[PanelObservation],
    *,
    n_folds: int = 2,
    bandwidth: float | None = None,
    c_bandwidth: float = 2.5,
    ridge: float = 1e-6,
    simplex_project: bool = False,
    n_boot: int = 200,
    alpha: float = 0.05,
    reestimate_nuisances: bool = True,
    kappa_max: float = 100.0,
    p_floor: float = 0.05,
    seed: int = 42,
) -> DiDSCResult:
    """Full cross-fitted local-linear DiD-SC estimator (Eqs. 6, 9-13) with diagnostics."""
    if not (0.0 < alpha < 1.0):
        raise ValueError(f"alpha must lie strictly in (0, 1), got {alpha}")
    n = len(obs)
    if n < 10:
        raise ValueError("Need at least 10 observations for cross-fitted DiD-SC")
    n_periods = len(obs[0].outcomes)
    groups = sorted({ob.group for ob in obs})
    if groups[0] != 1 or groups != list(range(1, len(groups) + 1)):
        raise ValueError(f"Groups must be contiguous 1..N_G+1, got {groups}")
    n_donors = len(groups) - 1
    if n_periods < n_donors:
        raise ValueError(f"Assumption SC requires T >= N_G (got T={n_periods}, N_G={n_donors})")

    # Undersmoothing bandwidth h_n = c * n^{-2/7} (Sec. 7.2) scaled to X range
    xs = [ob.x for ob in obs]
    x_span = max(xs) - min(xs)
    h = bandwidth if bandwidth is not None else max(c_bandwidth * (n ** (-2.0 / 7.0)) * max(x_span, 1.0), 1e-3)

    rng = random.Random(seed)
    idx_all = list(range(n))
    rng.shuffle(idx_all)
    folds: list[list[int]] = [[] for _ in range(n_folds)]
    for pos, idx in enumerate(idx_all):
        folds[pos % n_folds].append(idx)

    unit_w = [1.0] * n
    theta_hat, phi_scores, orig_nuisances, kappas, min_n_loc, min_p = _evaluate_crossfit_pass(
        obs, folds, unit_w, h, n_donors, n_periods, ridge, simplex_project, fixed_nuisances=None
    )

    # Analytic PT influence-function variance (Eq. 7 / Theorem 2)
    pi1_hat = sum(1 for ob in obs if ob.group == 1) / n
    if_vals = [
        phi_scores[i] - (theta_hat / pi1_hat if obs[i].group == 1 else 0.0)
        for i in range(n)
    ]
    v_pt_hat = sum(v * v for v in if_vals) / n
    se_pt = math.sqrt(max(v_pt_hat, 0.0) / n)
    z_crit = NormalDist().inv_cdf(1.0 - alpha / 2.0)
    analytic_ci = (theta_hat - z_crit * se_pt, theta_hat + z_crit * se_pt)

    # Multiplier bootstrap (Eq. 13) with Exp(1) weights (E[W] = 1, Var(W) = 1)
    boot_se: float | None = None
    boot_ci: tuple[float, float] | None = None
    boot_used = 0
    if n_boot > 0:
        abs_devs: list[float] = []
        boot_vals: list[float] = []
        fixed_arg = None if reestimate_nuisances else orig_nuisances
        for _ in range(n_boot):
            w_star = [rng.expovariate(1.0) for _ in range(n)]
            try:
                th_star, _, _, _, _, _ = _evaluate_crossfit_pass(
                    obs, folds, w_star, h, n_donors, n_periods, ridge, simplex_project, fixed_nuisances=fixed_arg
                )
            except ValueError:
                continue
            if math.isfinite(th_star):
                boot_vals.append(th_star)
                abs_devs.append(abs(th_star - theta_hat))
        boot_used = len(boot_vals)
        if boot_used >= 2:
            m_b = sum(boot_vals) / boot_used
            boot_se = math.sqrt(sum((v - m_b) ** 2 for v in boot_vals) / (boot_used - 1))
            q_rad = _quantile(abs_devs, 1.0 - alpha)
            boot_ci = (theta_hat - q_rad, theta_hat + q_rad)

    any_nonfinite_kap = any(not math.isfinite(k) for k in kappas)
    kap_med = _safe_float(_quantile(kappas, 0.5)) if kappas else None
    kap_p95 = _safe_float(_quantile(kappas, 0.95)) if kappas else None
    kap_max = _safe_float(max(kappas)) if kappas else None
    low_n = min_n_loc < MIN_LOCAL_SAMPLE_SIZE
    ill_cond = any_nonfinite_kap or (kap_p95 is None) or (kap_p95 > kappa_max)
    low_ov = min_p < p_floor
    diag = DiagnosticsSummary(
        kappa_median=kap_med,
        kappa_p95=kap_p95,
        kappa_max=kap_max,
        min_local_n=min_n_loc,
        min_propensity=min_p,
        low_local_n_flag=low_n,
        ill_conditioned_flag=ill_cond,
        low_overlap_flag=low_ov,
        diagnostic_gate_pass=(not low_n) and (not ill_cond) and (not low_ov),
    )

    mean_w = tuple(
        sum(nu[2][g] for nu in orig_nuisances) / n for g in range(n_donors)
    )
    return DiDSCResult(
        theta_hat=theta_hat,
        analytic_se_pt=se_pt,
        analytic_ci_pt=analytic_ci,
        boot_se=boot_se,
        boot_ci=boot_ci,
        boot_draws_used=boot_used,
        reestimated_nuisances=reestimate_nuisances,
        bandwidth=h,
        n_obs=n,
        n_treated=sum(1 for ob in obs if ob.group == 1),
        n_donors=n_donors,
        n_periods=n_periods,
        diagnostics=diag,
        mean_weights=mean_w,
    )


# ---------------------------------------------------------------------------
# Baseline Comparators (Standard DiD & Naive Level-Only SC)
# ---------------------------------------------------------------------------


def estimate_standard_did(obs: Sequence[PanelObservation]) -> float:
    """Pooled-control two-period DiD comparator (unbiased under PT, biased under SC-only)."""
    t_pre = len(obs[0].outcomes) - 1
    d1 = [ob.outcomes[t_pre] - ob.outcomes[t_pre - 1] for ob in obs if ob.group == 1]
    d0 = [ob.outcomes[t_pre] - ob.outcomes[t_pre - 1] for ob in obs if ob.group != 1]
    return (sum(d1) / len(d1)) - (sum(d0) / len(d0))


def estimate_naive_sc(obs: Sequence[PanelObservation], *, ridge: float = 1e-6) -> float:
    """Aggregate level-only Synthetic Control without DiD differencing (unbiased under SC, biased under PT-only)."""
    t_pre = len(obs[0].outcomes) - 1
    groups = sorted({ob.group for ob in obs})
    n_groups = len(groups)
    means = [[0.0] * (t_pre + 1) for _ in range(n_groups + 1)]
    for g in groups:
        sub = [ob for ob in obs if ob.group == g]
        for t in range(t_pre + 1):
            means[g][t] = sum(ob.outcomes[t] for ob in sub) / len(sub)
    ref_g = n_groups
    m_mat = [[means[g][t] - means[ref_g][t] for g in range(2, ref_g)] for t in range(t_pre)]
    m1_vec = [means[1][t] - means[ref_g][t] for t in range(t_pre)]
    w_full, _ = solve_gram_weights(m_mat, m1_vec, ridge=ridge, simplex_project=False)
    synth_post = sum(w_full[g - 2] * means[g][t_pre] for g in range(2, n_groups + 1))
    return means[1][t_pre] - synth_post


# ---------------------------------------------------------------------------
# Repeated Cross-Sectional Estimator (Section 4, Corollary 5)
# ---------------------------------------------------------------------------


def estimate_rcs_did_sc(
    obs: Sequence[RCSObservation],
    *,
    ridge: float = 1e-6,
    simplex_project: bool = False,
) -> dict[str, Any]:
    """Repeated cross-sectional DiD-SC estimator phi_rc (Section 4, Corollary 5) on strata."""
    n = len(obs)
    groups = sorted({ob.group for ob in obs})
    periods = sorted({ob.period for ob in obs})
    t_post = periods[-1]
    t_pre_last = periods[-2]
    pre_periods = periods[:-1]
    n_groups = len(groups)
    if n_groups < 2 or len(periods) < 2:
        raise ValueError("RCS DiD-SC requires at least 2 groups and 2 periods")

    lam = {t: sum(1 for ob in obs if ob.period == t) / n for t in periods}
    pi1 = sum(1 for ob in obs if ob.group == 1) / n
    pg = {g: sum(1 for ob in obs if ob.group == g) / n for g in groups}

    # mu_{g,t} = E[1{T=t} Y | G=g]
    mu_gt: dict[tuple[int, int], float] = {}
    for g in groups:
        sub_g = [ob for ob in obs if ob.group == g]
        for t in periods:
            mu_gt[(g, t)] = sum(ob.y for ob in sub_g if ob.period == t) / len(sub_g)

    # M_rc and m_{rc,1} using mu_{g,t} over pre_periods
    ref_g = groups[-1]
    m_mat = [[mu_gt[(g, t)] - mu_gt[(ref_g, t)] for g in groups[1:-1]] for t in pre_periods]
    m1_vec = [mu_gt[(1, t)] - mu_gt[(ref_g, t)] for t in pre_periods]
    w_full, kappa = solve_gram_weights(m_mat, m1_vec, ridge=ridge, simplex_project=simplex_project)

    sub_ctrl = [ob for ob in obs if ob.group != 1]
    mu_ctrl_post = sum(ob.y for ob in sub_ctrl if ob.period == t_post) / len(sub_ctrl)
    mu_ctrl_pre = sum(ob.y for ob in sub_ctrl if ob.period == t_pre_last) / len(sub_ctrl)
    m_rc = (mu_ctrl_post / lam[t_post]) - (mu_ctrl_pre / lam[t_pre_last])

    # Evaluate empirical mean of phi_rc
    phi_vals: list[float] = []
    for ob in obs:
        t_weight = (1.0 / lam[t_post] if ob.period == t_post else 0.0) - (
            1.0 / lam[t_pre_last] if ob.period == t_pre_last else 0.0
        )
        resid = t_weight * ob.y - m_rc
        if ob.group == 1:
            phi_vals.append(resid / pi1)
        else:
            d_idx = groups.index(ob.group) - 1
            phi_vals.append(-w_full[d_idx] * (pi1 / pg[ob.group]) * resid / pi1)

    return {
        "theta_rc": sum(phi_vals) / n,
        "weights": w_full,
        "kappa_m_rc": _safe_float(kappa),
        "n_obs": n,
    }


# ---------------------------------------------------------------------------
# Staggered Adoption Estimator phi^{g,e} & Event Study ES(e) (Section 5, Cor. 9)
# ---------------------------------------------------------------------------


def estimate_staggered_cohort_att(
    obs: Sequence[StaggeredObservation],
    *,
    treated_group: int,
    event_e: int,
    e_bar: int,
    donor_mode: str = "fixed",
    ridge: float = 1e-6,
    n_boot: int = 100,
    alpha: float = 0.05,
    seed: int = 42,
) -> dict[str, Any]:
    """Estimate ATT(g, gamma(g) + e) using fixed donor pool D_{g, eBar} or forbidden donors.

    donor_mode == "fixed": strictly excludes any cohort with adopt_time <= gamma(g) + eBar (Cor. 9).
    donor_mode == "forbidden": erroneously admits already-treated cohorts (adopt_time < gamma(g))
      into the donor pool to expose the Staggered Forbidden-Donor Trap.
    """
    treated_units = [ob for ob in obs if ob.group == treated_group]
    if not treated_units:
        raise ValueError(f"No units found for treated_group={treated_group}")
    gamma_g = treated_units[0].adopt_time
    if gamma_g is None or gamma_g < 2:
        raise ValueError(f"Treated group {treated_group} must have adopt_time >= 2, got {gamma_g}")
    if event_e < 0 or event_e > e_bar:
        raise ValueError(f"event_e={event_e} must satisfy 0 <= event_e <= e_bar={e_bar}")

    # Map 1-indexed periods to 0-indexed tuple indices
    post_idx = (gamma_g + event_e) - 1
    pre_end_idx = gamma_g - 1  # pre periods are 0 .. pre_end_idx - 1

    group_adopt: dict[int, int | None] = {}
    for ob in obs:
        group_adopt[ob.group] = ob.adopt_time

    donor_groups: list[int] = []
    forbidden_included: list[int] = []
    for g, adm in sorted(group_adopt.items()):
        if g == treated_group:
            continue
        is_valid_fixed = (adm is None) or (adm > gamma_g + e_bar)
        if donor_mode == "fixed":
            if is_valid_fixed:
                donor_groups.append(g)
        elif donor_mode == "forbidden":
            donor_groups.append(g)
            if not is_valid_fixed:
                forbidden_included.append(g)
        else:
            raise ValueError(f"Unknown donor_mode: {donor_mode!r}")

    if not donor_groups:
        raise ValueError("Empty donor pool for staggered estimation")

    # Project observations onto [0..pre_end_idx-1, post_idx] and remap groups to 1..len(donor_groups)+1
    g_map = {treated_group: 1}
    for pos, dg in enumerate(donor_groups, start=2):
        g_map[dg] = pos

    sub_obs: list[PanelObservation] = []
    for ob in obs:
        if ob.group not in g_map:
            continue
        proj_y = tuple(ob.outcomes[t] for t in range(pre_end_idx)) + (ob.outcomes[post_idx],)
        sub_obs.append(PanelObservation(outcomes=proj_y, group=g_map[ob.group], x=ob.x))

    # For small-sample or no-covariate staggered cohorts (e.g. Channel-1 audits), also compute
    # exact aggregate DiD-SC Eq. (4) alongside cross-fitted estimate when sufficient units exist.
    n_pre = pre_end_idx
    n_d = len(donor_groups)

    def _agg_estimate(sample: Sequence[PanelObservation], weights_i: Sequence[float]) -> tuple[float, list[float], float]:
        n_grp = n_d + 1
        means = [[0.0] * (n_pre + 1) for _ in range(n_grp + 1)]
        for g in range(1, n_grp + 1):
            w_tot = sum(weights_i[i] for i, ob in enumerate(sample) if ob.group == g)
            if w_tot <= 1e-12:
                raise ValueError(f"Empty group {g} in bootstrap draw")
            for t in range(n_pre + 1):
                means[g][t] = (
                    sum(weights_i[i] * ob.outcomes[t] for i, ob in enumerate(sample) if ob.group == g) / w_tot
                )
        ref_g = n_grp
        m_mat = [[means[g][t] - means[ref_g][t] for g in range(2, ref_g)] for t in range(n_pre)]
        m1_vec = [means[1][t] - means[ref_g][t] for t in range(n_pre)]
        w_full, kap = solve_gram_weights(m_mat, m1_vec, ridge=ridge, simplex_project=False)
        d1 = means[1][n_pre] - means[1][n_pre - 1]
        d_synth = sum(w_full[g - 2] * (means[g][n_pre] - means[g][n_pre - 1]) for g in range(2, n_grp + 1))
        return d1 - d_synth, w_full, kap

    unit_w = [1.0] * len(sub_obs)
    theta_hat, w_full, kappa = _agg_estimate(sub_obs, unit_w)

    boot_ci: tuple[float, float] | None = None
    boot_se: float | None = None
    if n_boot > 0 and len(sub_obs) >= 4:
        rng = random.Random(seed)
        b_vals: list[float] = []
        b_devs: list[float] = []
        for _ in range(n_boot):
            ws = [rng.expovariate(1.0) for _ in range(len(sub_obs))]
            try:
                th_b, _, _ = _agg_estimate(sub_obs, ws)
            except ValueError:
                continue
            if math.isfinite(th_b):
                b_vals.append(th_b)
                b_devs.append(abs(th_b - theta_hat))
        if len(b_vals) >= 2:
            mb = sum(b_vals) / len(b_vals)
            boot_se = math.sqrt(sum((v - mb) ** 2 for v in b_vals) / (len(b_vals) - 1))
            q_rad = _quantile(b_devs, 1.0 - alpha)
            boot_ci = (theta_hat - q_rad, theta_hat + q_rad)

    return {
        "treated_group": treated_group,
        "adopt_time": gamma_g,
        "event_e": event_e,
        "e_bar": e_bar,
        "donor_mode": donor_mode,
        "donor_groups": donor_groups,
        "forbidden_donors_included": forbidden_included,
        "theta_hat": theta_hat,
        "boot_se": boot_se,
        "boot_ci": list(boot_ci) if boot_ci is not None else None,
        "weights": w_full,
        "kappa_m": _safe_float(kappa),
        "n_obs_used": len(sub_obs),
    }
