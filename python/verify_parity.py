#!/usr/bin/env python3
"""Exact RatQ Lean-vs-Python Parity Verifier for CausalSynthCert (arXiv:2503.11375).

Independently recomputes every output field of all Lean-emitted golden vectors
(`artifacts/golden_vectors.json`, >= 120 vectors across all 5 pillars CS-1..CS-10)
using Python's exact `fractions.Fraction` arithmetic (zero float drift, r = 1.0).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path
from typing import Any


class StopRequestedError(RuntimeError):
    """Raised when an operator stop file or wall-clock budget is triggered (exit code 3)."""


def check_stop_budget(
    *,
    stop_file: Path | str | None = None,
    start_monotonic: float | None = None,
    wall_budget_sec: float | None = None,
) -> None:
    if stop_file is not None and str(stop_file) and Path(stop_file).exists():
        raise StopRequestedError(f"stop_file present: {stop_file}")
    if (
        start_monotonic is not None
        and wall_budget_sec is not None
        and (time.monotonic() - start_monotonic) > wall_budget_sec
    ):
        raise StopRequestedError(f"wall_budget_sec exceeded ({wall_budget_sec}s)")


def _f(obj: dict[str, int]) -> Fraction:
    den = int(obj["den"])
    if den <= 0:
        raise ValueError(f"non-positive denominator in RatQ JSON: {obj}")
    return Fraction(int(obj["num"]), den)


def _flist(items: list[dict[str, int]]) -> list[Fraction]:
    return [_f(x) for x in items]


def _dot(a: list[Fraction], b: list[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(a, b, strict=False)), Fraction(0))


def _eval_did_sc_no_cov(
    y1_post: Fraction,
    y1_pre: Fraction,
    m_delta: Fraction,
    ws: list[Fraction],
    yd_post: list[Fraction],
    yd_pre: list[Fraction],
) -> Fraction:
    donor_sum = sum(
        (w * ((yp - y0) - m_delta) for w, yp, y0 in zip(ws, yd_post, yd_pre, strict=False)),
        Fraction(0),
    )
    return ((y1_post - y1_pre) - m_delta) - donor_sum


def _check_vector(vec: dict[str, Any]) -> tuple[bool, list[tuple[Fraction, Fraction]], list[str]]:
    pillar = vec["pillar"]
    vid = vec["id"]
    pairs: list[tuple[Fraction, Fraction]] = []
    errors: list[str] = []

    def cmp_frac(field: str, expected: Fraction) -> None:
        got = _f(vec[field])
        pairs.append((got, expected))
        if got != expected:
            errors.append(f"{vid}.{field}: lean={got} != py={expected}")

    def cmp_bool(field: str, expected: bool) -> None:
        got = bool(vec[field])
        pairs.append((Fraction(1 if got else 0), Fraction(1 if expected else 0)))
        if got != expected:
            errors.append(f"{vid}.{field}: lean={got} != py={expected}")

    if pillar == "P1_dr_id_bias":
        p1 = _f(vec["p1"])
        mu1_1 = _f(vec["mu1_post1"])
        mu1_0 = _f(vec["mu1_post0"])
        mu1_pre = _f(vec["mu1_pre"])
        m_delta = _f(vec["m_delta"])
        p_donors = _flist(vec["p_donors"])
        r_ratios = _flist(vec["r_ratios"])
        ws = _flist(vec["ws"])
        mu_d_post = _flist(vec["mu_d_post"])
        mu_d_pre = _flist(vec["mu_d_pre"])

        donor_sum = sum(
            (
                w * r * pg * ((yp - y0) - m_delta)
                for pg, r, w, yp, y0 in zip(p_donors, r_ratios, ws, mu_d_post, mu_d_pre, strict=False)
            ),
            Fraction(0),
        )
        ephi = p1 * ((mu1_1 - mu1_pre) - m_delta) - donor_sum
        theta = mu1_1 - mu1_0
        p1_theta = p1 * theta
        scaled_bias = ephi - p1_theta
        exact_bias = (mu1_0 - mu1_pre) - sum(
            (w * (yp - y0) for w, yp, y0 in zip(ws, mu_d_post, mu_d_pre, strict=False)),
            Fraction(0),
        )
        affine = sum(ws, Fraction(0)) == Fraction(1)
        unbiased = ephi == p1_theta

        cmp_frac("expected_pi1_phi", ephi)
        cmp_frac("theta", theta)
        cmp_frac("p1_theta", p1_theta)
        cmp_frac("scaled_bias", scaled_bias)
        cmp_frac("exact_bias_formula", exact_bias)
        cmp_bool("affine_weights", affine)
        cmp_bool("unbiased", unbiased)

    elif pillar == "P2_neyman_asymmetry":
        p1 = _f(vec["p1"])
        m_delta = _f(vec["m_delta"])
        dm = _f(vec["dm"])
        p_donors = _flist(vec["p_donors"])
        r_ratios = _flist(vec["r_ratios"])
        ws = _flist(vec["ws"])
        deltas = _flist(vec["deltas"])
        drs = _flist(vec["drs"])
        dws = _flist(vec["dws"])

        gm = -(p1 - sum((w * r * pg for pg, r, w in zip(p_donors, r_ratios, ws, strict=False)), Fraction(0))) * dm
        gr = -sum(
            (w * dr * pg * (d - m_delta) for pg, w, d, dr in zip(p_donors, ws, deltas, drs, strict=False)),
            Fraction(0),
        )
        gw = -sum(
            (dw * r * pg * (d - m_delta) for pg, r, d, dw in zip(p_donors, r_ratios, deltas, dws, strict=False)),
            Fraction(0),
        )
        rem2 = sum((w * pg * dr for pg, w, dr in zip(p_donors, ws, drs, strict=False)), Fraction(0)) * dm
        all_zero = (gm == 0) and (gr == 0) and (gw == 0)

        cmp_frac("gateaux_m", gm)
        cmp_frac("gateaux_r", gr)
        cmp_frac("gateaux_w", gw)
        cmp_frac("second_order_rm", rem2)
        cmp_bool("all_three_zero", all_zero)

    elif pillar == "P3_gram_1d":
        col_d = _flist(vec["col_d"])
        m1_vec = _flist(vec["m1_vec"])
        gram = _dot(col_d, col_d)
        rhs = _dot(col_d, m1_vec)
        inv = gram > 0
        w2 = (rhs / gram) if inv else Fraction(0)
        w3 = Fraction(1) - w2

        cmp_frac("gram", gram)
        cmp_frac("rhs", rhs)
        cmp_bool("invertible", inv)
        cmp_frac("w2", w2)
        cmp_frac("w3", w3)

    elif pillar == "P3_gram_2x2":
        col1 = _flist(vec["col1"])
        col2 = _flist(vec["col2"])
        m1_vec = _flist(vec["m1_vec"])
        g11 = _dot(col1, col1)
        g12 = _dot(col1, col2)
        g22 = _dot(col2, col2)
        r1 = _dot(col1, m1_vec)
        r2 = _dot(col2, m1_vec)
        det_g = g11 * g22 - g12 * g12
        inv = det_g > 0
        if inv:
            w2 = (g22 * r1 - g12 * r2) / det_g
            w3 = (g11 * r2 - g12 * r1) / det_g
            w4 = Fraction(1) - (w2 + w3)
        else:
            w2, w3, w4 = Fraction(0), Fraction(0), Fraction(1)

        cmp_frac("det_g", det_g)
        cmp_bool("invertible", inv)
        cmp_frac("w2", w2)
        cmp_frac("w3", w3)
        cmp_frac("w4", w4)

    elif pillar == "P3_sdid_reduction":
        y1_1, y1_2, y1_3 = _f(vec["y1_1"]), _f(vec["y1_2"]), _f(vec["y1_3"])
        a1, a2 = _f(vec["a1"]), _f(vec["a2"])
        m_delta = _f(vec["m_delta"])
        ws = _flist(vec["ws"])
        yd_1, yd_2, yd_3 = _flist(vec["yd_1"]), _flist(vec["yd_2"]), _flist(vec["yd_3"])

        sdid = (y1_3 - _dot(ws, yd_3)) - (a1 * y1_1 + a2 * y1_2) + (a1 * _dot(ws, yd_1) + a2 * _dot(ws, yd_2))
        did_sc = _eval_did_sc_no_cov(y1_3, y1_2, m_delta, ws, yd_3, yd_2)
        cmp_frac("sdid_val", sdid)
        cmp_frac("did_sc_val", did_sc)
        cmp_bool("exact_reduction", sdid == did_sc)

    elif pillar == "P4_rcs_phi":
        y1_1, y1_0, y1_pre = _f(vec["y1_post1"]), _f(vec["y1_post0"]), _f(vec["y1_pre"])
        mu_p, mu_0 = _f(vec["mu_post_tilde"]), _f(vec["mu_pre_tilde"])
        lam_p, lam_0 = _f(vec["lam_post"]), _f(vec["lam_pre"])
        ws = _flist(vec["ws"])
        yd_p, yd_0 = _flist(vec["yd_post"]), _flist(vec["yd_pre"])

        m_rc = (mu_p / lam_p - mu_0 / lam_0) if (lam_p > 0 and lam_0 > 0) else Fraction(0)
        phi_rc = _eval_did_sc_no_cov(y1_1, y1_pre, m_rc, ws, yd_p, yd_0)
        theta = y1_1 - y1_0
        cmp_frac("expected_phi_rc", phi_rc)
        cmp_frac("theta", theta)
        cmp_bool("unbiased", phi_rc == theta)

    elif pillar == "P4_staggered_trap":
        adopt_t = int(vec["adopt_time"])
        event_e = int(vec["event_e"])
        e_bar = int(vec["e_bar"])
        donor_adopts = [int(x) for x in vec["donor_adopts"]]
        y1_1, y1_0, y1_pre = _f(vec["y1_post1"]), _f(vec["y1_post0"]), _f(vec["y1_pre"])
        m_delta = _f(vec["m_delta"])
        ws = _flist(vec["ws"])
        yd_p, yd_0 = _flist(vec["yd_post"]), _flist(vec["yd_pre"])
        tau_p, tau_0 = _flist(vec["tau_post"]), _flist(vec["tau_pre"])

        obs_p = [a + b for a, b in zip(yd_p, tau_p, strict=False)]
        obs_0 = [a + b for a, b in zip(yd_0, tau_0, strict=False)]
        est = _eval_did_sc_no_cov(y1_1, y1_pre, m_delta, ws, obs_p, obs_0)
        clean = _eval_did_sc_no_cov(y1_1, y1_pre, m_delta, ws, yd_p, yd_0)
        bias = -sum((w * (tp - t0) for w, tp, t0 in zip(ws, tau_p, tau_0, strict=False)), Fraction(0))
        theta = y1_1 - y1_0
        pool_ok = (event_e <= e_bar) and all(adopt_t + e_bar < t for t in donor_adopts)
        sign_flip = (theta > 0) and (est < 0)

        cmp_frac("est_phi", est)
        cmp_frac("clean_phi", clean)
        cmp_frac("forbidden_bias", bias)
        cmp_frac("theta", theta)
        cmp_bool("pool_valid", pool_ok)
        cmp_bool("sign_flip", sign_flip)

    elif pillar == "P5_bootstrap_diag":
        var_w = _f(vec["var_w"])
        psi = _f(vec["psi"])
        v_pt = _f(vec["v_pt"])
        v_adj = _f(vec["v_adj"])
        cov_pa = _f(vec["cov_pt_adj"])
        n_loc = int(vec["n_loc"])
        kappa = _f(vec["kappa"])
        kappa_max = _f(vec["kappa_max"])
        min_p = _f(vec["min_p"])
        p_floor = _f(vec["p_floor"])

        cond_var = var_w * psi * psi
        psi_sq = psi * psi
        var_pres = cond_var == psi_sq
        v_gap = v_adj + Fraction(2) * cov_pa
        v_sc = v_pt + v_gap
        shortfall = v_pt < v_sc
        diag_ok = (
            (n_loc >= 21)
            and (kappa > 0)
            and (kappa <= kappa_max)
            and (p_floor > 0)
            and (min_p >= p_floor)
        )

        cmp_frac("boot_cond_var", cond_var)
        cmp_frac("psi_sq", psi_sq)
        cmp_bool("var_preserved", var_pres)
        cmp_frac("v_sc", v_sc)
        cmp_frac("v_gap", v_gap)
        cmp_bool("strict_shortfall", shortfall)
        cmp_bool("diagnostic_gate_pass", diag_ok)

    else:
        errors.append(f"{vid}: unknown pillar {pillar!r}")

    return (len(errors) == 0), pairs, errors


def _exact_pearson_r(pairs: list[tuple[Fraction, Fraction]]) -> float:
    if not pairs:
        return 0.0
    xs = [float(a) for a, _ in pairs]
    ys = [float(b) for _, b in pairs]
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 1.0 if all(a == b for a, b in pairs) else 0.0
    r = num / (dx * dy)
    return 1.0 if all(a == b for a, b in pairs) else r


def verify_golden_vectors(
    golden_path: Path,
    *,
    stop_file: Path | str | None = None,
    wall_budget_sec: float | None = None,
) -> dict[str, Any]:
    t0 = time.monotonic()
    check_stop_budget(stop_file=stop_file, start_monotonic=t0, wall_budget_sec=wall_budget_sec)

    raw = golden_path.read_bytes()
    lf_raw = raw.replace(b"\r\n", b"\n")
    data = json.loads(lf_raw.decode("utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]

    all_pairs: list[tuple[Fraction, Fraction]] = []
    all_errors: list[str] = []
    matched_vectors = 0
    by_pillar: dict[str, dict[str, int]] = {}

    for vec in vectors:
        check_stop_budget(stop_file=stop_file, start_monotonic=t0, wall_budget_sec=wall_budget_sec)
        ok, pairs, errs = _check_vector(vec)
        all_pairs.extend(pairs)
        all_errors.extend(errs)
        p = str(vec["pillar"])
        rec = by_pillar.setdefault(p, {"total": 0, "matched": 0})
        rec["total"] += 1
        if ok:
            matched_vectors += 1
            rec["matched"] += 1

    max_drift = max((abs(a - b) for a, b in all_pairs), default=Fraction(0))
    pearson_r = _exact_pearson_r(all_pairs)
    n_vec = len(vectors)
    ok_all = (
        n_vec >= 120
        and matched_vectors == n_vec
        and len(all_errors) == 0
        and max_drift == 0
        and pearson_r == 1.0
    )

    return {
        "schema_version": "causalsynthcert.exact_oracle_parity.v1",
        "ok": ok_all,
        "verdict": "PASS_EXACT_PARITY" if ok_all else "FAIL_PARITY_MISMATCH",
        "golden_vectors_sha256": hashlib.sha256(lf_raw).hexdigest(),
        "total_vectors": n_vec,
        "matched_vectors": matched_vectors,
        "scalar_comparisons": len(all_pairs),
        "agreement_rate": 1.0 if (n_vec > 0 and matched_vectors == n_vec) else (matched_vectors / max(n_vec, 1)),
        "pearson_r": pearson_r,
        "max_abs_drift": float(max_drift),
        "by_pillar": dict(sorted(by_pillar.items())),
        "errors": all_errors[:25],
        "gpu_vram_mib": 0,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="CausalSynthCert Exact RatQ Lean-vs-Python Parity Verifier")
    ap.add_argument("--golden", default="artifacts/golden_vectors.json")
    ap.add_argument("--write", default="", help="Optional path to write deterministic parity receipt JSON")
    ap.add_argument("--stop-file", default="")
    ap.add_argument("--wall-budget-sec", type=float, default=None)
    args = ap.parse_args(argv)

    try:
        res = verify_golden_vectors(
            Path(args.golden),
            stop_file=args.stop_file or None,
            wall_budget_sec=args.wall_budget_sec,
        )
    except StopRequestedError as exc:
        print(json.dumps({"ok": False, "status": "STOP_REQUESTED", "detail": str(exc)}, indent=2))
        return 3

    text = json.dumps(res, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    return 0 if res["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
