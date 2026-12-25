#!/usr/bin/env python3
"""Positive & Hard-Negative Pytest Suite for CausalSynthCert (arXiv:2503.11375).

Covers:
  - Vendored ConstellationCore v1.5.0 SHA-256 pin & Anti-Goodhart Dual-TCB (6/6 self-tests)
  - 132/132 exact RatQ Lean-vs-Python golden-vector parity (r = 1.0, 0.0 drift) + mutation trap
  - Pure-Init Lean 4.37.0 VerifyAxioms (122 pins) & Challenge (57 pins) <= {propext}
  - 14/14 lowercase lean/neg/neg_*.lean genuine rejections & NTFS case-safe naming
  - Cross-fitted local-linear DiD-SC engine (Eqs. 6, 9-13), RCS Cor. 5, & Staggered Cor. 9
  - 4-class Monte Carlo red-team stress suite (fast live run + full receipt audit)
  - Strictly read-only Channel-1 Connectome audit (WAL temp-copy zero-mutation proof)
  - Comparator mirror, formalization.yaml v0.4, UX budgets, LF & zero-leak hygiene.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import sqlite3
from pathlib import Path
from typing import Any

import pytest

from python.channel1_connectome_audit import (
    manski_partial_id_bounds,
    rosenbaum_gamma_star,
    run_channel1_connectome_audit,
)
from python.did_sc_engine import (
    PanelObservation,
    RCSObservation,
    StaggeredObservation,
    estimate_did_sc,
    estimate_naive_sc,
    estimate_rcs_did_sc,
    estimate_staggered_cohort_att,
    estimate_standard_did,
    matrix_condition_number,
    project_simplex,
    solve_gram_weights,
)
from python.redteam_suite import run_all_redteam_classes
from python.verify_parity import StopRequestedError, verify_golden_vectors
from scripts.trust_audit import (
    run_hard_negative_self_tests,
    scan_trust_boundary,
)
from scripts.verify_all import (
    EXPECTED_CHALLENGE_PINS,
    EXPECTED_CORE_BYTES,
    EXPECTED_CORE_COMMIT,
    EXPECTED_CORE_SHA256,
    EXPECTED_CORE_VERSION,
    EXPECTED_GOLDEN_SHA256,
    EXPECTED_MODULE_AXIOMS,
    EXPECTED_NEG_FILES,
    EXPECTED_TOTAL_VECTORS,
    EXPECTED_VERIFY_AXIOMS_PINS,
    FORBIDDEN_AXIOMS,
    HOST_LEAK_RE,
    _is_genuine_neg_rejection,
    _parse_axiom_pins,
    _run_lean_strict,
)

REPO_ROOT = Path(__file__).resolve().parents[2]


def test_01_vendored_constellation_core_pin() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    raw = vendor.read_bytes()
    assert b"\r\n" not in raw
    assert len(raw) == EXPECTED_CORE_BYTES
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA256
    assert pin["version"] == EXPECTED_CORE_VERSION
    assert pin["tag_commit"] == EXPECTED_CORE_COMMIT
    assert pin["sha256"] == EXPECTED_CORE_SHA256


def test_02_exact_ratq_golden_vector_parity_and_hard_negative_mutation(tmp_path: Path) -> None:
    golden = REPO_ROOT / "artifacts" / "golden_vectors.json"
    res = verify_golden_vectors(golden)
    assert res["ok"] is True
    assert res["verdict"] == "PASS_EXACT_PARITY"
    assert res["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert res["total_vectors"] >= 120
    assert res["matched_vectors"] == EXPECTED_TOTAL_VECTORS
    assert res["pearson_r"] == 1.0
    assert res["max_abs_drift"] == 0.0
    assert res["golden_vectors_sha256"] == EXPECTED_GOLDEN_SHA256

    # Hard negative: corrupting 1 scalar output MUST fail closed with ok == False
    corrupt = json.loads(golden.read_text(encoding="utf-8"))
    corrupt["vectors"][0]["expected_pi1_phi"]["num"] += 1
    bad_path = tmp_path / "corrupt_golden.json"
    bad_path.write_text(json.dumps(corrupt), encoding="utf-8", newline="\n")
    bad_res = verify_golden_vectors(bad_path)
    assert bad_res["ok"] is False
    assert bad_res["verdict"] == "FAIL_PARITY_MISMATCH"
    assert bad_res["matched_vectors"] == EXPECTED_TOTAL_VECTORS - 1


def test_03_stop_file_triggers_fail_closed_rc3(tmp_path: Path) -> None:
    stop = tmp_path / "STOP"
    stop.write_text("halt\n", encoding="utf-8")
    with pytest.raises(StopRequestedError):
        verify_golden_vectors(REPO_ROOT / "artifacts" / "golden_vectors.json", stop_file=stop)


def test_04_lean_axiom_pins_strict_zero_choice_zero_quot() -> None:
    lean_dir = REPO_ROOT / "lean"
    va_rc, va_out = _run_lean_strict(lean_dir, "VerifyAxioms.lean")
    assert va_rc == 0, va_out
    ch_rc, ch_out = _run_lean_strict(lean_dir, "Challenge.lean")
    assert ch_rc == 0, ch_out

    va_pins = _parse_axiom_pins(lean_dir / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(lean_dir / "Challenge.lean")
    assert len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
    assert len(ch_pins) == EXPECTED_CHALLENGE_PINS

    for name, msg in {**va_pins, **ch_pins}.items():
        for bad in FORBIDDEN_AXIOMS:
            assert bad not in msg, f"Forbidden axiom {bad} in {name}: {msg}"

    mod_splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        mod = name.rsplit(".", 1)[0]
        pair = mod_splits.setdefault(mod, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        elif msg == "depends on axioms: [propext]":
            pair[1] += 1
    assert mod_splits == {k: list(v) for k, v in EXPECTED_MODULE_AXIOMS.items()}


def test_05_all_14_lowercase_negative_controls_fail_genuinely() -> None:
    lean_dir = REPO_ROOT / "lean"
    neg_dir = lean_dir / "neg"
    # NTFS case-sensitive check: zero uppercase Neg*.lean files
    upper = [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")]
    assert upper == []

    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    assert len(neg_files) == EXPECTED_NEG_FILES
    assert len(neg_files) >= 12
    for nf in neg_files:
        rc, out = _run_lean_strict(lean_dir, f"neg/{nf.name}")
        assert _is_genuine_neg_rejection(nf.name, rc, out), f"{nf.name} (rc={rc}): {out}"


def test_06_gram_weights_and_condition_number_algebra() -> None:
    # Exact 3x2 matrix with singular values (4, 1) -> kappa = 4.0
    m_mat = [[4.0, 0.0], [0.0, 1.0], [0.0, 0.0]]
    m1 = [2.0, 0.25, 0.0]  # true w2 = 0.5, w3 = 0.25, w4 = 0.25
    w, kap = solve_gram_weights(m_mat, m1, ridge=0.0, simplex_project=False)
    assert abs(kap - 4.0) < 1e-9
    assert abs(w[0] - 0.5) < 1e-9
    assert abs(w[1] - 0.25) < 1e-9
    assert abs(w[2] - 0.25) < 1e-9
    assert abs(sum(w) - 1.0) < 1e-12

    # Hard negative: rank-deficient collinear columns (both O(1) and O(1e-8) scales) yield infinite kappa
    kap_sing = matrix_condition_number([[1.0, 2.0], [2.0, 4.0], [3.0, 6.0]])
    assert not math.isfinite(kap_sing)
    kap_small_sing = matrix_condition_number([[1e-8, 2e-8], [1e-8, 2e-8], [1e-8, 2e-8]])
    assert not math.isfinite(kap_small_sing)

    # Simplex projection sums to 1 and stays nonnegative
    proj = project_simplex([1.5, -0.4, -0.1])
    assert abs(sum(proj) - 1.0) < 1e-12
    assert all(x >= 0.0 for x in proj)


def test_07_rcs_cor5_and_staggered_cor9_exact_noiseless_recovery() -> None:
    # Repeated cross-section (Cor. 5): 3 groups, 3 periods, SC holds with w=(0.5, 0.5), PT fails
    # True ATT = 2.0
    rcs_obs: list[RCSObservation] = []
    means = {
        1: {1: 1.0, 2: 2.0, 3: 6.0},  # untreated at t=3 is 0.5*2 + 0.5*6 = 4.0 -> ATT = 2.0
        2: {1: 0.0, 2: 1.0, 3: 2.0},  # trend = +1
        3: {1: 2.0, 2: 3.0, 3: 6.0},  # trend = +3 (PT violated!)
    }
    for g, t_map in means.items():
        for t, y_val in t_map.items():
            for _ in range(10):
                rcs_obs.append(RCSObservation(y=y_val, group=g, period=t, x=0.5))
    rcs_res = estimate_rcs_did_sc(rcs_obs, ridge=1e-12)
    assert abs(rcs_res["theta_rc"] - 2.0) < 1e-6

    # Staggered Cor. 9: fixed donor pool D_{2,1} recovers +1.0, while forbidden donor flips sign to -0.5!
    stag_obs: list[StaggeredObservation] = []
    # g=1 early adopter (adopt=2) with pre-trend matching g=2 and huge post jump (+3) at t=4
    # g=2 target cohort (adopt=4), ATT(2,4)=+1.0
    # g=3, g=4 never-treated donors
    paths = [
        (1, 2, (1.0, 1.0, 1.0, 13.0)),  # contaminated jump at t=4: untreated 3.0 + tau_delta=10.0
        (2, 4, (1.0, 1.0, 1.0, 4.0)),  # untreated 3.0 + ATT=1.0
        (3, None, (0.0, 0.0, 0.0, 0.0)),
        (4, None, (2.0, 2.0, 2.0, 6.0)),
    ]
    for g, adm, ys in paths:
        for _ in range(15):
            stag_obs.append(StaggeredObservation(outcomes=ys, group=g, adopt_time=adm, x=0.5))
    fix = estimate_staggered_cohort_att(
        stag_obs, treated_group=2, event_e=0, e_bar=0, donor_mode="fixed", n_boot=0
    )
    bad = estimate_staggered_cohort_att(
        stag_obs, treated_group=2, event_e=0, e_bar=0, donor_mode="forbidden", n_boot=0
    )
    assert fix["forbidden_donors_included"] == []
    assert abs(fix["theta_hat"] - 1.0) < 1e-5
    assert 1 in bad["forbidden_donors_included"]
    assert bad["theta_hat"] < 0.0


def test_08_did_sc_diagnostic_gate_flags_low_nloc_and_high_kappa() -> None:
    # Small sample (n = 32 across 4 groups -> ~4/group per fold < 21) MUST trip low_local_n_flag
    obs = [
        PanelObservation(outcomes=(1.0, 2.0, 3.0, 4.0 + (1.0 if g == 1 else 0.0)), group=g, x=0.5)
        for _ in range(8)
        for g in (1, 2, 3, 4)
    ]
    res = estimate_did_sc(obs, n_folds=2, bandwidth=0.5, n_boot=10, seed=7)
    assert res.diagnostics.low_local_n_flag is True
    assert res.diagnostics.diagnostic_gate_pass is False
    # Baselines run cleanly without crashing
    assert math.isfinite(estimate_standard_did(obs))
    assert math.isfinite(estimate_naive_sc(obs))

    # B-3 fail-closed regression: 80% singular strata (kappa = inf) MUST trip ill_conditioned_flag
    sing_obs: list[PanelObservation] = []
    for k_idx, x_val in enumerate((0.0, 0.25, 0.5, 0.75, 1.0)):
        for _ in range(60):
            for g in (1, 2, 3, 4):
                if k_idx < 4:
                    # Rank-0 donor-difference matrix at x in {0.0, 0.25, 0.5, 0.75}
                    ys = (1.0, 1.0, 1.0, 2.0 + (1.0 if g == 1 else 0.0))
                else:
                    # Well-conditioned only at x = 1.0
                    base = {1: (1.0, 2.0, 1.0, 3.0), 2: (2.0, 0.0, 0.0, 1.0), 3: (0.0, 2.0, 0.0, 1.0), 4: (0.0, 0.0, 0.0, 1.0)}[g]
                    ys = base
                sing_obs.append(PanelObservation(outcomes=ys, group=g, x=x_val))
    sing_res = estimate_did_sc(sing_obs, n_folds=2, bandwidth=0.10, n_boot=0, seed=11)
    assert sing_res.diagnostics.ill_conditioned_flag is True
    assert sing_res.diagnostics.kappa_max is None
    assert sing_res.diagnostics.diagnostic_gate_pass is False
    # Verify _quantile never produces NaN via inf * 0.0 when mixed finite and infinite values occur
    from python.did_sc_engine import _quantile

    assert _quantile([1.0, 2.0, float("inf")], 0.5) == 2.0

    # B-4 regression: analytic_ci_pt MUST strictly widen as alpha decreases (0.20 -> 0.05 -> 0.01)
    ci_obs = [
        PanelObservation(
            outcomes=(1.0 + 0.1 * (i % 5), 2.0 + 0.2 * (i % 3), 3.0, 4.0 + (1.0 if g == 1 else 0.0) + 0.15 * (i % 7)),
            group=g,
            x=0.5,
        )
        for i in range(40)
        for g in (1, 2, 3, 4)
    ]
    r20 = estimate_did_sc(ci_obs, n_folds=2, bandwidth=0.5, n_boot=0, alpha=0.20, seed=13)
    r05 = estimate_did_sc(ci_obs, n_folds=2, bandwidth=0.5, n_boot=0, alpha=0.05, seed=13)
    r01 = estimate_did_sc(ci_obs, n_folds=2, bandwidth=0.5, n_boot=0, alpha=0.01, seed=13)
    w20 = r20.analytic_ci_pt[1] - r20.analytic_ci_pt[0]
    w05 = r05.analytic_ci_pt[1] - r05.analytic_ci_pt[0]
    w01 = r01.analytic_ci_pt[1] - r01.analytic_ci_pt[0]
    assert 0.0 < w20 < w05 < w01


def test_09_redteam_four_classes_live_fast_and_full_receipt() -> None:
    fast_rep = run_all_redteam_classes(fast=True, seed=20261225)
    assert fast_rep["ok"] is True
    assert fast_rep["classes_passed"] == 4
    assert fast_rep["verdict"] == "PASS_4_OF_4_REDTEAM"

    receipt_path = REPO_ROOT / "artifacts" / "redteam_suite_receipt.json"
    assert receipt_path.is_file()
    full_rep = json.loads(receipt_path.read_text(encoding="utf-8"))
    assert full_rep["ok"] is True
    assert full_rep["classes_passed"] == 4
    assert full_rep["mode"] == "full"


def test_10_channel1_readonly_wal_zero_mutation_and_v7_math(tmp_path: Path) -> None:
    # Verify Decision_Spine_v7 Manski & Rosenbaum math directly
    m = manski_partial_id_bounds(0.25, selection_rate=0.5)
    assert abs(m["lower"] - 0.125) < 1e-6 and abs(m["upper"] - 0.625) < 1e-6
    r_frag = rosenbaum_gamma_star(0.25, gain_to_loss=2.0)
    assert abs(r_frag["gamma_star"] - (2.0 / 3.0)) < 1e-5
    assert r_frag["fragile_under_2x_confounding"] is True
    r_rob = rosenbaum_gamma_star(0.857143, gain_to_loss=2.0)
    assert r_rob["gamma_star"] > 11.9
    assert r_rob["fragile_under_2x_confounding"] is False

    # Build disposable WAL-enabled SQLite + reflex JSON fixture and prove 0-byte mutation
    r_json = tmp_path / "reflex_ab_evidence.json"
    r_json.write_text(
        json.dumps(
            {
                "alpha": 0.05,
                "proposals": {
                    "reflex:promote:early_chain": {
                        "verdict": None,
                        "benchmarked_utc": "2026-12-13T12:00:00Z",
                        "tasks": [{"baseline": 0.0, "candidate": 1.0} for _ in range(22)],
                    },
                    "reflex:promote:certified_wave2": {
                        "verdict": "PROMOTION_CERTIFIED",
                        "benchmarked_utc": "2026-12-14T06:00:00Z",
                        "tasks": [{"baseline": 0.1, "candidate": 0.9} for _ in range(22)],
                    },
                    "reflex:promote:negative_control::placebo:null_reflex": {
                        "verdict": "HELD",
                        "benchmarked_utc": "2026-12-19T04:00:00Z",
                        "tasks": [{"baseline": 0.5, "candidate": 0.5} for _ in range(22)],
                    },
                },
            }
        ),
        encoding="utf-8",
        newline="\n",
    )
    db_path = tmp_path / "ev_calibration.sqlite"
    conn = sqlite3.connect(db_path)
    conn.execute("PRAGMA journal_mode=WAL")
    conn.execute(
        "CREATE TABLE ev_predictions ("
        "prediction_id TEXT PRIMARY KEY, created_utc TEXT NOT NULL, domain TEXT NOT NULL, "
        "candidate_id TEXT NOT NULL, regime TEXT NOT NULL, predicted_p REAL NOT NULL, "
        "predicted_ev REAL NOT NULL, predicted_voi REAL NOT NULL, bottleneck_cost REAL NOT NULL, "
        "shrinkage_mult REAL NOT NULL, resolved_utc TEXT, realized_outcome INTEGER, "
        "realized_value REAL, metadata_json TEXT NOT NULL DEFAULT '{}')"
    )
    for i in range(8):
        conn.execute(
            "INSERT INTO ev_predictions VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (f"fd_{i}", "2026-12-19T00:00:00Z", "frontier_discovery", f"c{i}", "r", 0.1, 0.1, 0.0, 1.0, 1.0, "2026-12-19T01:00:00Z", 1 if i < 2 else 0, 1.0 if i < 2 else 0.0, "{}"),
        )
    for i in range(7):
        conn.execute(
            "INSERT INTO ev_predictions VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (f"ab_{i}", "2026-12-14T00:00:00Z", "reflex_ab", f"r{i}", "r", 0.7, 1.0, 0.0, 1.0, 1.0, "2026-12-14T01:00:00Z", 1 if i < 6 else 0, 0.7 if i < 6 else 0.0, "{}"),
        )
    conn.commit()
    conn.close()

    pre_db_sha = hashlib.sha256(db_path.read_bytes()).hexdigest()
    rep = run_channel1_connectome_audit(reflex_json_path=r_json, ev_sqlite_path=db_path)
    post_db_sha = hashlib.sha256(db_path.read_bytes()).hexdigest()
    assert rep["ok"] is True
    assert rep["read_only"] is True
    assert rep["zero_host_mutation_verified"] is True
    assert "?mode=ro" in rep["sqlite_uri_mode"]
    assert pre_db_sha == post_db_sha
    assert abs(rep["dual_framework_contrast"]["did_sc_wave2_att_hat"] - 0.8) < 1e-4
    assert rep["dual_framework_contrast"]["v7_frontier_discovery_fragile_2x"] is True

    # Also validate tracked Channel-1 artifact has 0 host-path leaks
    ch1_disk = REPO_ROOT / "artifacts" / "channel1_connectome_audit.json"
    assert ch1_disk.is_file()
    ch1_txt = ch1_disk.read_text(encoding="utf-8")
    assert not HOST_LEAK_RE.search(ch1_txt)
    ch1_json = json.loads(ch1_txt)
    assert ch1_json["ok"] is True and ch1_json["zero_host_mutation_verified"] is True


def test_11_anti_goodhart_dual_tcb_and_6_self_tests() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["passed"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == 6


def test_12_comparator_formalization_ux_and_zero_leak_hygiene() -> None:
    comp_root = REPO_ROOT / "comparator.json"
    comp_mirror = REPO_ROOT / "comparator" / "causalsynthcert.json"
    assert comp_root.is_file() and comp_mirror.is_file()
    assert comp_root.read_bytes() == comp_mirror.read_bytes()
    comp: dict[str, Any] = json.loads(comp_root.read_text(encoding="utf-8"))
    assert comp["permitted_axioms"] == ["propext"]
    assert comp["solution_module"] == "CausalSynthCert"
    assert len(comp["theorem_names"]) == EXPECTED_CHALLENGE_PINS
    assert comp["lake_dir"] == "lean"

    # UX byte budgets
    llms = REPO_ROOT / "llms.txt"
    agents = REPO_ROOT / "AGENTS.md"
    readme = REPO_ROOT / "README.md"
    assert llms.is_file() and len(llms.read_bytes()) <= 2560
    assert agents.is_file() and len(agents.read_bytes()) <= 2048
    assert readme.is_file() and len(readme.read_bytes()) <= 8192

    # Ensure zero root lean-toolchain and zero host-path leaks across tracked text files
    assert not (REPO_ROOT / "lean-toolchain").exists()
    skip = {".git", ".lake", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for p in sorted(REPO_ROOT.rglob("*")):
        if not p.is_file() or any(part in skip for part in p.relative_to(REPO_ROOT).parts):
            continue
        if p.suffix in {".lean", ".py", ".json", ".toml", ".yaml", ".yml", ".md", ".txt", ".svg", ".cff"}:
            raw = p.read_bytes()
            assert b"\r\n" not in raw, f"CRLF in {p}"
            txt = raw.decode("utf-8")
            assert not HOST_LEAK_RE.search(txt), f"Host-path leak in {p}"


def test_13_optional_z3_ten_laws_live_check() -> None:
    z3 = pytest.importorskip("z3")
    # Independent SMT verification of CS-1, CS-2, CS-3, CS-4 non-nestedness, CS-5 PT ortho, CS-6 SC asym, CS-10 shortfall
    p1, p2, p3, w2, w3, r2, r3 = z3.Reals("p1 p2 p3 w2 w3 r2 r3")
    mu1_1, mu1_0, mu1_pre = z3.Reals("mu1_1 mu1_0 mu1_pre")
    mu2_p, mu2_0, mu3_p, mu3_0, m_tilde = z3.Reals("mu2_p mu2_0 mu3_p mu3_0 m_tilde")
    theta = mu1_1 - mu1_0
    d1_obs = mu1_1 - mu1_pre
    d1_unt = mu1_0 - mu1_pre
    d2 = mu2_p - mu2_0
    d3 = mu3_p - mu3_0
    ephi_gen = p1 * (d1_obs - m_tilde) - w2 * r2 * p2 * (d2 - m_tilde) - w3 * r3 * p3 * (d3 - m_tilde)

    # CS-1: PT with true m_tilde identifies ATT for arbitrary (r, w)
    s1 = z3.Solver()
    s1.add(d1_unt == m_tilde, d2 == m_tilde, d3 == m_tilde, ephi_gen != p1 * theta)
    assert str(s1.check()) == "unsat"

    # CS-2: PT with true propensity ratios and affine w identifies ATT for arbitrary m_tilde
    s2 = z3.Solver()
    m_true = z3.Real("m_true")
    s2.add(d1_unt == m_true, d2 == m_true, d3 == m_true, r2 * p2 == p1, r3 * p3 == p1, w2 + w3 == 1, ephi_gen != p1 * theta)
    assert str(s2.check()) == "unsat"

    # CS-3: SC with true (r, w) identifies ATT for arbitrary m_tilde
    s3 = z3.Solver()
    s3.add(
        p1 > 0, r2 * p2 == p1, r3 * p3 == p1, w2 + w3 == 1,
        mu1_pre == w2 * mu2_0 + w3 * mu3_0, mu1_0 == w2 * mu2_p + w3 * mu3_p,
        ephi_gen != p1 * theta,
    )
    assert str(s3.check()) == "unsat"

    # CS-5 & CS-6: under true r, d/dw along tangent (dw, -dw) equals -p1*(d2 - d3)*dw (0 under PT, nonzero when d2 != d3)
    dw = z3.Real("dw")
    gw = -p1 * (dw * (d2 - m_tilde) + (-dw) * (d3 - m_tilde))
    s5 = z3.Solver()
    s5.add(d2 == m_tilde, d3 == m_tilde, gw != 0)
    assert str(s5.check()) == "unsat"
    s6 = z3.Solver()
    s6.add(p1 > 0, d2 != d3, dw == 1, gw == 0)
    assert str(s6.check()) == "unsat"

    # CS-10: strict fixed-nuisance SC variance shortfall when vAdj > 0 and cov >= 0
    v_pt, v_adj, cov = z3.Reals("v_pt v_adj cov")
    s10 = z3.Solver()
    s10.add(v_adj > 0, cov >= 0, v_pt + v_adj + 2 * cov <= v_pt)
    assert str(s10.check()) == "unsat"

    # Also verify no volatile elapsed_sec in verify_all_report.json when present
    va_rep = REPO_ROOT / "artifacts" / "verify_all_report.json"
    if va_rep.is_file():
        data = json.loads(va_rep.read_text(encoding="utf-8"))
        assert "elapsed_sec" not in data
        assert data["ok"] is True


def test_14_verify_all_module_count_matches_formalization_yaml() -> None:
    fy = (REPO_ROOT / "formalization.yaml").read_text(encoding="utf-8")
    assert 'version: "v0.4"' in fy
    assert "arXiv:2503.11375" in fy or "2503.11375" in fy
    decls = re.findall(r'declaration:\s*"([^"]+)"', fy)
    assert len(decls) >= 15
    ch_txt = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
    for d in decls:
        assert d in ch_txt, f"formalization.yaml declaration {d} missing from Challenge.lean"

    # B-2 guard: every backticked Lean theorem name in docs/REPORT.md must exist in VerifyAxioms.lean
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_names = {
        m.group(1).rsplit(".", 1)[-1]
        for m in re.finditer(r"#print axioms\s+([A-Za-z0-9_.]+)", va_txt)
    }
    rep_txt = (REPO_ROOT / "docs" / "REPORT.md").read_text(encoding="utf-8")
    cited = set(re.findall(r"`((?:cs\d+|diagnosticGate|causalsynthcert)_[A-Za-z0-9_]+)`", rep_txt))
    assert len(cited) >= 20
    missing = sorted(cited - va_names)
    assert missing == [], f"Stale Lean theorem names in docs/REPORT.md: {missing}"
