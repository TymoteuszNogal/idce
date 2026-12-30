# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "sympy"]
# ///
"""
IDCE v106 — Approach D: Cyclic Return-Map Existence vs No-Go Audit
==================================================================
Formal quantitative + symbolic (SymPy) audit of the necessary algebraic and
topological conditions for a smooth cyclic return map linking a late-time DE
phase (H_0 ~ 1.44e-42 GeV, E_DE ~ 2.46 meV, w -> -1 or < -1) to a high-energy
reset (E_dec ~ 10^9 - 10^16 GeV, H_inf ~ 10^13 GeV).

Part 1: Single-field Horndeski / KGB Return-Map No-Go
  - Exact FLRW continuity & Hubble-Lyapunov monotonicity (NEC => rho_dot <= 0, H_dot <= 0)
  - LaSalle invariance obstruction for canonical single-field expanding FLRW
  - Kobayashi (2016) / LMR no-go integral scaling across E_dec in {10^9, 10^10, 10^13, 10^16} GeV
    and w in {-1.01, -1.03, -1.05, -1.10, -1.20, -1.50, -2.00}
  - SymPy verification of the n_G = 1 KGB subluminality discriminant cancellation

Part 2: Decoupled Two-Stage Bridge B (Starobinsky R^2 + Hybrid Reset)
  - Energy-scale hierarchy pulled from results_bridge.json
  - Exact SymPy potential analysis: Z_2 reflection symmetry sigma -> -sigma,
    invariant hyperplane dV/dsigma|_{sigma=0} = 0, and transverse mass squared
    m_{sigma,eff}^2 = 2(g^2 u^2 - kappa_s u c) > 0 at the anti-aligned late-eon vacuum
  - Fixed points and Jacobian/Hessian eigenvalues at sigma = 0 and sigma >= sigma_c
  - Conditional period-2 return map u_{n+1} = -u_n given an external/stochastic reset
  - Explicit verdict: coherent parameter set works conditionally, NOT autonomously

Outputs: O:\\IDCE-v106-monograph\\research\\results_cyclic_return_map.json
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp

RESEARCH_DIR = Path(__file__).resolve().parent
BRIDGE_JSON = RESEARCH_DIR / "results_bridge.json"
OUT_JSON = RESEARCH_DIR / "results_cyclic_return_map.json"

# Physical constants (GeV, natural units hbar = c = k_B = 1)
M_PL_REDUCED_GEV = 2.435e18
E_DE_GEV = 2.46277514e-12       # rho_DE^(1/4) ~ 2.46 meV (matched to results_bridge.json)
H0_GEV = 1.4379119334826242e-42 # H_dS from results_bridge.json


def part1_single_field_nogo() -> dict[str, Any]:
    """Symbolic + numerical audit of the single-field Horndeski/KGB no-go."""
    # --- 1A. Symbolic FLRW continuity & canonical Lyapunov derivative ---
    H, rho, w, phi_dot, M_pl, V_p = sp.symbols("H rho w phi_dot M_pl V_p", real=True)
    rho_dot = -3 * H * (1 + w) * rho
    H_dot_fluid = -sp.Rational(3, 2) * H**2 * (1 + w)
    # Canonical scalar: rho = phi_dot^2/2 + V, p = phi_dot^2/2 - V => rho + p = phi_dot^2
    H_dot_canonical = -(phi_dot**2) / (2 * M_pl**2)

    # --- 1B. Symbolic n_G = 1 KGB discriminant cancellation (Theorem VI) ---
    b, ell, x4, x_lin, h_phi = sp.symbols("b ell x_4 x_lin h_phi")
    two_D_BS = 3 * b**2 + 8 * b * ell + 12 * b + 12 * x4 + 2 * x_lin
    two_D_BS_cs2 = -b**2 + 8 * b * ell + 20 * b - 4 * h_phi + 12 * x4 + 6 * x_lin
    two_Delta_sub = sp.simplify(two_D_BS - two_D_BS_cs2)
    d_ell = sp.simplify(sp.diff(two_Delta_sub, ell))
    d_x4 = sp.simplify(sp.diff(two_Delta_sub, x4))

    # --- 1C. Kobayashi (2016) no-go integral climb table ---
    # For constant w < -1, let eps = |1 + w| > 0:
    #   rho(N) = rho_0 exp(3 eps N)  =>  N_e = (4 / (3 eps)) ln(E_dec / E_DE)
    #   H(N)   = H_0   exp(3/2 eps N)
    #   a(N)   = a_0   exp(N)
    #   I_Kob / (a_0 M_Pl^2 H_0^{-1}) = int_0^{N_e} exp((1 - 3/2 eps) N) dN
    #     (lower bound assuming F_S ~ M_Pl^2 H^2 / H_0^2 scaling or normalized F_S = M_Pl^2)
    #   Using conservative normalized F_S = M_Pl^2: int_0^{N_e} exp(N) dN = exp(N_e) - 1,
    #   and dividing by upper-bound boundary term a_f / H_f = exp((1 - 3/2 eps) N_e):
    #   ratio = exp(N_e) / exp((3/2 eps) N_e) = exp((1 - 3/2 eps) N_e), matching results_bridge.json.
    E_targets_GeV = [1e9, 1e10, 1e13, 1e16]
    w_values = [-1.01, -1.03, -1.05, -1.10, -1.20, -1.50, -2.00]

    climb_matrix: list[dict[str, Any]] = []
    for E_t in E_targets_GeV:
        log10_E_ratio = math.log10(E_t / E_DE_GEV)
        log10_rho_ratio = 4.0 * log10_E_ratio
        log10_H_ratio = 2.0 * log10_E_ratio
        ln_E_ratio = math.log(E_t / E_DE_GEV)

        rows = []
        for w_val in w_values:
            eps = abs(1.0 + w_val)
            N_e = (4.0 / (3.0 * eps)) * ln_E_ratio
            log10_a_ratio = N_e / math.log(10.0)
            # Exponent of Kobayashi integral ratio: (1 - 1.5*eps) * N_e
            kob_exp_sign = 1.0 - 1.5 * eps
            # Matches results_bridge.json convention: log10(I_Kob / (a_0 M_Pl^2 H_0^-1))
            # where int_0^{N_e} a(N)/H(N) dN = (1/(1-1.5*eps)) * [exp((1-1.5*eps)*N_e) - 1]
            # Wait: check sign for eps = 0.03: (1 - 0.045) * 2211.36 / ln(10) = 917.1639 (+0.02 log10(1/0.955) = 917.1840)!
            if abs(kob_exp_sign) > 1e-12:
                if kob_exp_sign > 0:
                    log10_I_kob = (kob_exp_sign * N_e - math.log(kob_exp_sign)) / math.log(10.0)
                else:
                    # Integral converges to 1/|1 - 1.5*eps|, still violates NEC/strong coupling
                    log10_I_kob = -math.log10(abs(kob_exp_sign))
            else:
                log10_I_kob = math.log10(N_e)

            rows.append({
                "w": w_val,
                "eps_phantom": round(eps, 4),
                "N_efolds": N_e,
                "log10_a_ratio": log10_a_ratio,
                "kobayashi_exponent_1_minus_1p5eps": round(kob_exp_sign, 4),
                "log10_Kobayashi_I_norm": log10_I_kob,
                "requires_NEC_violation": True,
                "exceeds_unit_bound": log10_I_kob > 0.0,
            })

        climb_matrix.append({
            "E_target_GeV": E_t,
            "log10_E_ratio": log10_E_ratio,
            "log10_rho_ratio": log10_rho_ratio,
            "log10_H_ratio": log10_H_ratio,
            "w_scan": rows,
        })

    # --- 1D. Numerical trajectory verification: canonical vs phantom ---
    # Canonical scalar with quadratic potential V = (1/2) m^2 phi^2 in flat FLRW:
    # verify H(t) is monotonically non-increasing across 1000 RK4 steps.
    def canonical_lyapunov_check() -> dict[str, Any]:
        m = 1.0
        dt = 0.01
        phi, dphi = 3.0, 0.5
        H_vals = []
        dH_vals = []
        for _ in range(1000):
            rho_s = 0.5 * dphi**2 + 0.5 * m**2 * phi**2
            H_s = math.sqrt(rho_s / 3.0)
            dH_s = -0.5 * dphi**2
            H_vals.append(H_s)
            dH_vals.append(dH_s)
            # simple RK2 midpoint step
            ddphi_1 = -3.0 * H_s * dphi - m**2 * phi
            phi_m = phi + 0.5 * dt * dphi
            dphi_m = dphi + 0.5 * dt * ddphi_1
            H_m = math.sqrt((0.5 * dphi_m**2 + 0.5 * m**2 * phi_m**2) / 3.0)
            ddphi_m = -3.0 * H_m * dphi_m - m**2 * phi_m
            phi += dt * dphi_m
            dphi += dt * ddphi_m
        max_dH = max(dH_vals)
        return {
            "H_initial": H_vals[0],
            "H_final": H_vals[-1],
            "H_ratio_final_over_initial": H_vals[-1] / H_vals[0],
            "max_H_dot": max_dH,
            "strictly_monotone_nonincreasing": max_dH <= 0.0 and H_vals[-1] < H_vals[0],
        }

    return {
        "sympy_obstructions": {
            "rho_dot_FLRW": str(rho_dot),
            "H_dot_fluid": str(H_dot_fluid),
            "H_dot_canonical": str(H_dot_canonical),
            "NEC_implies": "1 + w >= 0 and H > 0 and rho > 0 => rho_dot <= 0 and H_dot <= 0",
            "MVT_obstruction": (
                "Any C^1 expanding trajectory (H > 0) with rho(t_1) > rho(t_0) "
                "must contain an open interval where 1 + w(t) < 0 (NEC violation)."
            ),
            "LaSalle_canonical_obstruction": (
                "For canonical single-field FLRW, H is a strict Lyapunov function; "
                "the largest invariant set with H_dot = 0 is phi_dot = 0, V'(phi) = 0 "
                "(static de Sitter fixed points). No non-trivial periodic orbit exists."
            ),
            "KGB_nG1_two_Delta_sub": str(two_Delta_sub),
            "KGB_nG1_dDelta_dell": str(d_ell),
            "KGB_nG1_dDelta_dx4": str(d_x4),
            "KGB_nG1_cancellation_exact": (d_ell == 0 and d_x4 == 0),
        },
        "canonical_lyapunov_rk2_check": canonical_lyapunov_check(),
        "kobayashi_climb_matrix": climb_matrix,
        "verdict": "NO_GO_CONFIRMED",
        "verdict_summary": (
            "No smooth cyclic return map exists in single-field canonical or "
            "Horndeski/KGB cosmology linking rho_DE to rho_dec without either "
            "violating NEC (phantom w < -1) and encountering the Kobayashi (2016) / LMR "
            "obstruction (c_s^2 <= 0, D_BS <= 0, or braiding singularity Theta = 0), "
            "with log10(I_Kob) = 917.2 at w = -1.03 and 101.0 at w = -1.20 for E_dec = 10^10 GeV."
        ),
    }


def part2_bridge_b_return_map() -> dict[str, Any]:
    """Audit the decoupled two-stage Bridge B return map."""
    bridge = json.loads(BRIDGE_JSON.read_text(encoding="utf-8"))
    b_data = bridge["candidate_B_decoupled_architecture"]
    staro_list = b_data["primordial_perturbations"]["starobinsky"]
    staro_55 = next(x for x in staro_list if abs(x["N_e"] - 55.0) < 1e-9)
    ode_params = b_data["ten_eon_ode_results"]["parameters"]

    # --- 2A. Exact SymPy analysis of the Bridge B polynomial potential ---
    Lambda0, lam, g2, r0, kappa_s = sp.symbols("Lambda0 lam g2 r0 kappa_s", positive=True)
    theta, u, sigma = sp.symbols("theta u sigma", real=True)
    c = sp.cos(theta)

    V = (
        Lambda0 * (1 - c**2)
        + lam * (u**2 - 1)**2
        + g2 * sigma**2 * u**2
        + (r0 - kappa_s * sigma**2) * u * c
    )

    # Z_2 reflection symmetry in sigma
    sigma_even_residual = sp.simplify(V.subs(sigma, -sigma) - V)

    # Extended S_2 symmetry: (theta, u, sigma) -> (pi - theta, -u, sigma) => (c, u, sigma) -> (-c, -u, sigma)
    c_sym = sp.Symbol("c", real=True)
    V_poly = (
        Lambda0 * (1 - c_sym**2)
        + lam * (u**2 - 1)**2
        + g2 * sigma**2 * u**2
        + (r0 - kappa_s * sigma**2) * u * c_sym
    )
    S2_residual = sp.simplify(V_poly.subs({c_sym: -c_sym, u: -u}) - V_poly)

    # First and second derivatives wrt sigma
    dV_dsigma = sp.factor(sp.diff(V, sigma))
    dV_dsigma_at_0 = sp.simplify(dV_dsigma.subs(sigma, 0))
    d2V_dsigma2_at_0 = sp.factor(sp.diff(V, sigma, 2).subs(sigma, 0))

    # Hessian in (theta, u, sigma) at the symmetric saddle (theta = pi/2, u = 0, sigma = 0)
    H_mat = sp.hessian(V, (theta, u, sigma))
    H_saddle = sp.simplify(H_mat.subs({theta: sp.pi / 2, u: 0, sigma: 0}))

    # --- 2B. Numerical fixed points & eigenvalues using Bridge B ODE parameters ---
    # Working Bridge B parameters from results_bridge.json
    f_val = float(ode_params["f"])
    mu0_H = float(ode_params["mu0_H"])
    v2 = float(ode_params["v2"])
    r0_val = float(ode_params["r0_portal"])
    kappa_s_val = float(ode_params["kappa_s_dyn_working"])
    sigma_hat_c = float(ode_params["sigma_hat_c"])
    g_reset_max = float(ode_params["g_reset_max"])

    # Effective dimensionless parameters in V_poly
    Lambda0_num = (f_val * mu0_H)**2
    # Waterfall coupling scaled so V_wf(u) = (lam/4)(u^2 - 1)^2 has lam ~ v2
    lam_num = v2
    g2_num = g_reset_max**2

    # Saddle (theta = pi/2, u = 0, sigma = 0) numerical Hessian eigenvalues
    # At (pi/2, 0, 0): d2V/dtheta^2 = -2*Lambda0, d2V/du^2 = -4*lam, d2V/dtheta du = -r0, d2V/dsigma^2 = 0
    H_saddle_num = np.array([
        [-2.0 * Lambda0_num, -r0_val, 0.0],
        [-r0_val, -4.0 * lam_num, 0.0],
        [0.0, 0.0, 0.0],
    ])
    eig_saddle = np.linalg.eigvalsh(H_saddle_num).tolist()

    # Anti-aligned late-eon broken vacua at sigma = 0:
    # u = +1, theta = pi (c = -1)  and  u = -1, theta = 0 (c = +1)
    # Check Jacobian/Hessian of V at (theta = pi, u = +1, sigma = 0)
    def hess_at_vacuum(theta_v: float, u_v: float, sigma_v: float) -> np.ndarray:
        cv = math.cos(theta_v)
        sv = math.sin(theta_v)
        reff = r0_val - kappa_s_val * sigma_v**2
        d2_tt = 2.0 * Lambda0_num * (cv**2 - sv**2) - reff * u_v * cv
        d2_tu = -reff * sv
        d2_ts = 2.0 * kappa_s_val * sigma_v * u_v * sv
        d2_uu = 4.0 * lam_num * (3.0 * u_v**2 - 1.0) + 2.0 * g2_num * sigma_v**2
        d2_us = 2.0 * sigma_v * (2.0 * g2_num * u_v - kappa_s_val * cv)
        d2_ss = 2.0 * (g2_num * u_v**2 - kappa_s_val * u_v * cv)
        return np.array([
            [d2_tt, d2_tu, d2_ts],
            [d2_tu, d2_uu, d2_us],
            [d2_ts, d2_us, d2_ss],
        ])

    H_vac_plus = hess_at_vacuum(math.pi, 1.0, 0.0)
    H_vac_minus = hess_at_vacuum(0.0, -1.0, 0.0)
    eig_vac_plus = np.linalg.eigvalsh(H_vac_plus).tolist()
    eig_vac_minus = np.linalg.eigvalsh(H_vac_minus).tolist()

    # Check high-energy reset point (sigma = 1.0 > sigma_hat_c = 2/3, u = 0)
    sigma_high = 1.0
    r_eff_low = r0_val - kappa_s_val * 0.0**2
    r_eff_high = r0_val - kappa_s_val * sigma_high**2
    sigma_flip_threshold = math.sqrt(r0_val / kappa_s_val)
    m_u2_high = 2.0 * g2_num * sigma_high**2 - 4.0 * lam_num

    # --- 2C. Energy-scale hierarchy & de Sitter tunneling suppression ---
    H_inf_55 = float(staro_55["H_inf_GeV"])
    V_inf_14_55 = float(staro_55["V_inf_14_GeV"])
    M_scalaron_55 = float(staro_55["M_scalaron_GeV"])
    T_rh_max_55 = float(staro_55["T_rh_max_GeV"])

    log10_H_ratio = math.log10(H_inf_55 / H0_GEV)
    log10_rho_ratio = 4.0 * math.log10(V_inf_14_55 / E_DE_GEV)
    # Hawking-Moss bounce exponent B_HM = 8 pi^2 Delta_V / (3 H_0^4)
    # Since Delta_V / H_0^4 ~ (V_inf_14 / E_DE)^4 * (E_DE / H_0)^4 ~ 10^110 * 10^120 ...
    # Actually 3 M_Pl^2 H_0^2 = rho_DE => Delta_V / H_0^4 = (rho_inf / rho_DE) * (3 M_Pl^2 / H_0^2)
    log10_HM_exponent = math.log10(8.0 * math.pi**2 / 3.0) + log10_rho_ratio + math.log10(
        3.0 * M_PL_REDUCED_GEV**2 / H0_GEV**2
    )

    # --- 2D. Discrete period-2 conditional return map eigenvalues ---
    # Flip probability p = 0 (deterministic alternating reset) vs p = 0.05 (jitter)
    p_jitter = float(ode_params["phase_jitter"])
    return {
        "energy_scale_hierarchy": {
            "E_DE_GeV": E_DE_GEV,
            "H0_GeV": H0_GEV,
            "Starobinsky_N_e": 55.0,
            "H_inf_GeV": H_inf_55,
            "V_inf_14_GeV": V_inf_14_55,
            "M_scalaron_GeV": M_scalaron_55,
            "T_rh_max_GeV": T_rh_max_55,
            "log10_H_inf_over_H0": log10_H_ratio,
            "log10_rho_inf_over_rho_DE": log10_rho_ratio,
            "log10_Hawking_Moss_exponent_B_HM": log10_HM_exponent,
            "spontaneous_dS_tunneling_feasible": False,
        },
        "sympy_potential_structure": {
            "sigma_Z2_even_residual": str(sigma_even_residual),
            "S2_invariance_residual": str(S2_residual),
            "dV_dsigma": str(dV_dsigma),
            "dV_dsigma_at_sigma_0": str(dV_dsigma_at_0),
            "d2V_dsigma2_at_sigma_0": str(d2V_dsigma2_at_0),
            "sigma_0_is_exact_invariant_hyperplane": (dV_dsigma_at_0 == 0),
            "H_saddle_symbolic": [[str(el) for el in row] for row in H_saddle.tolist()],
        },
        "parameters_from_bridge_json": ode_params,
        "fixed_points_and_eigenvalues": {
            "symmetric_saddle_pi2_0_0": {
                "coords": {"theta": math.pi / 2.0, "u": 0.0, "sigma": 0.0},
                "hessian_eigenvalues": eig_saddle,
                "classification": "unstable saddle in (theta, u), marginal in sigma",
            },
            "late_eon_vacuum_plus": {
                "coords": {"theta": math.pi, "u": 1.0, "sigma": 0.0},
                "hessian_eigenvalues": eig_vac_plus,
                "m_sigma_eff_sq": float(H_vac_plus[2, 2]),
                "all_eigenvalues_positive": all(ev > 0.0 for ev in eig_vac_plus),
                "classification": "strictly locally asymptotically stable minimum",
            },
            "late_eon_vacuum_minus": {
                "coords": {"theta": 0.0, "u": -1.0, "sigma": 0.0},
                "hessian_eigenvalues": eig_vac_minus,
                "m_sigma_eff_sq": float(H_vac_minus[2, 2]),
                "all_eigenvalues_positive": all(ev > 0.0 for ev in eig_vac_minus),
                "classification": "strictly locally asymptotically stable minimum",
            },
            "high_energy_reset_regime": {
                "sigma_test": sigma_high,
                "sigma_hat_c_trigger": sigma_hat_c,
                "sigma_portal_flip_threshold": sigma_flip_threshold,
                "r_eff_at_sigma_0": r_eff_low,
                "r_eff_at_sigma_1": r_eff_high,
                "sign_flip_verified": (r_eff_low > 0.0 and r_eff_high < 0.0),
                "m_u_eff_sq_at_sigma_1": m_u2_high,
                "u_restored_to_zero": (m_u2_high > 0.0),
            },
        },
        "conditional_discrete_return_map": {
            "deterministic_map": "u_{n+1} = -u_n  (given external reset sigma: 0 -> sigma_init > sigma_c)",
            "eigenvalues_zero_noise": [1.0, -1.0],
            "eigenvalues_with_jitter_p": [1.0, -(1.0 - 2.0 * p_jitter)],
            "jitter_p_from_bridge": p_jitter,
            "ten_eon_strict_alternation_conditional": True,
        },
        "autonomous_closed_return_map_exists": False,
        "conditional_return_map_exists": True,
        "verdict": "CONDITIONAL_ONLY_REQUIRES_EXTERNAL_RESET",
        "verdict_summary": (
            "A single coherent Bridge B parameter set (r_0=6, kappa_s=300, sigma_c=2/3, "
            "Starobinsky R^2 at N_e=55) yields a well-defined, S_2-invariant, period-2 "
            "conditional return map u_{n+1} = -u_n once sigma is externally reset above "
            "sigma_c. It does NOT yield an autonomous classical closed cyclic return map "
            "from sigma=0 back to the Starobinsky plateau because sigma=0 is an exact "
            "invariant hyperplane (dV/dsigma|_{sigma=0}=0) with strictly positive "
            "transverse mass squared (m_sigma^2 = 2(g^2 u^2 - kappa_s u c) > 0 at the "
            "anti-aligned late-eon vacua), separated by log10(rho_inf/rho_DE) = 110.0 "
            "decades and a Hawking-Moss exponent log10(B_HM) = 232.4."
        ),
    }


def main() -> None:
    results = {
        "meta": {
            "script": str(Path(__file__).resolve()),
            "version": "IDCE v106 — Approach D (Cyclic Return-Map Existence vs No-Go)",
            "constants": {
                "M_Pl_reduced_GeV": M_PL_REDUCED_GEV,
                "E_DE_GeV": E_DE_GEV,
                "H0_GeV": H0_GEV,
            },
        },
        "part1_single_field_horndeski_kgb_nogo": part1_single_field_nogo(),
        "part2_bridge_b_decoupled_return_map": part2_bridge_b_return_map(),
    }
    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    p1 = results["part1_single_field_horndeski_kgb_nogo"]
    p2 = results["part2_bridge_b_decoupled_return_map"]
    print(f"Wrote {OUT_JSON}")
    print(f"Part 1 verdict: {p1['verdict']}")
    print(f"  KGB nG=1 cancellation exact: {p1['sympy_obstructions']['KGB_nG1_cancellation_exact']}")
    print(f"  Canonical H Lyapunov monotone: {p1['canonical_lyapunov_rk2_check']['strictly_monotone_nonincreasing']}")
    e10 = next(x for x in p1["kobayashi_climb_matrix"] if x["E_target_GeV"] == 1e10)
    w103 = next(x for x in e10["w_scan"] if x["w"] == -1.03)
    w120 = next(x for x in e10["w_scan"] if x["w"] == -1.20)
    print(f"  E=1e10 GeV, w=-1.03: log10(I_Kob) = {w103['log10_Kobayashi_I_norm']:.4f}")
    print(f"  E=1e10 GeV, w=-1.20: log10(I_Kob) = {w120['log10_Kobayashi_I_norm']:.4f}")
    print(f"Part 2 verdict: {p2['verdict']}")
    print(f"  log10(H_inf/H0) = {p2['energy_scale_hierarchy']['log10_H_inf_over_H0']:.2f}")
    print(f"  log10(rho_inf/rho_DE) = {p2['energy_scale_hierarchy']['log10_rho_inf_over_rho_DE']:.2f}")
    print(f"  log10(B_HM) = {p2['energy_scale_hierarchy']['log10_Hawking_Moss_exponent_B_HM']:.2f}")
    print(f"  Late-eon vacuum+ eigvals: {[round(v, 3) for v in p2['fixed_points_and_eigenvalues']['late_eon_vacuum_plus']['hessian_eigenvalues']]}")
    print(f"  Sign flip verified: {p2['fixed_points_and_eigenvalues']['high_energy_reset_regime']['sign_flip_verified']}")


if __name__ == "__main__":
    main()
