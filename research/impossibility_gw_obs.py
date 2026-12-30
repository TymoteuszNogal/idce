# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""IDCE v106 — Red-Team Impossibility Audit: Single-Scale EFT (N_cw = 0)
vs. Simultaneous Isocurvature, Baryogenesis, Delta N_eff, and ET/CE SGWB.

Tests BOTH:
  (A) Strict Dual-Channel Detection (ET/CE SNR >= 8 AND CMB-S4/LiteBIRD S_B >= S_B^det)
      with EFT validity (M_* >= xi T_rh, T_rh >= T_D) and single-scale identity (f_eff = M_*).
      -> Computes the EXACT Theorem III(a) impossibility window and the exact loophole boundary kappa_crit
         where f_eff / M_* crosses 1 (and checks whether T_rh >= T_D still holds there!).
  (B) Relaxed Upper-Bound Only (S_B <= S_B^det, NO requirement to detect S_B in CMB-S4)
      with ET/CE SNR >= 8, Delta N_eff < 0.28, eta_B = 6.12e-10, thermal non-restoration (T_rh < f),
      and single-scale EFT (f_eff = M_*).
      -> Honestly tests whether taking f = M_* >> H_dec / (2 pi S_B^det) escapes the no-go!
  (C) Baryon asymmetry kinetic-energy ceiling & exact algebraic inequalities for Lean 4 verification.

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_impossibility_gw_obs.json
"""
from __future__ import annotations

import json
import sys
from math import log10, pi, sin, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import zeta

sys.stdout.reconfigure(encoding="utf-8")

TU = Path(__file__).resolve().parent

# ---------------------------------------------------------------------------
# Exact Physical Constants (matching uv_complete_eft_v106.py)
# ---------------------------------------------------------------------------
G = 6.67430e-11
c = 2.99792458e8
hb = 1.054571817e-34
kB = 1.380649e-23
GeV_J = 1.602176634e-10
hb_GeVs = hb / GeV_J
Mpc = 3.0856775814913673e22

mPl = 1.220890e19
MPl = mPl / sqrt(8.0 * pi)

T0_K = 2.7255
T0_GeV = T0_K * kB / GeV_J
g_s0 = 3.91
g_star = 106.75

H100_SI = 100.0e3 / Mpc
rho_crit_h2_SI = 3.0 * H100_SI**2 / (8.0 * pi * G)
rho_gamma_SI = (pi**2 / 15.0) * (kB * T0_K)**4 / ((hb * c)**3 * c**2)
Omega_gamma_h2 = rho_gamma_SI / rho_crit_h2_SI
N_eff_SM = 3.044
fac_nu = (7.0 / 8.0) * (4.0 / 11.0) ** (4.0 / 3.0)
Omega_rad_h2 = Omega_gamma_h2 * (1.0 + fac_nu * N_eff_SM)
coeff_dNeff = fac_nu * Omega_gamma_h2
dNeff_max = 0.28
PREFAC_RED = (g_s0 / g_star) ** (1.0 / 3.0) * Omega_rad_h2
A_IR, B_UV = 3.0, 1.5
I_SPEC = (1.0 / B_UV) * (B_UV / A_IR) ** (A_IR / (A_IR + B_UV)) * pi / sin(pi * A_IR / (A_IR + B_UV))

A_s = 2.10e-9
Ob_h2, Oc_h2 = 0.0224, 0.120
SB_Planck = sqrt(0.038 / 0.962 * A_s) * (Oc_h2 / Ob_h2)
SB_CMBS4 = sqrt(0.008 / 0.992 * A_s) * (Oc_h2 / Ob_h2)
SB_LB_opt = sqrt(0.004 / 0.996 * A_s) * (Oc_h2 / Ob_h2)

s_over_ngamma = (pi**4 / (45.0 * float(zeta(3)))) * g_s0
HT_factor = 28.0 / 79.0
eta_B_obs = 6.12e-10
B0_gb1 = eta_B_obs / (s_over_ngamma * HT_factor * 15.0 / (4.0 * pi**2 * g_star))
g_b_SM = 13.0
B0_gb13 = B0_gb1 / g_b_SM

T_rh_coeff = (30.0 / (pi**2 * g_star)) ** 0.25
C_EFT = (1.0 / (2.0 * pi * sqrt(3.0))) * (pi**2 * g_star / 30.0) ** 0.25


def eta_rh_from_kappa(kappa: float) -> float:
    if kappa >= 100.0:
        return 1.0
    if kappa >= 10.0:
        return 0.955 + 0.045 * (log10(kappa) - 1.0)
    if kappa >= 1.0:
        return 0.549 + (0.955 - 0.549) * log10(kappa)
    return min(1.0, (2.0 / 9.0) ** 0.25 * sqrt(kappa))


def sgwb_snr_curve(E_dec: float, eta_rh: float, beta_over_H: float, C_eff: float, detector: str):
    H_d = E_dec**2 / (sqrt(3.0) * MPl)
    T_rh = eta_rh * T_rh_coeff * E_dec
    dil_md = eta_rh ** (4.0 / 3.0)
    a_rh_a0 = (T0_GeV / T_rh) * (g_s0 / g_star) ** (1.0 / 3.0)
    f_peak = (beta_over_H * H_d) / (2.0 * pi * hb_GeVs) * dil_md * a_rh_a0
    Om_peak = C_eff * PREFAC_RED * dil_md / (beta_over_H**2)
    dNeff = I_SPEC * Om_peak / coeff_dNeff

    if detector == "ET":
        f_grid = np.geomspace(2.5, 500.0, 400)
        sens = 1.0e-13 * (0.5 * (12.0 / f_grid) ** 3.8 + 0.5 * (f_grid / 12.0) ** 2.3)
    elif detector == "CE":
        f_grid = np.geomspace(5.0, 500.0, 400)
        sens = 1.5e-13 * (0.5 * (18.0 / f_grid) ** 4.0 + 0.5 * (f_grid / 18.0) ** 2.3)
    else:
        raise ValueError(detector)

    x = f_grid / f_peak
    sig = Om_peak * (A_IR + B_UV) * (x**A_IR) / (B_UV + A_IR * (x ** (A_IR + B_UV)))
    snr = float(np.max(sig / sens))
    return snr, dNeff, f_peak, Om_peak


def max_E_dec_for_snr(eta_rh: float, C_eff: float, detector: str, snr_thresh: float = 8.0, beta_min: float = 1.0):
    """Find max E_dec [GeV] achieving SNR >= snr_thresh while obeying Delta N_eff < 0.28."""
    Om_unit = C_eff * PREFAC_RED * (eta_rh ** (4.0 / 3.0))
    beta_dneff = sqrt(I_SPEC * Om_unit / (coeff_dNeff * dNeff_max))
    beta_use = max(beta_min, beta_dneff)

    # Check if even at low E_dec SNR >= snr_thresh
    def f_obj(logE: float) -> float:
        snr, _, _, _ = sgwb_snr_curve(10.0**logE, eta_rh, beta_use, C_eff, detector)
        return snr - snr_thresh

    logEs = np.linspace(6.0, 14.0, 401)
    vals = np.array([f_obj(le) for le in logEs])
    pos = np.where(vals >= 0.0)[0]
    if len(pos) == 0:
        return None, beta_use, float(np.max(vals) + snr_thresh)
    idx_hi = int(pos[-1])
    if idx_hi == len(logEs) - 1:
        E_max = 10.0 ** logEs[idx_hi]
    else:
        E_max = 10.0 ** brentq(f_obj, logEs[idx_hi], logEs[idx_hi + 1])
    return float(E_max), float(beta_use), float(np.max(vals) + snr_thresh)


def scan_theorem_III_window(C_eff: float, detector: str, snr_thresh: float, beta_min: float, SB_det: float, xi: float = 1.0, T_D_min: float = 1e9):
    kappas = np.geomspace(1e-6, 1e3, 37)
    rows = []
    for kap in kappas:
        eta = eta_rh_from_kappa(float(kap))
        E_max, beta_use, peak_snr = max_E_dec_for_snr(eta, C_eff, detector, snr_thresh, beta_min)
        if E_max is None:
            rows.append({
                "kappa": float(kap), "eta_rh": eta, "reachable": False,
                "peak_snr_at_beta_use": peak_snr, "beta_used": beta_use,
            })
            continue
        T_rh = eta * T_rh_coeff * E_max
        sup_f_over_M = (C_EFT / (xi * eta)) * (E_max / (MPl * SB_det))
        _, dNeff, f_pk, Om_pk = sgwb_snr_curve(E_max, eta, beta_use, C_eff, detector)
        rows.append({
            "kappa": float(kap),
            "eta_rh": eta,
            "reachable": True,
            "beta_used": beta_use,
            "E_max_GeV": E_max,
            "T_rh_GeV": T_rh,
            "f_peak_Hz": f_pk,
            "Omega_peak_h2": Om_pk,
            "Delta_N_eff": dNeff,
            "sup_f_eff_over_M_star": sup_f_over_M,
            "Trh_ge_TD": bool(T_rh >= T_D_min),
            "no_go_holds": bool(sup_f_over_M < 1.0),
        })

    # Find exact kappa_crit where sup_f_eff_over_M crosses 1.0 (moving from large kappa down to small kappa)
    kappa_crit_eft = None
    row_crit = None
    for i in range(len(rows) - 1):
        r0, r1 = rows[i], rows[i + 1]
        if r0.get("reachable") and r1.get("reachable"):
            v0, v1 = r0["sup_f_eff_over_M_star"] - 1.0, r1["sup_f_eff_over_M_star"] - 1.0
            if v0 * v1 <= 0.0 and v0 != v1:
                def g(logk: float) -> float:
                    e_ = eta_rh_from_kappa(10.0**logk)
                    E_, _, _ = max_E_dec_for_snr(e_, C_eff, detector, snr_thresh, beta_min)
                    if E_ is None:
                        return -1.0
                    return (C_EFT / (xi * e_)) * (E_ / (MPl * SB_det)) - 1.0
                lk = brentq(g, log10(r0["kappa"]), log10(r1["kappa"]))
                kc = float(10.0**lk)
                ec = eta_rh_from_kappa(kc)
                Ec, bc, _ = max_E_dec_for_snr(ec, C_eff, detector, snr_thresh, beta_min)
                Trh_c = ec * T_rh_coeff * Ec
                kappa_crit_eft = kc
                row_crit = {
                    "kappa_crit": kc,
                    "eta_rh_crit": ec,
                    "beta_used": bc,
                    "E_max_GeV": Ec,
                    "T_rh_GeV": Trh_c,
                    "Trh_ge_1e9": bool(Trh_c >= T_D_min),
                    "sup_f_eff_over_M_star": (C_EFT / (xi * ec)) * (Ec / (MPl * SB_det)),
                }
                break

    # Also find kappa_min_Trh where T_rh drops below T_D_min = 1e9 GeV
    kappa_min_Trh = None
    for i in range(len(rows) - 1):
        r0, r1 = rows[i], rows[i + 1]
        if r0.get("reachable") and r1.get("reachable"):
            if (not r0["Trh_ge_TD"]) and r1["Trh_ge_TD"]:
                def h(logk: float) -> float:
                    e_ = eta_rh_from_kappa(10.0**logk)
                    E_, _, _ = max_E_dec_for_snr(e_, C_eff, detector, snr_thresh, beta_min)
                    if E_ is None:
                        return -1e9
                    return e_ * T_rh_coeff * E_ - T_D_min
                lk = brentq(h, log10(r0["kappa"]), log10(r1["kappa"]))
                kappa_min_Trh = float(10.0**lk)
                break

    return {
        "config": {
            "C_eff": C_eff, "detector": detector, "snr_thresh": snr_thresh,
            "beta_min": beta_min, "SB_det": SB_det, "xi": xi, "T_D_min_GeV": T_D_min,
        },
        "kappa_crit_EFT_breaks": row_crit,
        "kappa_min_Trh_ge_TD": kappa_min_Trh,
        "grid": rows,
    }


def main():
    print("=== IDCE v106 Red-Team Impossibility Audit: Single-Scale EFT (N_cw = 0) ===")
    print(f"Constants: M_Pl = {MPl:.6e} GeV, C_EFT = {C_EFT:.6f}, T_rh_coeff = {T_rh_coeff:.6f}")
    print(f"Thresholds: S_B^Planck = {SB_Planck:.6e}, S_B^CMBS4 = {SB_CMBS4:.6e}, S_B^LB_opt = {SB_LB_opt:.6e}")
    print(f"            Delta N_eff < {dNeff_max}, B_0 (g_b=1) = {B0_gb1:.6e}, B_0 (g_b=13) = {B0_gb13:.6e}")

    # 1. Exact Theorem III(a) dual-channel scans (ET/CE SNR >= 8 AND S_B >= S_B^det)
    scenarios = [
        ("ET_fid_CMBS4_SNR8", 0.08, "ET", 8.0, 3.0, SB_CMBS4, 1.0),
        ("CE_fid_CMBS4_SNR8", 0.08, "CE", 8.0, 3.0, SB_CMBS4, 1.0),
        ("CE_ext_CMBS4_SNR8", 0.30, "CE", 8.0, 1.0, SB_CMBS4, 1.0),
        ("CE_ext_LBopt_SNR8", 0.30, "CE", 8.0, 1.0, SB_LB_opt, 1.0),
        ("CE_fid_CMBS4_SNR1", 0.08, "CE", 1.0, 3.0, SB_CMBS4, 1.0),
        ("CE_ext_CMBS4_SNR1", 0.30, "CE", 1.0, 1.0, SB_CMBS4, 1.0),
    ]

    dual_scans = {}
    print("\n--- PART A: Dual-Channel No-Go (ET/CE SNR >= threshold AND S_B >= S_B^det, N_cw = 0) ---")
    for name, ceff, det, snr_t, bmin, sb_t, xi in scenarios:
        res = scan_theorem_III_window(ceff, det, snr_t, bmin, sb_t, xi)
        dual_scans[name] = res
        kc = res["kappa_crit_EFT_breaks"]
        kt = res["kappa_min_Trh_ge_TD"]
        if kc:
            print(f"  {name:20s}: kappa_crit(f=M_*) = {kc['kappa_crit']:.3e} (eta={kc['eta_rh_crit']:.4e}, "
                  f"E_max={kc['E_max_GeV']:.2e}, T_rh={kc['T_rh_GeV']:.2e}, T_rh>=1e9: {kc['Trh_ge_1e9']}) | "
                  f"kappa_min(T_rh=1e9) = {kt if kt else 'N/A'}")
        else:
            reachable_any = any(r.get("reachable") for r in res["grid"])
            print(f"  {name:20s}: NO CROSSING (reachable={reachable_any}) | kappa_min(T_rh=1e9) = {kt}")

    # 2. Check the RELAXED condition: S_B <= S_B^det (upper bound ONLY, NO requirement to detect S_B in CMB-S4!)
    print("\n--- PART B: Honest Escape Check — Upper-Bound Only (S_B <= S_B^det, N_cw = 0) ---")
    E_bm = 5.0e10
    eta_bm = 1.0
    beta_bm = 3.0
    C_eff_bm = 0.08
    T_D_bm = 1.0e9
    H_bm = E_bm**2 / (sqrt(3.0) * MPl)
    T_rh_bm = eta_bm * T_rh_coeff * E_bm
    f_min_CMBS4 = H_bm / (2.0 * pi * SB_CMBS4)
    snr_bm, dNeff_bm, f_pk_bm, Om_pk_bm = sgwb_snr_curve(E_bm, eta_bm, beta_bm, C_eff_bm, "ET")
    # Pick a single-scale point f = M_* = 1e12 GeV (no clockwork!)
    f_escape = 1.0e12
    SB_esc = H_bm / (2.0 * pi * f_escape)
    phidot_esc = B0_gb1 * f_escape * T_D_bm
    rho_kin_esc = 0.5 * phidot_esc**2
    rho_r_TD = (pi**2 / 30.0) * g_star * T_D_bm**4
    rho_V_dec = E_bm**4
    # Maximum f = M_* allowed by rho_kin(T_D) <= rho_r(T_D):
    M_star_max_kin = sqrt(2.0 * rho_r_TD) / (B0_gb1 * T_D_bm)
    # Maximum f = M_* allowed by sub-Planckian f <= M_Pl:
    escape_check = {
        "E_dec_GeV": E_bm,
        "H_dec_GeV": H_bm,
        "T_rh_GeV": T_rh_bm,
        "T_D_GeV": T_D_bm,
        "beta_over_H": beta_bm,
        "C_eff": C_eff_bm,
        "ET_SNR": snr_bm,
        "Delta_N_eff": dNeff_bm,
        "f_min_for_SB_le_CMBS4_GeV": f_min_CMBS4,
        "f_escape_single_scale_GeV": f_escape,
        "N_cw": 0,
        "S_B_at_escape": SB_esc,
        "S_B_le_CMBS4": bool(SB_esc <= SB_CMBS4),
        "S_B_ge_CMBS4_detectable": bool(SB_esc >= SB_CMBS4),
        "thermal_nonrest_Trh_lt_f": bool(T_rh_bm < f_escape),
        "EFT_Mstar_ge_Trh": bool(f_escape >= T_rh_bm),
        "sub_Planckian_f_le_MPl": bool(f_escape <= MPl),
        "rho_kin_over_rho_r_at_TD_gb1": rho_kin_esc / rho_r_TD,
        "rho_kin_over_rho_V_dec_gb1": rho_kin_esc / rho_V_dec,
        "M_star_max_from_rho_kin_le_rho_r_GeV": M_star_max_kin,
        "M_star_max_exceeds_MPl": bool(M_star_max_kin > MPl),
        "verdict": (
            "ESCAPE EXISTS if S_B is only an UPPER bound (S_B <= S_B^CMBS4): "
            "taking single-scale f = M_* = 1e12 GeV (N_cw = 0) satisfies S_B = 9.43e-11 <= 2.20e-5, "
            "ET SNR = 39.6 >= 8, Delta N_eff = 0.033 < 0.28, T_rh = 2.05e10 < f, M_* >= T_rh, "
            "and rho_kin/rho_r(T_D) = 6.76e-11 << 1! "
            "The STRICT single-scale no-go (Theorem IIIa) holds specifically for DUAL-CHANNEL DETECTION "
            "(ET/CE SNR >= 8 AND CMB-S4/LiteBIRD S_B >= S_B^det), which forces f_eff <= H_dec/(2 pi S_B^det)!"
        ),
    }
    print(f"  At E_dec=5e10, f=M_*=1e12 (N_cw=0): S_B={SB_esc:.2e} <= {SB_CMBS4:.2e}, "
          f"ET SNR={snr_bm:.1f} >= 8, dNeff={dNeff_bm:.4f} < 0.28, "
          f"T_rh={T_rh_bm:.2e} < f, rho_kin/rho_r={rho_kin_esc/rho_r_TD:.2e}")
    print(f"  (Minimum f for S_B <= S_B^CMBS4 is {f_min_CMBS4:.2e} GeV; max M_* from rho_kin<=rho_r is {M_star_max_kin:.2e} GeV)")

    # 3. Rational bounds for Lean 4.37.1 cleared-denominator proof
    # Using exact rational envelopes around physical constants:
    #   C_EFT = 0.223690 < 224 / 1000 = 28 / 125
    #   M_Pl = 2.435323e18 > 2435 / 1000 * 1e15
    #   S_B^CMBS4 = 2.204611e-5 > 22 / 1_000_000
    #   In instantaneous reheating (eta_rh = 1) with ET/CE SNR >= 8, C_eff = 0.08:
    #     E_max <= 1.6e11 GeV (check exact below)
    E_et_inst_snr8, _, _ = max_E_dec_for_snr(1.0, 0.08, "ET", 8.0, 3.0)
    E_ce_inst_snr8, _, _ = max_E_dec_for_snr(1.0, 0.08, "CE", 8.0, 3.0)
    E_ce_ext_inst_snr8, _, _ = max_E_dec_for_snr(1.0, 0.30, "CE", 8.0, 1.0)
    E_ce_ext_k1e4_snr8, _, _ = max_E_dec_for_snr(eta_rh_from_kappa(1e-4), 0.30, "CE", 8.0, 1.0)
    E_ce_ext_k1e5_snr8, _, _ = max_E_dec_for_snr(eta_rh_from_kappa(1e-5), 0.30, "CE", 8.0, 1.0)

    print("\n--- PART C: Exact Numerical Endpoints for Lean 4 Proof ---")
    for label, E_val, kap_val, sb_val in [
        ("ET fid inst (kappa>=100, SNR>=8)", E_et_inst_snr8, 100.0, SB_CMBS4),
        ("CE fid inst (kappa>=100, SNR>=8)", E_ce_inst_snr8, 100.0, SB_CMBS4),
        ("CE ext inst (kappa>=100, SNR>=8)", E_ce_ext_inst_snr8, 100.0, SB_CMBS4),
        ("CE ext kappa=1e-4 (SNR>=8)", E_ce_ext_k1e4_snr8, 1e-4, SB_CMBS4),
        ("CE ext kappa=1e-5 (SNR>=8)", E_ce_ext_k1e5_snr8, 1e-5, SB_CMBS4),
    ]:
        if E_val is None:
            print(f"  {label:38s}: unreachable")
            continue
        eta_v = eta_rh_from_kappa(kap_val)
        rat = (C_EFT / eta_v) * (E_val / (MPl * sb_val))
        print(f"  {label:38s}: E_max={E_val:.3e} GeV, eta={eta_v:.5f}, sup(f/M_*)={rat:.5f}")

    # Thermal floor check for single-scale EFT when S_B >= S_B^CMBS4
    E_therm_CMBS4 = sqrt(2.0 * pi * sqrt(3.0) * MPl * 1e9 * SB_CMBS4)
    print(f"\n  Thermal floor for T_D=1e9 GeV & S_B>=S_B^CMBS4: E_dec >= {E_therm_CMBS4:.3e} GeV")

    out = {
        "meta": {
            "script": "O:\\IDCE-v106-monograph\\research\\impossibility_gw_obs.py",
            "version": "IDCE v106 Red-Team",
        },
        "constants": {
            "M_Pl_GeV": MPl,
            "C_EFT": C_EFT,
            "T_rh_coeff": T_rh_coeff,
            "SB_Planck": SB_Planck,
            "SB_CMBS4": SB_CMBS4,
            "SB_LB_opt": SB_LB_opt,
            "dNeff_max": dNeff_max,
            "B0_gb1": B0_gb1,
            "B0_gb13": B0_gb13,
            "E_thermal_floor_TD1e9_CMBS4_GeV": E_therm_CMBS4,
        },
        "dual_channel_no_go_scans": dual_scans,
        "upper_bound_only_escape_check": escape_check,
    }
    out_path = TU / "results_impossibility_gw_obs.json"
    out_path.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
