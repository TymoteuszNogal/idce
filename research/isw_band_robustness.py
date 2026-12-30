# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""IDCE v106 — Robustness & Observational-Safety Audit of the DESI Dovekie CPL + α_M Band.

Compares the newly discovered luminal Horndeski α_M band
  (α_M0 ≈ 0.01–0.08, α_B0 ≈ -0.39 to -0.02, β_1 = 0, α_T = 0, propto_omega)
head-to-head against:
  - flat ΛCDM (Ω_m0 = 0.3007 and Planck 2018 Ω_m0 = 0.3153),
  - old minimally coupled KGB n_G = 2 fiducial (I_ISW(0) = +0.3242, wrong sign).

Exact checks performed:
  1. 2D stability + I_ISW < 0 + |M_*^2 - 1| <= 0.10 + chi2_fs8 < 10 mapping across
     (α_M0, α_B0) for α_K0 in {0.5, 0.811, 1.5, 3.0} on DESI Dovekie CPL
     (w0 = -0.803, wa = -0.720, Ω_m0 = 0.3007, Ω_r0 = 9.0e-5).
  2. Strong-coupling / ghost-boundary margin (D_min and normalized D/s over
     z in [0, 2] and full N in [-3, 0]), early-time safety (M_*^2(z=1100) and
     M_*^2(z=1e9)), and g-ISW cross-correlation amplitude A_ISW(z) for
     z in [0.1, 1.5] vs ΛCDM.
  3. Honest DESI DR2 Table IV (13 BAO) + Planck 2018 CHW2019 (3 CMB) distance
     compatibility + ±10% / ±20% Monte Carlo non-fine-tuning check.

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_isw_band_robustness.json

Run:
  uv run O:\\IDCE-v106-monograph\\research\\isw_band_robustness.py
"""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import minimize

sys.stdout.reconfigure(encoding="utf-8")

RESEARCH = Path(__file__).resolve().parent
OUT_JSON = RESEARCH / "results_isw_band_robustness.json"
FISHER_JSON = RESEARCH / "results_fisher_identifiability.json"
THM6_JSON = RESEARCH / "results_thm6_kgb.json"
MCMC_JSON = RESEARCH / "results_option_b_mcmc.json"

# ------------------------------------------------------------------ Exact conventions matching impossibility_dhost_cpl.py
W0 = -0.803
WA = -0.720
OM0 = 0.3007
ORAD0 = 9.0e-5
OL0 = 1.0 - OM0 - ORAD0
SIG8_LCDM = 0.811
N_INI = -3.0
N_GRID = 301

# SDSS/eBOSS DR16 consensus f*sigma_8 (6 points) — exact match to impossibility_dhost_cpl.py
EBOSS_PTS = [
    (0.15, 0.530, 0.160),
    (0.38, 0.497, 0.045),
    (0.51, 0.459, 0.038),
    (0.70, 0.473, 0.041),
    (0.85, 0.315, 0.095),
    (1.48, 0.462, 0.045),
]
EBOSS_Z = np.array([p[0] for p in EBOSS_PTS])
EBOSS_OBS = np.array([p[1] for p in EBOSS_PTS])
EBOSS_SIG = np.array([p[2] for p in EBOSS_PTS])
EBOSS_N = -np.log(1.0 + EBOSS_Z)

# DESI DR2 Table IV (13 BAO points) + Planck 2018 CHW2019 compressed prior (3 points)
C_KM_S = 299792.458
OMB_H2 = 0.02237
OMR_H2 = 4.183e-5
DESI_DATA = [
    (0.295, "DV", 7.942, 0.075),
    (0.510, "DM", 13.588, 0.167),
    (0.510, "DH", 21.863, 0.425),
    (0.706, "DM", 17.351, 0.177),
    (0.706, "DH", 19.455, 0.330),
    (0.934, "DM", 21.576, 0.152),
    (0.934, "DH", 17.641, 0.193),
    (1.321, "DM", 27.601, 0.318),
    (1.321, "DH", 14.176, 0.221),
    (1.484, "DM", 30.512, 0.760),
    (1.484, "DH", 12.817, 0.516),
    (2.330, "DM", 38.988, 0.531),
    (2.330, "DH", 8.632, 0.101),
]
CHW_MEAN = np.array([1.7502, 301.471, 0.02236])
CHW_SIG = np.array([0.0046, 0.090, 0.00015])
CHW_CORR = np.array([
    [1.00, 0.46, -0.66],
    [0.46, 1.00, -0.33],
    [-0.66, -0.33, 1.00],
])
CHW_INV = np.linalg.inv(np.outer(CHW_SIG, CHW_SIG) * CHW_CORR)

# Redshift evaluation points for g-ISW amplitude table
Z_ISW_PTS = [0.0, 0.1, 0.3, 0.5, 0.7, 1.0, 1.2, 1.5]
N_ISW_PTS = np.array([-math.log(1.0 + z) for z in Z_ISW_PTS])

# Precomputed grids
NS_FULL = np.linspace(N_INI, 0.0, N_GRID)
A_FULL = np.exp(NS_FULL)
Z_FULL = np.exp(-NS_FULL) - 1.0
MASK_Z02 = Z_FULL <= 2.0 + 1e-9

RM_FULL = OM0 * np.exp(-3.0 * NS_FULL)
RR_FULL = ORAD0 * np.exp(-4.0 * NS_FULL)
RDE_FULL = OL0 * np.exp(-3.0 * (1.0 + W0 + WA) * NS_FULL - 3.0 * WA * (1.0 - A_FULL))
H2_FULL = RM_FULL + RR_FULL + RDE_FULL
W_FULL = W0 + WA * (1.0 - A_FULL)
EH_FULL = 0.5 * (-3.0 * RM_FULL - 4.0 * RR_FULL - 3.0 * (1.0 + W_FULL) * RDE_FULL) / H2_FULL
OM_Z_FULL = RM_FULL / H2_FULL
OR_Z_FULL = RR_FULL / H2_FULL
ODE_Z_FULL = RDE_FULL / H2_FULL

# propto_omega shape s(N) = Omega_DE(N) / Omega_DE0 and analytical derivative ds/dN
S_FULL = ODE_Z_FULL / OL0
DS_FULL = (-3.0 * (1.0 + W_FULL) - 2.0 * EH_FULL) * S_FULL

# Integral int_0^N s(n) dn (<= 0 for N < 0)
INT_S_FULL = np.zeros_like(NS_FULL)
for _i in range(len(NS_FULL) - 2, -1, -1):
    _dN = NS_FULL[_i + 1] - NS_FULL[_i]
    INT_S_FULL[_i] = INT_S_FULL[_i + 1] - 0.5 * (S_FULL[_i] + S_FULL[_i + 1]) * _dN


def _omega_de_scalar(N: float, om0: float = OM0, orad0: float = ORAD0, w0: float = W0, wa: float = WA) -> float:
    ol0 = 1.0 - om0 - orad0
    a = math.exp(N)
    rm = om0 * math.exp(-3.0 * N)
    rr = orad0 * math.exp(-4.0 * N)
    # Guard against underflow/overflow at very early times (z=1100, z=1e9)
    expo = -3.0 * (1.0 + w0 + wa) * N - 3.0 * wa * (1.0 - a)
    if expo < -700.0:
        rde = 0.0
    else:
        rde = ol0 * math.exp(min(expo, 700.0))
    return rde / (rm + rr + rde)


def compute_early_time_int_s(z_max: float, om0: float = OM0, orad0: float = ORAD0, w0: float = W0, wa: float = WA) -> float:
    """Computes I = int_0^{-ln(1+z_max)} [Omega_DE(N)/Omega_DE0] dN (<= 0)."""
    ol0 = 1.0 - om0 - orad0
    n_lo = -math.log(1.0 + z_max)
    # Integrate in log-space from n_lo to 0 (s vanishes super-fast for N < -3)
    val, _ = quad(lambda n: _omega_de_scalar(n, om0, orad0, w0, wa) / ol0, n_lo, 0.0, epsabs=1e-14, epsrel=1e-10, limit=200)
    return -float(val)


def compute_lcdm_reference(om0: float = OM0, orad0: float = ORAD0) -> dict:
    ol0 = 1.0 - om0 - orad0

    def rhs(N: float, y: list[float]) -> list[float]:
        h2 = om0 * math.exp(-3.0 * N) + orad0 * math.exp(-4.0 * N) + ol0
        eh = -0.5 * (3.0 * om0 * math.exp(-3.0 * N) + 4.0 * orad0 * math.exp(-4.0 * N)) / h2
        om_z = om0 * math.exp(-3.0 * N) / h2
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * om_z * y[0]]

    sol = solve_ivp(rhs, (N_INI, 0.0), [math.exp(N_INI), math.exp(N_INI)], rtol=1e-9, atol=1e-11, dense_output=True)
    d0 = float(sol.sol(0.0)[0])
    scale = SIG8_LCDM / d0
    chi2_fs8 = sum(((float(sol.sol(-math.log(1.0 + z))[1]) * scale - obs) / sig) ** 2 for z, obs, sig in EBOSS_PTS)
    isw_pts = {}
    for z, n in zip(Z_ISW_PTS, N_ISW_PTS):
        y = sol.sol(float(n))
        isw_pts[f"{z:.1f}"] = float(y[1] / y[0] - 1.0)
    return {
        "om0": om0,
        "orad0": orad0,
        "d0": d0,
        "scale": scale,
        "chi2_fs8": float(chi2_fs8),
        "isw_z0": isw_pts["0.0"],
        "isw_by_z": isw_pts,
    }


def eval_luminal_point(
    aM0: float,
    aB0: float,
    aK0: float,
    lcdm_isw_by_z: dict[str, float],
    full_diagnostics: bool = False,
) -> dict:
    """Exact BS14 luminal Horndeski (β_1 = 0, α_T = 0, propto_omega) evaluation."""
    lnM2 = aM0 * INT_S_FULL
    M2_full = np.exp(lnM2)
    M2_z02 = M2_full[MASK_Z02]
    max_M2_dev_z02 = float(np.max(np.abs(M2_z02 - 1.0)))

    aM = aM0 * S_FULL
    aB = aB0 * S_FULL
    daB = aB0 * DS_FULL
    aK = aK0 * S_FULL

    # Exact BS14 (matching impossibility_dhost_cpl.py with b1=0, aH=0, aB_LN=0.5*aB)
    aB_LN = 0.5 * aB
    daB_LN = 0.5 * daB
    Delta_B = 1.0 + aB_LN
    D_full = aK + 1.5 * aB * aB
    csN2_vac = -Delta_B * Delta_B + Delta_B * (1.0 + aM - EH_FULL) - daB_LN
    csN2_full = 2.0 * csN2_vac - 3.0 * OM_Z_FULL - 4.0 * OR_Z_FULL

    D_z02 = D_full[MASK_Z02]
    csN2_z02 = csN2_full[MASK_Z02]
    D_min_z02 = float(np.min(D_z02))
    D_min_full = float(np.min(D_full))
    D_over_s_min_z02 = float(np.min(D_z02 / S_FULL[MASK_Z02]))
    D_over_s_min_full = float(np.min(D_full / S_FULL))
    csN2_min_z02 = float(np.min(csN2_z02))
    csN2_min_full = float(np.min(csN2_full))

    if D_min_z02 <= 1e-12:
        return {
            "ok": False,
            "fail": "ghost_D_le_0",
            "D_min_z02": D_min_z02,
            "D_min_full": D_min_full,
            "csN2_min_z02": csN2_min_z02,
            "max_M2_dev_z02": max_M2_dev_z02,
        }

    cs2_z02 = csN2_z02 / D_z02
    cs2_min_z02 = float(np.min(cs2_z02))
    cs2_max_z02 = float(np.max(cs2_z02))

    if csN2_min_z02 <= 0.0:
        return {
            "ok": False,
            "fail": "gradient_csN2_le_0",
            "D_min_z02": D_min_z02,
            "D_min_full": D_min_full,
            "csN2_min_z02": csN2_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "max_M2_dev_z02": max_M2_dev_z02,
        }

    stab_z02 = (D_min_z02 > 0.0) and (cs2_min_z02 > 0.0) and (cs2_max_z02 <= 1.0)
    cond_M2 = max_M2_dev_z02 <= 0.10

    full_stable = False
    cs2_min_full = float("nan")
    cs2_max_full = float("nan")
    if D_min_full > 0.0 and csN2_min_full > 0.0:
        cs2_full = csN2_full / D_full
        cs2_min_full = float(np.min(cs2_full))
        cs2_max_full = float(np.max(cs2_full))
        full_stable = (cs2_min_full > 0.0) and (cs2_max_full <= 1.0)

    # For fast 2D screening, compute growth only when csN2_min_full > 0 or z02 is valid
    if not np.all(np.isfinite(csN2_full)) or csN2_min_full <= 0.0:
        return {
            "ok": False,
            "fail": "gradient_early_N_m3_0",
            "stab_z02": stab_z02,
            "cond_M2": cond_M2,
            "D_min_z02": D_min_z02,
            "D_min_full": D_min_full,
            "csN2_min_z02": csN2_min_z02,
            "csN2_min_full": csN2_min_full,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "max_M2_dev_z02": max_M2_dev_z02,
        }

    mu_full = (1.0 + 2.0 * (aM + 0.5 * aB) ** 2 / csN2_full) / M2_full
    Sig_full = (1.0 + (aM + 0.5 * aB) * (aM + aB) / csN2_full) / M2_full

    if not (np.all(np.isfinite(mu_full)) and np.all(np.isfinite(Sig_full))):
        return {"ok": False, "fail": "mu_or_sigma_nonfinite", "max_M2_dev_z02": max_M2_dev_z02}

    # Solve linear growth equation on NS_FULL
    def rhs(N: float, y: list[float]) -> list[float]:
        eh = float(np.interp(N, NS_FULL, EH_FULL))
        om_z = float(np.interp(N, NS_FULL, OM_Z_FULL))
        mu = float(np.interp(N, NS_FULL, mu_full))
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * om_z * mu * y[0]]

    rtol = 1e-9 if full_diagnostics else 1e-6
    atol = 1e-11 if full_diagnostics else 1e-8
    sol = solve_ivp(rhs, (N_INI, 0.0), [math.exp(N_INI), math.exp(N_INI)], t_eval=NS_FULL, rtol=rtol, atol=atol)
    if not sol.success or sol.y.shape[1] != len(NS_FULL):
        return {"ok": False, "fail": "ode_failed", "max_M2_dev_z02": max_M2_dev_z02}

    Dg = sol.y[0]
    dDg = sol.y[1]
    if np.any(Dg <= 0.0) or not np.all(np.isfinite(Dg)):
        return {"ok": False, "fail": "growth_nonpos", "max_M2_dev_z02": max_M2_dev_z02}

    fg = dDg / Dg
    d0 = float(Dg[-1])
    scale = SIG8_LCDM / d0

    fs8_pred = np.interp(EBOSS_N, NS_FULL, dDg) * scale
    chi2_fs8 = float(np.sum(((fs8_pred - EBOSS_OBS) / EBOSS_SIG) ** 2))

    # Compute exact I_ISW = d ln(Sigma * D_g / a) / dN via gradient on log(Sig * Dg / a)
    ln_pot = np.log(np.maximum(1e-30, Sig_full * Dg / A_FULL))
    I_isw = np.gradient(ln_pot, NS_FULL, edge_order=2)
    I_z02 = I_isw[MASK_Z02]
    isw_max_z02 = float(np.max(I_z02))
    isw_min_z02 = float(np.min(I_z02))
    isw_z0 = float(I_isw[-1])

    cond_isw = isw_max_z02 < 0.0
    cond_fs8 = chi2_fs8 < 10.0
    passes_all_z02 = bool(stab_z02 and cond_M2 and cond_fs8 and cond_isw)
    passes_all_full = bool(passes_all_z02 and full_stable)

    out = {
        "ok": True,
        "aM0": float(aM0),
        "aB0": float(aB0),
        "aK0": float(aK0),
        "stab_z02": bool(stab_z02),
        "full_stable_N_m3_0": bool(full_stable),
        "cond_M2": bool(cond_M2),
        "cond_fs8": bool(cond_fs8),
        "cond_isw": bool(cond_isw),
        "passes_all_z02": passes_all_z02,
        "passes_all_full": passes_all_full,
        "D_min_z02": D_min_z02,
        "D_min_full": D_min_full,
        "D_over_s_min_z02": D_over_s_min_z02,
        "D_over_s_min_full": D_over_s_min_full,
        "csN2_min_z02": csN2_min_z02,
        "csN2_min_full": csN2_min_full,
        "cs2_min_z02": cs2_min_z02,
        "cs2_max_z02": cs2_max_z02,
        "cs2_min_full": cs2_min_full,
        "cs2_max_full": cs2_max_full,
        "max_M2_dev_z02": max_M2_dev_z02,
        "M2_z2": float(M2_full[np.argmin(np.abs(Z_FULL - 2.0))]),
        "mu_z0": float(mu_full[-1]),
        "Sigma_z0": float(Sig_full[-1]),
        "chi2_fs8": chi2_fs8,
        "isw_z0": isw_z0,
        "isw_min_z02": isw_min_z02,
        "isw_max_z02": isw_max_z02,
    }

    if full_diagnostics:
        isw_by_z = {}
        A_isw_by_z = {}
        for z, n in zip(Z_ISW_PTS, N_ISW_PTS):
            key = f"{z:.1f}"
            val = float(np.interp(n, NS_FULL, I_isw))
            isw_by_z[key] = val
            A_isw_by_z[key] = val / lcdm_isw_by_z[key]
        out["isw_by_z"] = isw_by_z
        out["A_isw_rel_LCDM"] = A_isw_by_z
        out["mu_range_z02"] = [float(np.min(mu_full[MASK_Z02])), float(np.max(mu_full[MASK_Z02]))]
        out["Sigma_range_z02"] = [float(np.min(Sig_full[MASK_Z02])), float(np.max(Sig_full[MASK_Z02]))]

    return out


# ------------------------------------------------------------------ Distance likelihood (DESI DR2 + CHW2019)
def E_cpl_scalar(z: float, om_m: float, w0: float, wa: float, om_r: float) -> float:
    om_de = 1.0 - om_m - om_r
    a = 1.0 / (1.0 + z)
    expo = -3.0 * (1.0 + w0 + wa) * math.log(a) - 3.0 * wa * (1.0 - a)
    fde = 0.0 if expo < -700.0 else math.exp(min(expo, 700.0))
    return math.sqrt(max(1e-12, om_r * (1.0 + z) ** 4 + om_m * (1.0 + z) ** 3 + om_de * fde))


def chi2_bg_desi_chw(h: float, om_m: float, w0: float, wa: float) -> dict:
    om_r = OMR_H2 / (h * h)
    omm_h2 = om_m * h * h
    rd = 147.09 * (OMB_H2 / 0.02237) ** (-0.13) * (omm_h2 / 0.1430) ** (-0.25)
    rs_star = 144.43 * (OMB_H2 / 0.02237) ** (-0.13) * (omm_h2 / 0.1430) ** (-0.25)
    dh0 = C_KM_S / (100.0 * h)

    chi2_desi = 0.0
    for z, kind, obs, err in DESI_DATA:
        Ez = E_cpl_scalar(z, om_m, w0, wa, om_r)
        DH = dh0 / Ez
        if kind == "DH":
            pred = DH / rd
        else:
            DM = dh0 * quad(lambda zp: 1.0 / E_cpl_scalar(zp, om_m, w0, wa, om_r), 0.0, z, epsrel=1e-7)[0]
            if kind == "DM":
                pred = DM / rd
            else:
                pred = (z * DM * DM * DH) ** (1.0 / 3.0) / rd
        chi2_desi += ((pred - obs) / err) ** 2

    zstar = 1089.9
    DM_star = dh0 * quad(lambda zp: 1.0 / E_cpl_scalar(zp, om_m, w0, wa, om_r), 0.0, zstar, epsrel=1e-7)[0]
    R = math.sqrt(om_m) * (DM_star / dh0)
    lA = math.pi * DM_star / rs_star
    diff = np.array([R - CHW_MEAN[0], lA - CHW_MEAN[1], OMB_H2 - CHW_MEAN[2]])
    chi2_chw = float(diff @ CHW_INV @ diff)
    return {
        "h": float(h),
        "om_m": float(om_m),
        "w0": float(w0),
        "wa": float(wa),
        "rd_Mpc": float(rd),
        "R_cmb": float(R),
        "lA_cmb": float(lA),
        "chi2_desi_13": float(chi2_desi),
        "chi2_chw_3": float(chi2_chw),
        "chi2_bg_tot_16": float(chi2_desi + chi2_chw),
    }


def main() -> None:
    t0 = time.time()
    print("=== IDCE v106 ISW Band Robustness & Observational-Safety Audit ===")

    lcdm_3007 = compute_lcdm_reference(OM0, ORAD0)
    lcdm_3153 = compute_lcdm_reference(0.3153, ORAD0)
    print(f"ΛCDM (Ω_m=0.3007): chi2_fs8={lcdm_3007['chi2_fs8']:.4f}, I_ISW(0)={lcdm_3007['isw_z0']:.4f}")

    # Load old KGB n_G=2 reference from existing JSONs
    fisher = json.loads(FISHER_JSON.read_text(encoding="utf-8"))
    thm6 = json.loads(THM6_JSON.read_text(encoding="utf-8"))
    old_kgb = {
        "label": "Old KGB n_G=2 (c2=-1, c4=0, g3=0.04, lam=-1, alpha=0)",
        "h_opt": fisher["fiducial_kgb_nG2"]["h_opt"],
        "om_opt": fisher["fiducial_kgb_nG2"]["om_opt"],
        "alpha_M0": 0.0,
        "alpha_T": 0.0,
        "chi2_fs8_eboss6": thm6["nG2_linear_perturbations_W3"]["chi2_fs8_6pts_kgb"],
        "chi2_bg_old_P10": fisher["fiducial_kgb_nG2"]["chi2_bg_obs"],
        "mu_z0": thm6["nG2_linear_perturbations_W3"]["mu_z0"],
        "Sigma_z0": thm6["nG2_linear_perturbations_W3"]["mu_z0"],
        "isw_z0": fisher["fiducial_kgb_nG2"]["isw_dlnPot_dN"]["0.0"],
        "isw_by_z": fisher["fiducial_kgb_nG2"]["isw_dlnPot_dN"],
        "A_isw_rel_LCDM": fisher["fiducial_kgb_nG2"]["A_ISW_rel_LCDM"],
        "M2_z1100": 1.0,
        "sign_status": "WRONG SIGN (I_ISW > 0 on all z in [0, 2]; A_ISW < 0)",
    }

    # Early-time integrals int_0^{-ln(1+z)} [Omega_DE / Omega_DE0] dN on DESI Dovekie CPL
    int_s_z2 = compute_early_time_int_s(2.0)
    int_s_z1100 = compute_early_time_int_s(1100.0)
    int_s_z1e9 = compute_early_time_int_s(1.0e9)
    print(f"Early-time integrals (DESI Dovekie CPL): I(z=2)={int_s_z2:.6f}, I(z=1100)={int_s_z1100:.6f}, I(z=1e9)={int_s_z1e9:.6f}")

    # 1. 2D grid scan across (α_M0, α_B0) for α_K0 in {0.5, 0.811, 1.5, 3.0}
    aM_vals = np.linspace(0.0, 0.14, 29)     # step 0.005
    aB_vals = np.linspace(-0.48, 0.04, 53)   # step 0.010
    aK_list = [0.5, 0.811, 1.5, 3.0]
    slice_results = {}
    all_survivors = []

    for aK0 in aK_list:
        key = f"{aK0:.3f}".rstrip("0").rstrip(".")
        n_tot = len(aM_vals) * len(aB_vals)
        n_stab_z02 = 0
        n_stab_M2 = 0
        n_stab_M2_isw = 0
        n_pass_z02 = 0
        n_pass_full = 0
        pass_pts = []

        for aM0 in aM_vals:
            for aB0 in aB_vals:
                r = eval_luminal_point(float(aM0), float(aB0), float(aK0), lcdm_3007["isw_by_z"], full_diagnostics=False)
                if r.get("ok"):
                    if r["stab_z02"]:
                        n_stab_z02 += 1
                        if r["cond_M2"]:
                            n_stab_M2 += 1
                            if r["cond_isw"]:
                                n_stab_M2_isw += 1
                    if r["passes_all_z02"]:
                        n_pass_z02 += 1
                        if r["passes_all_full"]:
                            n_pass_full += 1
                        pass_pts.append(r)
                        all_survivors.append(r)

        if pass_pts:
            aM_surv = [p["aM0"] for p in pass_pts]
            aB_surv = [p["aB0"] for p in pass_pts]
            # Pick best ghost-margin point (max D_min_z02), best isw-margin point (min isw_max_z02), and best chi2_fs8 point
            best_chi2 = min(pass_pts, key=lambda p: p["chi2_fs8"])
            best_isw = min(pass_pts, key=lambda p: p["isw_max_z02"])
            best_D = max(pass_pts, key=lambda p: p["D_min_z02"])
            # Evaluate center point with full diagnostics
            aM_c = float(np.median(aM_surv))
            aB_c = float(np.median(aB_surv))
            center_diag = eval_luminal_point(aM_c, aB_c, float(aK0), lcdm_3007["isw_by_z"], full_diagnostics=True)
            best_chi2_diag = eval_luminal_point(best_chi2["aM0"], best_chi2["aB0"], float(aK0), lcdm_3007["isw_by_z"], full_diagnostics=True)
            best_isw_diag = eval_luminal_point(best_isw["aM0"], best_isw["aB0"], float(aK0), lcdm_3007["isw_by_z"], full_diagnostics=True)

            # Attach early-time M_*^2(z=1100) and M_*^2(z=1e9)
            for d in (center_diag, best_chi2_diag, best_isw_diag):
                if d.get("ok"):
                    d["M2_z1100"] = float(math.exp(d["aM0"] * int_s_z1100))
                    d["abs_M2_z1100_minus_1"] = float(abs(d["M2_z1100"] - 1.0))
                    d["M2_z1e9"] = float(math.exp(d["aM0"] * int_s_z1e9))

            bbox = {
                "aM0_min": float(min(aM_surv)),
                "aM0_max": float(max(aM_surv)),
                "aM0_width": float(max(aM_surv) - min(aM_surv)),
                "aB0_min": float(min(aB_surv)),
                "aB0_max": float(max(aB_surv)),
                "aB0_width": float(max(aB_surv) - min(aB_surv)),
                "M2_z1100_range": [
                    float(math.exp(max(aM_surv) * int_s_z1100)),
                    float(math.exp(min(aM_surv) * int_s_z1100)),
                ],
                "D_min_z02_range": [float(min(p["D_min_z02"] for p in pass_pts)), float(max(p["D_min_z02"] for p in pass_pts))],
                "D_min_full_range": [float(min(p["D_min_full"] for p in pass_pts)), float(max(p["D_min_full"] for p in pass_pts))],
                "D_over_s_min_z02_range": [float(min(p["D_over_s_min_z02"] for p in pass_pts)), float(max(p["D_over_s_min_z02"] for p in pass_pts))],
                "cs2_min_z02_range": [float(min(p["cs2_min_z02"] for p in pass_pts)), float(max(p["cs2_min_z02"] for p in pass_pts))],
                "cs2_max_z02_range": [float(min(p["cs2_max_z02"] for p in pass_pts)), float(max(p["cs2_max_z02"] for p in pass_pts))],
                "chi2_fs8_range": [float(min(p["chi2_fs8"] for p in pass_pts)), float(max(p["chi2_fs8"] for p in pass_pts))],
                "isw_max_z02_range": [float(min(p["isw_max_z02"] for p in pass_pts)), float(max(p["isw_max_z02"] for p in pass_pts))],
            }
        else:
            bbox = None
            center_diag = None
            best_chi2_diag = None
            best_isw_diag = None

        slice_results[key] = {
            "aK0": float(aK0),
            "n_grid_total": int(n_tot),
            "n_stab_z02": int(n_stab_z02),
            "n_stab_M2": int(n_stab_M2),
            "n_stab_M2_isw": int(n_stab_M2_isw),
            "n_pass_all_z02": int(n_pass_z02),
            "n_pass_all_full": int(n_pass_full),
            "pass_area_pct": float(100.0 * n_pass_z02 / n_tot),
            "bbox": bbox,
            "center_median": center_diag,
            "best_chi2_fs8": best_chi2_diag,
            "best_isw_margin": best_isw_diag,
            "surviving_coords": [[p["aM0"], p["aB0"]] for p in pass_pts],
        }
        print(
            f"α_K0={aK0:5.3f} | pass z∈[0,2]: {n_pass_z02:3d}/{n_tot} ({100*n_pass_z02/n_tot:5.2f}%) "
            f"| full: {n_pass_full:3d} | bbox: "
            + (f"α_M0∈[{bbox['aM0_min']:.3f},{bbox['aM0_max']:.3f}], α_B0∈[{bbox['aB0_min']:.3f},{bbox['aB0_max']:.3f}]" if bbox else "EMPTY")
        )

    # 2. Exact Crisostomi-safe witness from impossibility_dhost_cpl.py (β_1 = 0 exact limit)
    witness_exact = eval_luminal_point(0.02997, -0.24387, 0.81136, lcdm_3007["isw_by_z"], full_diagnostics=True)
    witness_exact["M2_z1100"] = float(math.exp(witness_exact["aM0"] * int_s_z1100))
    witness_exact["abs_M2_z1100_minus_1"] = float(abs(witness_exact["M2_z1100"] - 1.0))
    witness_exact["M2_z1e9"] = float(math.exp(witness_exact["aM0"] * int_s_z1e9))

    # 3. Monte Carlo ±10% and ±20% non-fine-tuning check around the best robust interior center (α_K0 = 1.5 median)
    mc_results = {}
    rng = np.random.default_rng(20261230)
    for label, aK0_ref in [("aK_0.811_witness", 0.81136), ("aK_1.5_center", 1.5), ("aK_3.0_center", 3.0)]:
        if label == "aK_0.811_witness":
            aM_ref, aB_ref = 0.02997, -0.24387
        else:
            skey = "1.5" if label == "aK_1.5_center" else "3"
            aM_ref = slice_results[skey]["center_median"]["aM0"]
            aB_ref = slice_results[skey]["center_median"]["aB0"]
        mc_entry = {"center": {"aM0": aM_ref, "aB0": aB_ref, "aK0": aK0_ref}}
        for frac in (0.10, 0.20):
            n_mc = 400
            aM_s = aM_ref * rng.uniform(1.0 - frac, 1.0 + frac, n_mc)
            aB_s = aB_ref * rng.uniform(1.0 - frac, 1.0 + frac, n_mc)
            aK_s = aK0_ref * rng.uniform(1.0 - frac, 1.0 + frac, n_mc)
            ok_cnt = 0
            full_cnt = 0
            for am, ab, ak in zip(aM_s, aB_s, aK_s):
                rr = eval_luminal_point(float(am), float(ab), float(ak), lcdm_3007["isw_by_z"], full_diagnostics=False)
                if rr.get("ok") and rr["passes_all_z02"]:
                    ok_cnt += 1
                    if rr["passes_all_full"]:
                        full_cnt += 1
            mc_entry[f"pm_{int(frac*100)}pct"] = {
                "n_samples": n_mc,
                "n_pass_z02": ok_cnt,
                "frac_pass_z02": float(ok_cnt / n_mc),
                "n_pass_full": full_cnt,
                "frac_pass_full": float(full_cnt / n_mc),
            }
        mc_results[label] = mc_entry
        print(
            f"MC {label}: ±10% pass={100*mc_entry['pm_10pct']['frac_pass_z02']:.1f}%, "
            f"±20% pass={100*mc_entry['pm_20pct']['frac_pass_z02']:.1f}%"
        )

    # 4. Honest DESI DR2 Table IV + Planck CHW2019 distance compatibility
    bg_lcdm_planck = chi2_bg_desi_chw(0.6736, 0.3153, -1.0, 0.0)
    bg_lcdm_3007 = chi2_bg_desi_chw(0.6859, 0.3007, -1.0, 0.0)
    opt_lcdm = minimize(lambda x: chi2_bg_desi_chw(x[0], x[1], -1.0, 0.0)["chi2_bg_tot_16"], [0.68, 0.305], bounds=[(0.62, 0.74), (0.25, 0.36)])
    bg_lcdm_opt = chi2_bg_desi_chw(float(opt_lcdm.x[0]), float(opt_lcdm.x[1]), -1.0, 0.0)

    # Fixed DESI Dovekie CPL (w0=-0.803, wa=-0.720) with Ω_m0=0.3007 (optimize h) and with free (h, Ω_m0)
    opt_dov_h = minimize(lambda x: chi2_bg_desi_chw(x[0], OM0, W0, WA)["chi2_bg_tot_16"], [0.678], bounds=[(0.60, 0.75)])
    bg_dov_om3007 = chi2_bg_desi_chw(float(opt_dov_h.x[0]), OM0, W0, WA)
    opt_dov_hom = minimize(lambda x: chi2_bg_desi_chw(x[0], x[1], W0, WA)["chi2_bg_tot_16"], [0.67, 0.31], bounds=[(0.60, 0.75), (0.25, 0.38)])
    bg_dov_free_hom = chi2_bg_desi_chw(float(opt_dov_hom.x[0]), float(opt_dov_hom.x[1]), W0, WA)

    # Option B MCMC best-fit check (loaded from results_option_b_mcmc.json)
    mcmc_data = json.loads(MCMC_JSON.read_text(encoding="utf-8"))
    bf = mcmc_data["best_fit"]["params"]
    bg_mcmc_bf = chi2_bg_desi_chw(bf["h"], bf["om_m"], bf["w0"], bf["wa"])
    int_s_mcmc_1100 = compute_early_time_int_s(1100.0, om0=bf["om_m"], orad0=OMR_H2 / (bf["h"] ** 2), w0=bf["w0"], wa=bf["wa"])
    mcmc_M2_z1100 = float(math.exp(bf["aM0"] * int_s_mcmc_1100))

    print(
        f"DESI DR2 + CHW2019 (N=16): ΛCDM(Planck)={bg_lcdm_planck['chi2_bg_tot_16']:.2f}, "
        f"ΛCDM(opt)={bg_lcdm_opt['chi2_bg_tot_16']:.2f} (h={bg_lcdm_opt['h']:.4f}, Ωm={bg_lcdm_opt['om_m']:.4f}), "
        f"Dovekie(Ωm=0.3007)={bg_dov_om3007['chi2_bg_tot_16']:.2f}, "
        f"Dovekie(free h,Ωm)={bg_dov_free_hom['chi2_bg_tot_16']:.2f} (h={bg_dov_free_hom['h']:.4f}, Ωm={bg_dov_free_hom['om_m']:.4f}), "
        f"MCMC_bf={bg_mcmc_bf['chi2_bg_tot_16']:.2f}"
    )

    elapsed = time.time() - t0
    out = {
        "meta": {
            "script": str(Path(__file__).resolve()),
            "target_background": {"name": "DESI_Dovekie_CPL", "w0": W0, "wa": WA, "om0": OM0, "orad0": ORAD0},
            "constraints": {
                "stability": "D > 0 and 0 < c_s^2 <= 1 on z in [0, 2] (also checked full N in [-3, 0])",
                "planck_mass": "|M_*^2(z) - 1| <= 0.10 on z in [0, 2]",
                "growth_rate": "chi2_fs8 < 10.0 on 6 SDSS/eBOSS DR16 points (vs ΛCDM 6.20)",
                "isw_sign": "I_ISW = d ln(Sigma * D_g / a) / dN < 0 on all z in [0, 2]",
            },
            "grid": {
                "aM0_range": [float(aM_vals[0]), float(aM_vals[-1]), len(aM_vals)],
                "aB0_range": [float(aB_vals[0]), float(aB_vals[-1]), len(aB_vals)],
                "aK0_slices": aK_list,
            },
            "early_time_int_s": {
                "z_2": int_s_z2,
                "z_1100": int_s_z1100,
                "z_1e9": int_s_z1e9,
            },
            "elapsed_sec": round(elapsed, 2),
        },
        "lcdm_reference_3007": lcdm_3007,
        "lcdm_reference_3153": lcdm_3153,
        "old_kgb_nG2_reference": old_kgb,
        "alpha_K_slices": slice_results,
        "crisostomi_safe_witness_exact": witness_exact,
        "monte_carlo_robustness": mc_results,
        "distance_compatibility_DESI_DR2_CHW2019": {
            "lcdm_planck2018_fixed": bg_lcdm_planck,
            "lcdm_om3007_fixed": bg_lcdm_3007,
            "lcdm_bestfit_h_om": bg_lcdm_opt,
            "dovekie_cpl_om3007_opt_h": bg_dov_om3007,
            "dovekie_cpl_free_h_om": bg_dov_free_hom,
            "option_b_mcmc_bestfit": {
                **bg_mcmc_bf,
                "aM0": bf["aM0"],
                "aB0": bf["aB0"],
                "aK0": bf["aK0"],
                "M2_z1100": mcmc_M2_z1100,
                "chi2_fs8_mcmc_def": mcmc_data["best_fit"]["metrics"]["chi2_fs8"],
                "I_z0": mcmc_data["best_fit"]["metrics"]["I_z0"],
                "I_max_z2": mcmc_data["best_fit"]["metrics"]["I_max_z2"],
            },
        },
        "summary": {
            "total_grid_points": int(len(aM_vals) * len(aB_vals) * len(aK_list)),
            "total_pass_all_z02": len(all_survivors),
            "total_pass_all_full": sum(1 for p in all_survivors if p["passes_all_full"]),
            "overall_aM0_range": [float(min(p["aM0"] for p in all_survivors)), float(max(p["aM0"] for p in all_survivors))] if all_survivors else None,
            "overall_aB0_range": [float(min(p["aB0"] for p in all_survivors)), float(max(p["aB0"] for p in all_survivors))] if all_survivors else None,
        },
    }

    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {OUT_JSON} in {elapsed:.2f}s")


if __name__ == "__main__":
    main()
