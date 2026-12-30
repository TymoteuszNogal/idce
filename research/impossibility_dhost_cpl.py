# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""IDCE v106 — Red-Team Impossibility / Escape Audit for GW170817 + Creminelli-2018-safe
DHOST Type Ia + running Planck mass on steep DESI Dovekie CPL (w0 = -0.803, wa = -0.720).

Matches exact conventions of `isw_dhost_search.py`:
  - Bellini & Sawicki (2014): alpha_B^BS = -b, alpha_M = d ln M^2 / dN, alpha_T = c_T^2 - 1 = 0
  - Langlois et al. (2017): alpha_B^LN = +alpha_B^BS / 2
  - Creminelli et al. (2018) GW-decay-safe: alpha_H = -2 * beta_1  (|alpha_H + 2 beta_1| = 0)
  - Cosmology: om0 = 0.3007, orad0 = 9.0e-5, sig8_0_LCDM = 0.811
  - SDSS/eBOSS DR16 consensus f*sigma_8 (6 points)

Simultaneous constraints tested on z in [0, 2]:
  1. Steep DESI Dovekie CPL background: w0 = -0.803, wa = -0.720 (smooth crossing at z_cross ~ 0.377)
  2. No ghost & subluminal gradient stability: D > 0 and 0 < c_s^2 <= 1
  3. Planck mass bound (BBN/CMB/LLR): |M_*^2(z) - 1| <= 0.10 across z in [0, 2]
  4. Growth-rate fit: chi2_fs8 < 10.0 (vs LCDM 6.20)
  5. Negative ISW slope (positive g-ISW cross-correlation): I_ISW = d ln(Sigma * D_g / a) / dN < 0 on all z in [0, 2]

Also checks whether any candidate passing on z in [0, 2] survives on the full integration range N in [-3, 0].

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_impossibility_dhost_cpl.json

Run:
    uv run O:\\IDCE-v106-monograph\\research\\impossibility_dhost_cpl.py
"""

from __future__ import annotations

import json
import sys
import time
from math import exp, log
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import minimize
from scipy.stats import qmc

sys.stdout.reconfigure(encoding="utf-8")

RESEARCH = Path(__file__).resolve().parent
OUT_JSON = RESEARCH / "results_impossibility_dhost_cpl.json"

# Exact cosmology & data matching isw_dhost_search.py
W0 = -0.803
WA = -0.720
OM0 = 0.3007
ORAD0 = 9.0e-5
OL0 = 1.0 - OM0 - ORAD0
SIG8_LCDM = 0.811
N_INI = -3.0
N_GRID = 301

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

# Precompute background on fine grid for ultra-fast screening
NS_FULL = np.linspace(N_INI, 0.0, N_GRID)
Z_FULL = np.exp(-NS_FULL) - 1.0
MASK_Z02 = Z_FULL <= 2.0 + 1e-9

A_FULL = np.exp(NS_FULL)
RM_FULL = OM0 * np.exp(-3.0 * NS_FULL)
RR_FULL = ORAD0 * np.exp(-4.0 * NS_FULL)
RDE_FULL = OL0 * np.exp(-3.0 * (1.0 + W0 + WA) * NS_FULL - 3.0 * WA * (1.0 - A_FULL))
H2_FULL = RM_FULL + RR_FULL + RDE_FULL
W_FULL = W0 + WA * (1.0 - A_FULL)
EH_FULL = 0.5 * (-3.0 * RM_FULL - 4.0 * RR_FULL - 3.0 * (1.0 + W_FULL) * RDE_FULL) / H2_FULL
OM_Z_FULL = RM_FULL / H2_FULL
OR_Z_FULL = RR_FULL / H2_FULL
ODE_Z_FULL = RDE_FULL / H2_FULL

# Exact z_cross on DESI Dovekie CPL
Z_CROSS = None
for _i in range(len(NS_FULL) - 1):
    if Z_FULL[_i] <= 2.0 and (W_FULL[_i] + 1.0) * (W_FULL[_i + 1] + 1.0) <= 0.0 and W_FULL[_i] != W_FULL[_i + 1]:
        _fr = (-1.0 - W_FULL[_i]) / (W_FULL[_i + 1] - W_FULL[_i])
        Z_CROSS = float(exp(-(NS_FULL[_i] + _fr * (NS_FULL[_i + 1] - NS_FULL[_i]))) - 1.0)

# Precompute LCDM reference
def _compute_lcdm_ref() -> dict:
    def rhs(N: float, y: list[float]) -> list[float]:
        h2 = OM0 * exp(-3.0 * N) + ORAD0 * exp(-4.0 * N) + OL0
        eh = -0.5 * (3.0 * OM0 * exp(-3.0 * N) + 4.0 * ORAD0 * exp(-4.0 * N)) / h2
        om_z = OM0 * exp(-3.0 * N) / h2
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * om_z * y[0]]

    sol = solve_ivp(rhs, (N_INI, 0.0), [exp(N_INI), exp(N_INI)], rtol=1e-8, atol=1e-10, dense_output=True)
    d0 = float(sol.sol(0.0)[0])
    scale = SIG8_LCDM / d0
    chi2 = 0.0
    for zz, obs, sig in EBOSS_PTS:
        fs8 = float(sol.sol(-log(1.0 + zz))[1]) * scale
        chi2 += ((fs8 - obs) / sig) ** 2
    isw_z0 = float(sol.sol(0.0)[1] / d0) - 1.0
    return {"d0": d0, "scale": scale, "chi2_fs8": float(chi2), "isw_z0": float(isw_z0)}


LCDM_REF = _compute_lcdm_ref()

# Precompute shape profiles f(N), f'(N), f''(N) for p in {0.5, 1, 2, 3} and constant
def _bg_ode_scalar(N: float) -> float:
    a = exp(N)
    rm = OM0 * exp(-3.0 * N)
    rr = ORAD0 * exp(-4.0 * N)
    rde = OL0 * exp(-3.0 * (1.0 + W0 + WA) * N - 3.0 * WA * (1.0 - a))
    return rde / (rm + rr + rde)


def _precompute_shape(p: float | None) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Returns (fac, dfac, d2fac, int_fac_from_N_to_0) on NS_FULL.
    If p is None, returns constant profile f(N) = 1.
    """
    if p is None:
        fac = np.ones_like(NS_FULL)
        dfac = np.zeros_like(NS_FULL)
        d2fac = np.zeros_like(NS_FULL)
    else:
        eps = 1e-4
        fac = np.empty_like(NS_FULL)
        dfac = np.empty_like(NS_FULL)
        d2fac = np.empty_like(NS_FULL)
        for i, n in enumerate(NS_FULL):
            f0 = (_bg_ode_scalar(float(n)) / OL0) ** p
            fp = (_bg_ode_scalar(float(n) + eps) / OL0) ** p
            fm = (_bg_ode_scalar(float(n) - eps) / OL0) ** p
            fac[i] = f0
            dfac[i] = (fp - fm) / (2.0 * eps)
            d2fac[i] = (fp - 2.0 * f0 + fm) / (eps * eps)

    # Integral int_0^N fac(n) dn (<= 0 for N < 0)
    int_fac = np.zeros_like(NS_FULL)
    for i in range(len(NS_FULL) - 2, -1, -1):
        dN = NS_FULL[i + 1] - NS_FULL[i]
        int_fac[i] = int_fac[i + 1] - 0.5 * (fac[i] + fac[i + 1]) * dN
    return fac, dfac, d2fac, int_fac


SHAPE_KEYS: dict[str, float | None] = {
    "omega_DE^0.5": 0.5,
    "omega_DE^1.0": 1.0,
    "omega_DE^2.0": 2.0,
    "omega_DE^3.0": 3.0,
    "constant": None,
}
SHAPES = {k: _precompute_shape(p) for k, p in SHAPE_KEYS.items()}

# Evaluation grid on z in [0, 2] matching isw_dhost_search.py (41 points)
Z_EVAL_41 = np.linspace(0.0, 2.0, 41)
N_EVAL_41 = -np.log(1.0 + Z_EVAL_41)
# Precompute high-res background at Z_EVAL_41 for derivative check
EPS_N = 1e-4


def fast_eval_candidate(
    shape_name: str,
    aM0: float,
    aB0: float,
    aK0: float,
    b10: float,
    compute_growth: bool = True,
) -> dict:
    """Evaluates a single candidate on the precomputed grid (ultra-fast)."""
    fac, dfac, d2fac, int_fac = SHAPES[shape_name]

    # Check M_*^2(z) bound FIRST (cheapest!)
    lnM2 = aM0 * int_fac
    # On z in [0, 2]
    M2_z02 = np.exp(lnM2[MASK_Z02])
    max_M2_dev = float(np.max(np.abs(M2_z02 - 1.0)))

    aM = aM0 * fac
    aB_BS = aB0 * fac
    daB_BS = aB0 * dfac
    aB_LN = 0.5 * aB_BS
    daB_LN = 0.5 * daB_BS
    aK = aK0 * fac
    b1 = b10 * fac
    db1 = b10 * dfac
    d2b1 = b10 * d2fac
    aH = -2.0 * b1
    daH = -2.0 * db1

    Delta_B = 1.0 + aB_LN - db1
    if np.min(np.abs(Delta_B[MASK_Z02])) < 1e-7:
        return {"ok": False, "fail": "Delta_B_zero", "max_M2_dev": max_M2_dev}

    ddB = daB_LN - d2b1

    # Exact SymPy-verified formulas from isw_dhost_search.py
    D_num = aK + 6.0 * aB_LN**2 - 6.0 * ((3.0 + EH_FULL + aM) * aB_LN * b1 + daB_LN * b1 + aB_LN * db1)
    csN2_vac = (
        -Delta_B**2
        + Delta_B * (1.0 + aH + b1) * (1.0 + aM - EH_FULL)
        + Delta_B * (daH + db1)
        - (1.0 + aH + b1) * ddB
    )
    csN2_BS = 2.0 * csN2_vac - 3.0 * OM_Z_FULL - 4.0 * OR_Z_FULL

    # Stability on z in [0, 2]
    D_z02 = D_num[MASK_Z02]
    csN2_z02 = csN2_BS[MASK_Z02]
    D_min_z02 = float(np.min(D_z02))
    csN2_min_z02 = float(np.min(csN2_z02))

    # Full-range stability diagnostics (N in [-3, 0])
    D_min_full = float(np.min(D_num))
    csN2_min_full = float(np.min(csN2_BS))

    # Safe cs2 calculation on z in [0, 2]
    if D_min_z02 <= 1e-10:
        return {
            "ok": False,
            "fail": "ghost_D_le_0",
            "max_M2_dev": max_M2_dev,
            "D_min_z02": D_min_z02,
            "csN2_min_z02": csN2_min_z02,
            "D_min_full": D_min_full,
            "csN2_min_full": csN2_min_full,
        }

    cs2_z02 = csN2_z02 / D_z02
    cs2_min_z02 = float(np.min(cs2_z02))
    cs2_max_z02 = float(np.max(cs2_z02))

    if csN2_min_z02 <= 0.0:
        return {
            "ok": False,
            "fail": "gradient_csN2_le_0",
            "max_M2_dev": max_M2_dev,
            "D_min_z02": D_min_z02,
            "csN2_min_z02": csN2_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "D_min_full": D_min_full,
            "csN2_min_full": csN2_min_full,
        }

    if not compute_growth:
        return {
            "ok": True,
            "max_M2_dev": max_M2_dev,
            "D_min_z02": D_min_z02,
            "csN2_min_z02": csN2_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
        }

    # Check if full grid is usable for growth ODE; where csN2 <= 0 outside z in [0, 2]
    # (only possible for z > 2), clamp denominator safely? No: record full stability flag!
    full_stable = bool(D_min_full > 1e-10 and csN2_min_full > 0.0 and np.min(np.abs(Delta_B)) >= 1e-7)
    if not full_stable:
        # For z > 2, csN2 may dip <= 0 when we only test z in [0,2] — record as unstable_z_gt_2
        csN2_safe = np.maximum(csN2_BS, 1e-12)
        cs2_full_ok = False
    else:
        csN2_safe = csN2_BS
        cs2_full = csN2_BS / D_num
        cs2_full_ok = bool(np.min(cs2_full) > 0.0 and np.max(cs2_full) <= 1.0)

    M2_full = np.exp(lnM2)
    F_mu = (aB_BS + 2.0 * aM) ** 2 / (2.0 * csN2_safe)
    F_Sig = (aB_BS + 2.0 * aM) * (aB_BS + aM) / (2.0 * csN2_safe)
    one_p_FSig = 1.0 + F_Sig
    if float(np.min(one_p_FSig[MASK_Z02])) <= 0.0:
        return {
            "ok": False,
            "fail": "negative_lensing_potential",
            "max_M2_dev": max_M2_dev,
            "D_min_z02": D_min_z02,
            "csN2_min_z02": csN2_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "min_one_p_FSig_z02": float(np.min(one_p_FSig[MASK_Z02])),
        }

    mu_grid = (1.0 + F_mu) / M2_full
    Sig_grid = one_p_FSig / M2_full

    # Fast linear interpolation inside solve_ivp (NS_FULL is uniform!)
    n0 = float(NS_FULL[0])
    inv_dn = (N_GRID - 1.0) / (0.0 - n0)

    def interp_val(arr: np.ndarray, N: float) -> float:
        x = (N - n0) * inv_dn
        if x <= 0.0:
            return float(arr[0])
        if x >= N_GRID - 1.0:
            return float(arr[-1])
        i = int(x)
        t = x - i
        return float(arr[i] * (1.0 - t) + arr[i + 1] * t)

    def growth_rhs(N: float, y: list[float]) -> list[float]:
        mu = interp_val(mu_grid, N)
        eh = interp_val(EH_FULL, N)
        om_z = interp_val(OM_Z_FULL, N)
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * om_z * mu * y[0]]

    # Cap pathological mu before ODE blow-up
    if float(np.max(np.abs(mu_grid))) > 500.0:
        return {
            "ok": False,
            "fail": "mu_blowup",
            "max_M2_dev": max_M2_dev,
            "D_min_z02": D_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "mu_max": float(np.max(mu_grid)),
        }

    sol = solve_ivp(
        growth_rhs,
        (N_INI, 0.0),
        [exp(N_INI), exp(N_INI)],
        rtol=1e-6,
        atol=1e-8,
        dense_output=True,
    )
    if not sol.success:
        return {"ok": False, "fail": "growth_ode_fail", "max_M2_dev": max_M2_dev}

    # Chi2 f*sigma8
    chi2_fs8 = 0.0
    for n_e, obs, sig in zip(EBOSS_N, EBOSS_OBS, EBOSS_SIG):
        fs8 = float(sol.sol(float(n_e))[1]) * LCDM_REF["scale"]
        chi2_fs8 += ((fs8 - obs) / sig) ** 2

    # ISW slope I_ISW = d ln(Sigma * D_g / a) / dN on z in [0, 2]
    isw_slopes = np.empty_like(Z_EVAL_41)
    for k, Nz in enumerate(N_EVAL_41):
        N_hi = min(0.0, float(Nz) + EPS_N)
        N_lo = max(N_INI, float(Nz) - EPS_N)
        Sp = interp_val(Sig_grid, N_hi)
        Sm = interp_val(Sig_grid, N_lo)
        Dp = float(sol.sol(N_hi)[0])
        Dm = float(sol.sol(N_lo)[0])
        pot_p = Sp * Dp * exp(-N_hi)
        pot_m = Sm * Dm * exp(-N_lo)
        if pot_p <= 0.0 or pot_m <= 0.0:
            return {"ok": False, "fail": "negative_lensing_potential", "max_M2_dev": max_M2_dev}
        isw_slopes[k] = (log(pot_p) - log(pot_m)) / (N_hi - N_lo)

    isw_min = float(np.min(isw_slopes))
    isw_max = float(np.max(isw_slopes))
    isw_z0 = float(isw_slopes[0])
    isw_neg_frac = float(np.mean(isw_slopes < 0.0))

    # Also evaluate exact continuous-ODE check for any candidate that passes OR is close
    cond_stab_z02 = bool(D_min_z02 > 0.0 and 0.0 < cs2_min_z02 and cs2_max_z02 <= 1.0)
    cond_M2 = bool(max_M2_dev <= 0.10)
    cond_fs8 = bool(chi2_fs8 < 10.0)
    cond_isw = bool(isw_max < 0.0)
    passes_all_z02 = bool(cond_stab_z02 and cond_M2 and cond_fs8 and cond_isw)
    passes_all_full = bool(passes_all_z02 and full_stable and cs2_full_ok)

    # Normalized violation score (0.0 iff ALL 5 conditions pass!)
    v_M2 = max(0.0, max_M2_dev - 0.10) / 0.10
    v_cs2_hi = max(0.0, cs2_max_z02 - 1.0)
    v_fs8 = max(0.0, chi2_fs8 - 10.0) / 10.0
    v_isw = max(0.0, isw_max) / 0.5
    score = v_M2 + v_cs2_hi + v_fs8 + v_isw

    return {
        "ok": True,
        "shape": shape_name,
        "aM0": float(aM0),
        "aB0": float(aB0),
        "aK0": float(aK0),
        "b10": float(b10),
        "aH0": float(-2.0 * b10),
        "abs_aH_p_2b1": 0.0,
        "max_M2_dev_z02": max_M2_dev,
        "M2_z2": float(np.exp(aM0 * np.interp(-log(3.0), NS_FULL, int_fac))),
        "D_min_z02": D_min_z02,
        "csN2_min_z02": csN2_min_z02,
        "cs2_min_z02": cs2_min_z02,
        "cs2_max_z02": cs2_max_z02,
        "mu_z0": float(mu_grid[-1]),
        "mu_range_z02": [float(np.min(mu_grid[MASK_Z02])), float(np.max(mu_grid[MASK_Z02]))],
        "Sigma_z0": float(Sig_grid[-1]),
        "Sigma_range_z02": [float(np.min(Sig_grid[MASK_Z02])), float(np.max(Sig_grid[MASK_Z02]))],
        "chi2_fs8": float(chi2_fs8),
        "isw_z0": isw_z0,
        "isw_min_z02": isw_min,
        "isw_max_z02": isw_max,
        "isw_neg_frac_z02": isw_neg_frac,
        "cond_stab_z02": cond_stab_z02,
        "cond_M2": cond_M2,
        "cond_fs8": cond_fs8,
        "cond_isw": cond_isw,
        "passes_all_z02": passes_all_z02,
        "full_stable_N_m3_0": full_stable,
        "cs2_full_ok_N_m3_0": cs2_full_ok,
        "passes_all_full": passes_all_full,
        "violation_score": float(score),
    }


def high_precision_verify(cand: dict) -> dict:
    """Re-verifies a surviving or best candidate directly against isw_dhost_search.py's
    exact scalar-ODE evaluator (no grid interpolation), generalized to omega_DE^p.
    """
    p = SHAPE_KEYS[cand["shape"]]
    aM0, aB0, aK0, b10 = cand["aM0"], cand["aB0"], cand["aK0"], cand["b10"]

    def bg_at(N: float):
        a = exp(N)
        rm = OM0 * exp(-3.0 * N)
        rr = ORAD0 * exp(-4.0 * N)
        rde = OL0 * exp(-3.0 * (1.0 + W0 + WA) * N - 3.0 * WA * (1.0 - a))
        H2 = rm + rr + rde
        w_de = W0 + WA * (1.0 - a)
        eH = 0.5 * (-3.0 * rm - 4.0 * rr - 3.0 * (1.0 + w_de) * rde) / H2
        return H2, eH, rm / H2, rr / H2, rde / H2, w_de

    def shape_at(N: float) -> tuple[float, float, float]:
        if p is None:
            return 1.0, 0.0, 0.0
        eps = 1e-4
        f0 = (bg_at(N)[4] / OL0) ** p
        fp = (bg_at(N + eps)[4] / OL0) ** p
        fm = (bg_at(N - eps)[4] / OL0) ** p
        return f0, (fp - fm) / (2.0 * eps), (fp - 2.0 * f0 + fm) / (eps * eps)

    # Precompute M^2(N) on fine 601-point grid
    Ns = np.linspace(N_INI, 0.0, 601)
    aMs = np.array([aM0 * shape_at(float(n))[0] for n in Ns])
    lnM2 = np.zeros_like(Ns)
    for i in range(len(Ns) - 2, -1, -1):
        dN = Ns[i + 1] - Ns[i]
        lnM2[i] = lnM2[i + 1] - 0.5 * (aMs[i] + aMs[i + 1]) * dN
    M2_norm = np.exp(lnM2)

    def eft_at(N: float) -> dict:
        H2, eH, Om_z, Or_z, Ode_z, w_de = bg_at(N)
        fac, dfac, d2fac = shape_at(N)
        aM = aM0 * fac
        aB_BS = aB0 * fac
        daB_BS = aB0 * dfac
        aB_LN = 0.5 * aB_BS
        daB_LN = 0.5 * daB_BS
        aK = aK0 * fac
        b1 = b10 * fac
        db1 = b10 * dfac
        d2b1 = b10 * d2fac
        aH = -2.0 * b1
        daH = -2.0 * db1
        Delta_B = 1.0 + aB_LN - db1
        ddB = daB_LN - d2b1
        D_num = aK + 6.0 * aB_LN**2 - 6.0 * ((3.0 + eH + aM) * aB_LN * b1 + daB_LN * b1 + aB_LN * db1)
        csN2_vac = (
            -Delta_B**2
            + Delta_B * (1.0 + aH + b1) * (1.0 + aM - eH)
            + Delta_B * (daH + db1)
            - (1.0 + aH + b1) * ddB
        )
        csN2_BS = 2.0 * csN2_vac - 3.0 * Om_z - 4.0 * Or_z
        m2n = float(np.interp(N, Ns, M2_norm))
        F_mu = (aB_BS + 2.0 * aM) ** 2 / (2.0 * max(csN2_BS, 1e-12))
        F_Sig = (aB_BS + 2.0 * aM) * (aB_BS + aM) / (2.0 * max(csN2_BS, 1e-12))
        return {
            "eH": eH, "Om_z": Om_z, "D_num": D_num, "csN2_BS": csN2_BS,
            "cs2": csN2_BS / D_num if D_num > 0 else float("nan"),
            "m2n": m2n, "mu": (1.0 + F_mu) / m2n, "Sig": (1.0 + F_Sig) / m2n,
            "Delta_B": Delta_B,
        }

    def growth_rhs(N: float, y: list[float]) -> list[float]:
        e = eft_at(float(N))
        return [y[1], -(2.0 + e["eH"]) * y[1] + 1.5 * e["Om_z"] * e["mu"] * y[0]]

    sol = solve_ivp(growth_rhs, (N_INI, 0.0), [exp(N_INI), exp(N_INI)], rtol=1e-8, atol=1e-10, dense_output=True)
    if not sol.success:
        return {"verified": False, "reason": "ode_fail"}

    z_fine = np.linspace(0.0, 2.0, 201)
    isw_vals = []
    D_vals, cs2_vals, M2_vals = [], [], []
    for zz in z_fine:
        Nz = -log(1.0 + float(zz))
        e0 = eft_at(Nz)
        D_vals.append(e0["D_num"])
        cs2_vals.append(e0["cs2"])
        M2_vals.append(e0["m2n"])
        N_hi = min(0.0, Nz + 1e-4)
        N_lo = max(N_INI, Nz - 1e-4)
        ep = eft_at(N_hi)
        em = eft_at(N_lo)
        pot_p = ep["Sig"] * float(sol.sol(N_hi)[0]) * exp(-N_hi)
        pot_m = em["Sig"] * float(sol.sol(N_lo)[0]) * exp(-N_lo)
        isw_vals.append(float((log(pot_p) - log(pot_m)) / (N_hi - N_lo)))

    chi2 = 0.0
    for zz, obs, sig in EBOSS_PTS:
        fs8 = float(sol.sol(-log(1.0 + zz))[1]) * LCDM_REF["scale"]
        chi2 += ((fs8 - obs) / sig) ** 2

    # Full-range stability check (N in [-3, 0])
    D_full_min = min(eft_at(float(n))["D_num"] for n in Ns[::2])
    csN2_full_min = min(eft_at(float(n))["csN2_BS"] for n in Ns[::2])
    cs2_full_max = max(eft_at(float(n))["cs2"] for n in Ns[::2])

    max_M2_dev = float(np.max(np.abs(np.array(M2_vals) - 1.0)))
    verified_pass_z02 = bool(
        min(D_vals) > 0.0
        and min(cs2_vals) > 0.0
        and max(cs2_vals) <= 1.0
        and max_M2_dev <= 0.10
        and chi2 < 10.0
        and max(isw_vals) < 0.0
    )
    verified_pass_full = bool(
        verified_pass_z02 and D_full_min > 0.0 and csN2_full_min > 0.0 and cs2_full_max <= 1.0
    )
    return {
        "verified": True,
        "verified_pass_z02": verified_pass_z02,
        "verified_pass_full": verified_pass_full,
        "D_min_z02": float(min(D_vals)),
        "cs2_min_z02": float(min(cs2_vals)),
        "cs2_max_z02": float(max(cs2_vals)),
        "max_M2_dev_z02": max_M2_dev,
        "chi2_fs8": float(chi2),
        "isw_z0": float(isw_vals[0]),
        "isw_min_z02": float(min(isw_vals)),
        "isw_max_z02": float(max(isw_vals)),
        "D_full_min": float(D_full_min),
        "csN2_full_min": float(csN2_full_min),
        "cs2_full_max": float(cs2_full_max),
    }


def main() -> None:
    t0 = time.time()
    print("=" * 80)
    print("IDCE v106 RED-TEAM AUDIT: DHOST Type Ia + alpha_M on DESI Dovekie CPL")
    print(f"  w0={W0}, wa={WA}, z_cross={Z_CROSS:.4f}, LCDM chi2_fs8={LCDM_REF['chi2_fs8']:.3f}, LCDM ISW(0)={LCDM_REF['isw_z0']:+.3f}")
    print("=" * 80)

    # First check pure GR on DESI Dovekie CPL (aM=aB=b1=0, aK=10)
    gr_dov = fast_eval_candidate("omega_DE^1.0", 0.0, 0.0, 10.0, 0.0)
    print(f"\n[0] Pure GR/k-essence baseline on Dovekie (aM=aB=b1=0, aK=10): "
          f"ok={gr_dov['ok']}, fail={gr_dov.get('fail')}, csN2_min_z02={gr_dov.get('csN2_min_z02', 0):+.4f}")

    # Phase 1: Wide Latin Hypercube Sampling (LHS) across all 5 shapes
    # Parameters: aM0 in [-0.20, 0.25], aB0 in [-2.5, 1.5], log10(aK0) in [-2, 2], b10 in [-0.15, 0.15]
    # Note: |M_*^2(z) - 1| <= 0.10 forces |aM0 * int_fac| <= ln(1.1) ~ 0.0953; for omega_DE^1,
    # int_{-ln3}^0 (Ode/ol0) dN ~ -0.60, so |aM0| <= 0.16; we scan wider [-0.30, 0.30] to be sure!
    n_lhs_per_shape = 2000
    sampler = qmc.LatinHypercube(d=4, seed=20261230)

    # Also run a targeted Crisostomi-safe LHS with |b10| <= 1e-5
    n_lhs_cris_per_shape = 1000
    sampler_cris = qmc.LatinHypercube(d=4, seed=424242)

    stats_by_shape: dict[str, dict] = {}
    all_pass_z02: list[dict] = []
    all_pass_full: list[dict] = []
    best_overall: dict | None = None

    total_tested = 0

    for shape_name in SHAPE_KEYS.keys():
        fail_counts: dict[str, int] = {}
        n_ok = 0
        n_pass_z02 = 0
        n_pass_full = 0
        best_shape: dict | None = None

        # (a) Unrestricted GW-decay-safe LHS (b10 in [-0.15, 0.15])
        u1 = sampler.random(n=n_lhs_per_shape)
        # (b) Crisostomi-safe LHS (b10 in [-1e-5, 1e-5])
        u2 = sampler_cris.random(n=n_lhs_cris_per_shape)
        # (c) Extra focused grid around small |aB0| and |aM0| where ISW is least perturbed
        grid_pts = []
        for aM0 in [-0.15, -0.10, -0.05, 0.0, 0.05, 0.10, 0.15]:
            for aB0 in [-1.2, -0.8, -0.5, -0.3, -0.15, -0.05, 0.0, 0.1, 0.3]:
                for aK0 in [0.5, 2.0, 10.0, 50.0]:
                    for b10 in [-0.05, -0.01, 0.0, 1e-5, 0.01, 0.05]:
                        grid_pts.append((aM0, aB0, aK0, b10))

        # Assemble parameter list
        params_list: list[tuple[float, float, float, float]] = []
        for row in u1:
            aM0 = -0.30 + 0.60 * row[0]
            aB0 = -2.50 + 4.00 * row[1]
            aK0 = 10.0 ** (-2.0 + 4.0 * row[2])
            b10 = -0.15 + 0.30 * row[3]
            params_list.append((float(aM0), float(aB0), float(aK0), float(b10)))
        for row in u2:
            aM0 = -0.25 + 0.50 * row[0]
            aB0 = -2.00 + 3.00 * row[1]
            aK0 = 10.0 ** (-1.0 + 3.0 * row[2])
            b10 = -1e-5 + 2e-5 * row[3]
            params_list.append((float(aM0), float(aB0), float(aK0), float(b10)))
        params_list.extend(grid_pts)

        # Evaluate all candidates
        cond_counts = {"stab_z02": 0, "M2": 0, "fs8": 0, "isw": 0, "stab_and_M2": 0, "stab_M2_fs8": 0, "stab_M2_isw": 0}
        for aM0, aB0, aK0, b10 in params_list:
            total_tested += 1
            res = fast_eval_candidate(shape_name, aM0, aB0, aK0, b10, compute_growth=True)
            if not res["ok"]:
                r = res["fail"]
                fail_counts[r] = fail_counts.get(r, 0) + 1
                continue
            n_ok += 1
            if res["cond_stab_z02"]:
                cond_counts["stab_z02"] += 1
            if res["cond_M2"]:
                cond_counts["M2"] += 1
            if res["cond_fs8"]:
                cond_counts["fs8"] += 1
            if res["cond_isw"]:
                cond_counts["isw"] += 1
            if res["cond_stab_z02"] and res["cond_M2"]:
                cond_counts["stab_and_M2"] += 1
                if res["cond_fs8"]:
                    cond_counts["stab_M2_fs8"] += 1
                if res["cond_isw"]:
                    cond_counts["stab_M2_isw"] += 1
            if best_shape is None or res["violation_score"] < best_shape["violation_score"]:
                best_shape = res
            if res["passes_all_z02"]:
                n_pass_z02 += 1
                all_pass_z02.append(res)
            if res["passes_all_full"]:
                n_pass_full += 1
                all_pass_full.append(res)

        if best_shape is not None and (best_overall is None or best_shape["violation_score"] < best_overall["violation_score"]):
            best_overall = best_shape

        stats_by_shape[shape_name] = {
            "tested": len(params_list),
            "stable_csN2_pos_z02": n_ok,
            "pass_all_z02": n_pass_z02,
            "pass_all_full_N_m3_0": n_pass_full,
            "fail_counts": fail_counts,
            "cond_counts_among_csN2_pos": cond_counts,
            "best_candidate": best_shape,
        }
        print(f"\n[{shape_name}] tested={len(params_list)}, csN2>0(z<=2)={n_ok}, "
              f"PASS_Z02={n_pass_z02}, PASS_FULL={n_pass_full}")
        print(f"  fails: {fail_counts}")
        print(f"  conds: {cond_counts}")
        if best_shape:
            print(f"  best score={best_shape['violation_score']:.4f}: "
                  f"aM0={best_shape['aM0']:+.4f}, aB0={best_shape['aB0']:+.4f}, "
                  f"aK0={best_shape['aK0']:.3f}, b10={best_shape['b10']:+.4e} | "
                  f"|M2-1|={best_shape['max_M2_dev_z02']:.4f}, "
                  f"cs2=[{best_shape['cs2_min_z02']:.4f},{best_shape['cs2_max_z02']:.4f}], "
                  f"chi2={best_shape['chi2_fs8']:.2f}, "
                  f"ISW=[{best_shape['isw_min_z02']:+.3f},{best_shape['isw_max_z02']:+.3f}]")

    # Phase 2: Aggressive Nelder-Mead polishing from top starting points per shape!
    # Minimize the penalized violation score (with large penalty for ghost/gradient instability)
    print("\n=== Phase 2: Targeted Local Optimization (Nelder-Mead Polish) ===")
    polished_best_per_shape: dict[str, dict | None] = {}
    for shape_name in SHAPE_KEYS.keys():
        seed_cands = []
        bs = stats_by_shape[shape_name]["best_candidate"]
        if bs is not None:
            seed_cands.append((bs["aM0"], bs["aB0"], np.log10(max(bs["aK0"], 1e-2)), bs["b10"]))
        # Add canonical seeds
        seed_cands.extend([
            (0.05, -0.3, 1.0, 0.0),
            (0.10, -0.5, 1.0, 1e-5),
            (-0.05, -0.3, 1.0, 0.05),
            (0.0, -0.2, 1.5, 0.05),
            (0.12, -0.2, 1.0, -0.05),
        ])

        def obj(x: np.ndarray) -> float:
            aM0, aB0, logaK0, b10 = float(x[0]), float(x[1]), float(x[2]), float(x[3])
            if not (-0.5 <= aM0 <= 0.5 and -4.0 <= aB0 <= 2.5 and -2.0 <= logaK0 <= 3.0 and -0.3 <= b10 <= 0.3):
                return 1e6
            r = fast_eval_candidate(shape_name, aM0, aB0, 10.0**logaK0, b10)
            if not r["ok"]:
                return 100.0 + max(0.0, -r.get("csN2_min_z02", -1.0)) * 50.0 + max(0.0, -r.get("D_min_z02", 0.0)) * 50.0
            return r["violation_score"]

        best_pol = None
        for s0 in seed_cands:
            opt = minimize(obj, np.array(s0), method="Nelder-Mead", options={"maxiter": 250, "xatol": 1e-4, "fatol": 1e-4})
            aM0, aB0, logaK0, b10 = float(opt.x[0]), float(opt.x[1]), float(opt.x[2]), float(opt.x[3])
            if -0.5 <= aM0 <= 0.5 and -4.0 <= aB0 <= 2.5 and -2.0 <= logaK0 <= 3.0 and -0.3 <= b10 <= 0.3:
                r = fast_eval_candidate(shape_name, aM0, aB0, 10.0**logaK0, b10)
                total_tested += 1
                if r["ok"]:
                    if best_pol is None or r["violation_score"] < best_pol["violation_score"]:
                        best_pol = r
                    if r["passes_all_z02"]:
                        all_pass_z02.append(r)
                    if r["passes_all_full"]:
                        all_pass_full.append(r)
        polished_best_per_shape[shape_name] = best_pol
        if best_pol:
            print(f"  [{shape_name}] polished score={best_pol['violation_score']:.5f} "
                  f"PASS_Z02={best_pol['passes_all_z02']} PASS_FULL={best_pol['passes_all_full']} | "
                  f"aM0={best_pol['aM0']:+.4f}, aB0={best_pol['aB0']:+.4f}, aK0={best_pol['aK0']:.3f}, b10={best_pol['b10']:+.4e} | "
                  f"|M2-1|={best_pol['max_M2_dev_z02']:.4f}, cs2=[{best_pol['cs2_min_z02']:.4f},{best_pol['cs2_max_z02']:.4f}], "
                  f"chi2={best_pol['chi2_fs8']:.2f}, ISW=[{best_pol['isw_min_z02']:+.3f},{best_pol['isw_max_z02']:+.3f}]")

    # High-precision verification of top survivors (or best near-miss)
    verified_survivors_z02 = []
    verified_survivors_full = []
    unique_pass = []
    if all_pass_z02:
        # Sort by chi2_fs8 (prefer physical Crisostomi-safe |b10| <= 1e-5 too)
        all_pass_z02.sort(key=lambda r: (not r["passes_all_full"], r["chi2_fs8"]))
        # Verify up to 20 best unique candidates
        seen_keys = set()
        for c in all_pass_z02:
            key = (c["shape"], round(c["aM0"], 3), round(c["aB0"], 3), round(c["b10"], 3))
            if key in seen_keys:
                continue
            seen_keys.add(key)
            hp = high_precision_verify(c)
            c["high_precision_verify"] = hp
            unique_pass.append(c)
            if hp.get("verified_pass_z02"):
                verified_survivors_z02.append(c)
            if hp.get("verified_pass_full"):
                verified_survivors_full.append(c)
            if len(unique_pass) >= 20:
                break

    # Also verify Crisostomi-safe (|beta_1| <= 1e-5) survivors specifically!
    cris_pass_z02 = [c for c in all_pass_z02 if abs(c["b10"]) <= 1.0e-5]
    cris_pass_full = [c for c in all_pass_full if abs(c["b10"]) <= 1.0e-5]

    elapsed = time.time() - t0
    print("\n" + "=" * 80)
    print(f"FINAL SUMMARY (elapsed {elapsed:.1f}s, total candidates tested: {total_tested})")
    print(f"  Surviving ALL 5 on z in [0, 2] (grid/polish):       {len(all_pass_z02)} / {total_tested}")
    print(f"  Surviving ALL 5 on FULL N in [-3, 0]:               {len(all_pass_full)} / {total_tested}")
    print(f"  Crisostomi-safe (|b1|<=1e-5) surviving z in [0,2]:  {len(cris_pass_z02)}")
    print(f"  Crisostomi-safe (|b1|<=1e-5) surviving FULL range:  {len(cris_pass_full)}")
    print(f"  High-precision verified survivors (z in [0, 2]):    {len(verified_survivors_z02)}")
    print(f"  High-precision verified survivors (FULL N in[-3,0]):{len(verified_survivors_full)}")

    if verified_survivors_z02:
        top = verified_survivors_z02[0]
        hp = top["high_precision_verify"]
        print("\n  BEST VERIFIED ESCAPE (z in [0, 2]):")
        print(f"    shape={top['shape']}, aM0={top['aM0']:+.5f}, aB0={top['aB0']:+.5f}, "
              f"aK0={top['aK0']:.4f}, b10={top['b10']:+.5e} (aH0={top['aH0']:+.5e})")
        print(f"    |M2-1|_max={hp['max_M2_dev_z02']:.4f}, D_min={hp['D_min_z02']:.4f}, "
              f"cs2=[{hp['cs2_min_z02']:.4f}, {hp['cs2_max_z02']:.4f}], "
              f"chi2_fs8={hp['chi2_fs8']:.3f}, ISW=[{hp['isw_min_z02']:+.4f}, {hp['isw_max_z02']:+.4f}]")
        print(f"    full range N in [-3, 0]: D_min={hp['D_full_min']:.4f}, csN2_min={hp['csN2_full_min']:.4f}, "
              f"cs2_max={hp['cs2_full_max']:.4f}, pass_full={hp['verified_pass_full']}")
    else:
        print("\n  NO VERIFIED SURVIVOR FOUND! Closest candidate:")
        cand_list = [v for v in polished_best_per_shape.values() if v is not None]
        if best_overall:
            cand_list.append(best_overall)
        closest = min(cand_list, key=lambda r: r["violation_score"]) if cand_list else None
        if closest:
            print(f"    shape={closest['shape']}, score={closest['violation_score']:.5f}, "
                  f"aM0={closest['aM0']:+.4f}, aB0={closest['aB0']:+.4f}, aK0={closest['aK0']:.3f}, b10={closest['b10']:+.4e}")
            print(f"    |M2-1|_max={closest['max_M2_dev_z02']:.4f}, cs2=[{closest['cs2_min_z02']:.4f}, {closest['cs2_max_z02']:.4f}], "
                  f"chi2_fs8={closest['chi2_fs8']:.3f}, ISW=[{closest['isw_min_z02']:+.4f}, {closest['isw_max_z02']:+.4f}]")

    out = {
        "meta": {
            "script": str(Path(__file__).resolve()),
            "target_background": {"name": "DESI_Dovekie_CPL", "w0": W0, "wa": WA, "z_cross": Z_CROSS},
            "cosmology": {"om0": OM0, "orad0": ORAD0, "ol0": OL0, "sig8_lcdm": SIG8_LCDM},
            "lcdm_reference": LCDM_REF,
            "constraints_z02": {
                "c_T_eq_1": "alpha_T = 0 exact",
                "creminelli_2018": "|alpha_H + 2 beta_1| = 0 <= 1e-10 (exact alpha_H = -2 beta_1)",
                "stability": "D > 0 and 0 < c_s^2 <= 1 across z in [0, 2]",
                "planck_mass": "|M_*^2(z) - 1| <= 0.10 across z in [0, 2] (normalized M_*^2(0) = 1)",
                "growth_rate": "chi2_fs8 < 10.0 on 6 SDSS/eBOSS DR16 points (vs LCDM 6.20)",
                "isw_slope": "I_ISW = d ln(Sigma * D_g / a) / dN < 0 on all z in [0, 2]",
            },
            "elapsed_sec": round(elapsed, 2),
        },
        "gr_dovekie_baseline": gr_dov,
        "summary": {
            "total_tested": total_tested,
            "surviving_all_5_z02_raw": len(all_pass_z02),
            "surviving_all_5_full_raw": len(all_pass_full),
            "crisostomi_safe_surviving_z02": len(cris_pass_z02),
            "crisostomi_safe_surviving_full": len(cris_pass_full),
            "verified_survivors_z02_checked": len(verified_survivors_z02),
            "verified_survivors_full_checked": len(verified_survivors_full),
        },
        "stats_by_shape": stats_by_shape,
        "polished_best_per_shape": polished_best_per_shape,
        "top_verified_survivors": unique_pass[:10],
        "crisostomi_safe_top": sorted(cris_pass_z02, key=lambda r: (not r["passes_all_full"], r["chi2_fs8"]))[:5],
    }

    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved: {OUT_JSON}")


if __name__ == "__main__":
    main()
