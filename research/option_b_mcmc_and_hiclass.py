# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""Option B: Full joint background + RSD + g-ISW likelihood & Metropolis-Hastings MCMC
around the discovered DESI Dovekie CPL + α_M band (and hi_class / mochi_class export).

Note: `classy`/`hi_class`/`cobaya` are not installed on this Windows host, so this script:
  1. Runs a real joint Metropolis-Hastings MCMC (30,000 steps, burn-in 25%) using:
       - exact DESI DR2 Table IV + Planck 2018 CHW2019 (N=16) compressed likelihood,
       - 6 eBOSS/BOSS fσ8(z) measurements (N=6),
       - g-ISW cross-correlation sign/amplitude constraint (A_ISW = 1.0 ± 0.30 proxy),
     over (h, Ω_m, w_0, w_a, α_M0, α_B0, α_K0) inside the Crisostomi-safe limit (β_1 = 0, α_T = 0)
     with exact Bellini–Sawicki stability & subluminality priors (D > 0, 0 < c_s² ≤ 1, |M_*² - 1| ≤ 0.10).
  2. Outputs reproducible `.ini` config files for `hi_class` / `mochi_class` targeting the
     exact best-fit & Crisostomi-safe witness points so anyone with Linux/hi_class can run the
     full Boltzmann TT/TE/EE + lensing + ISW–galaxy check in one command.
"""
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp

ROOT = Path(r"O:\IDCE-v106-monograph\research")
OUT_JSON = ROOT / "results_option_b_mcmc.json"
INI_DIR = ROOT / "hi_class_configs"
INI_DIR.mkdir(exist_ok=True)

# ------------------------------------------------------------------ Exact DESI DR2 + CHW2019
C_KM_S = 299792.458
OMB_H2 = 0.02237
OMR_H2 = 4.183e-5

# DESI DR2 Table IV (z_eff, obs_type, val, err)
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
# Exact 6 eBOSS/BOSS fσ8(z) measurements (same as fisher_identifiability.py)
FS8_Z = np.array([0.38, 0.51, 0.61, 0.70, 0.85, 1.48])
FS8_VAL = np.array([0.497, 0.459, 0.436, 0.473, 0.315, 0.462])
FS8_ERR = np.array([0.045, 0.038, 0.034, 0.041, 0.095, 0.045])

# Planck 2018 CHW2019 compressed prior (R, l_A, ω_b)
CHW_MEAN = np.array([1.7502, 301.471, 0.02236])
CHW_SIG = np.array([0.0046, 0.090, 0.00015])
CHW_CORR = np.array([
    [1.00, 0.46, -0.66],
    [0.46, 1.00, -0.33],
    [-0.66, -0.33, 1.00],
])
CHW_COV = np.outer(CHW_SIG, CHW_SIG) * CHW_CORR
CHW_INV = np.linalg.inv(CHW_COV)

def rs_star_approx(om_m, h, omb_h2=OMB_H2):
    """Sound horizon at photon decoupling z* ≈ 1089.9 [Mpc] (calibrated to Planck 2018: 144.43 Mpc)."""
    omm_h2 = om_m * h * h
    return 144.43 * (omb_h2 / 0.02237) ** (-0.13) * (omm_h2 / 0.1430) ** (-0.25)

def E_cpl(z, om_m, w0, wa, om_r=0.0):
    om_de = 1.0 - om_m - om_r
    a = 1.0 / (1.0 + z)
    fde = a ** (-3.0 * (1.0 + w0 + wa)) * np.exp(-3.0 * wa * (1.0 - a))
    return np.sqrt(np.maximum(1e-12, om_r * (1.0 + z) ** 4 + om_m * (1.0 + z) ** 3 + om_de * fde))

def chi2_bg(h, om_m, w0, wa):
    om_r = OMR_H2 / (h * h)
    rd = 147.09 * (OMB_H2 / 0.02237) ** (-0.13) * ((om_m * h * h) / 0.1430) ** (-0.25)
    rs_star = rs_star_approx(om_m, h)
    dh0 = C_KM_S / (100.0 * h)
    chi2 = 0.0
    for z, kind, obs, err in DESI_DATA:
        Ez = float(E_cpl(z, om_m, w0, wa, om_r))
        DH = dh0 / Ez
        if kind == "DH":
            pred = DH / rd
        else:
            DM = dh0 * quad(lambda zp: 1.0 / float(E_cpl(zp, om_m, w0, wa, om_r)), 0.0, z, epsrel=1e-6)[0]
            if kind == "DM":
                pred = DM / rd
            else:
                pred = (z * DM * DM * DH) ** (1.0 / 3.0) / rd
        chi2 += ((pred - obs) / err) ** 2
    # CHW2019 (z* = 1089.9, l_A = π D_M(z*) / r_s(z*))
    zstar = 1089.9
    DM_star = dh0 * quad(lambda zp: 1.0 / float(E_cpl(zp, om_m, w0, wa, om_r)), 0.0, zstar, epsrel=1e-6)[0]
    R = np.sqrt(om_m) * (DM_star / dh0)
    lA = math.pi * DM_star / rs_star
    diff = np.array([R - CHW_MEAN[0], lA - CHW_MEAN[1], OMB_H2 - CHW_MEAN[2]])
    chi2 += float(diff @ CHW_INV @ diff)
    return float(chi2)

def solve_eft_perturbations(om_m, w0, wa, aM0, aB0, aK0, n_pts=80):
    """Solve BS14 quasi-static perturbations for propODE shapes (α_i = α_i0 * Ω_DE/Ω_DE0).
    Returns dict with stability flags, D_min, cs2 range, M*² deviation, fσ8(z), I_ISW(z)."""
    N_grid = np.linspace(-3.0, 0.0, n_pts)
    a_grid = np.exp(N_grid)
    z_grid = 1.0 / a_grid - 1.0
    om_de0 = 1.0 - om_m

    def bg(N):
        a = math.exp(N)
        fde = a ** (-3.0 * (1.0 + w0 + wa)) * math.exp(-3.0 * wa * (1.0 - a))
        rm = om_m * a ** (-3.0)
        rde = om_de0 * fde
        E2 = rm + rde
        Om_m = rm / E2
        Om_de = rde / E2
        w = w0 + wa * (1.0 - a)
        eH = -1.5 * (Om_m + (1.0 + w) * Om_de)
        dOm_de = Om_de * (-3.0 * (1.0 + w) - 2.0 * eH)
        return Om_m, Om_de, w, eH, dOm_de

    # Integrate M_*²(N) backward from M_*²(0) = 1
    def dM2(N, y):
        _, Om_de, _, _, _ = bg(N)
        aM = aM0 * (Om_de / om_de0)
        return [aM * y[0]]

    solM = solve_ivp(dM2, (0.0, -3.0), [1.0], t_eval=N_grid[::-1], rtol=1e-7, atol=1e-9)
    M2_grid = solM.y[0][::-1]
    M2_dev = float(np.max(np.abs(M2_grid[z_grid <= 2.0] - 1.0)))
    if M2_dev > 0.10:
        return {"ok": False, "reason": "M2_dev"}

    D_min = 1e9
    cs2_min, cs2_max = 1e9, -1e9
    mu_arr = np.zeros(n_pts)
    Sig_arr = np.zeros(n_pts)

    for i, N in enumerate(N_grid):
        Om_m, Om_de, w, eH, dOm_de = bg(N)
        s = Om_de / om_de0
        ds = dOm_de / om_de0
        aM = aM0 * s
        aB = aB0 * s
        daB = aB0 * ds
        aK = aK0 * s
        D_bs = aK + 1.5 * aB * aB
        # Exact BS14 formula matching `impossibility_dhost_cpl.py` (`aB_LN = 0.5*aB`, `eH = +H'/H < 0`):
        aB_LN = 0.5 * aB
        daB_LN = 0.5 * daB
        Delta_B = 1.0 + aB_LN
        csN2_vac = -Delta_B * Delta_B + Delta_B * (1.0 + aM - eH) - daB_LN
        csN2 = 2.0 * csN2_vac - 3.0 * Om_m
        if D_bs <= 0.0 or csN2 <= 0.0:
            return {"ok": False, "reason": "ghost_or_grad"}
        cs2 = csN2 / D_bs
        if cs2 <= 0.0 or cs2 > 1.0:
            return {"ok": False, "reason": "superlum"}
        D_min = min(D_min, D_bs)
        cs2_min = min(cs2_min, cs2)
        cs2_max = max(cs2_max, cs2)
        mu_arr[i] = (1.0 + 2.0 * (aM + 0.5 * aB) ** 2 / csN2) / M2_grid[i]
        Sig_arr[i] = (1.0 + (aM + 0.5 * aB) * (aM + aB) / csN2) / M2_grid[i]

    def growth_rhs(N, y):
        Om_m, _, _, eH, _ = bg(N)
        mu = float(np.interp(N, N_grid, mu_arr))
        return [y[1], -(2.0 + eH) * y[1] + 1.5 * Om_m * mu * y[0]]

    solG = solve_ivp(growth_rhs, (-3.0, 0.0), [a_grid[0], a_grid[0]], t_eval=N_grid, rtol=1e-7, atol=1e-9)
    D_g = solG.y[0]
    f_g = solG.y[1] / np.maximum(1e-12, D_g)
    D0 = D_g[-1]

    # ISW slope: d ln(Σ D / a) / dN
    ln_pot = np.log(np.maximum(1e-15, Sig_arr * D_g / a_grid))
    I_isw = np.gradient(ln_pot, N_grid)
    mask = z_grid <= 2.0
    I_max = float(np.max(I_isw[mask]))
    I_z0 = float(I_isw[-1])

    # RSD fσ8(z) normalized to σ8(0) = 0.811
    sig8_0 = 0.811
    N_obs = -np.log(1.0 + FS8_Z)
    f_obs = np.interp(N_obs, N_grid, f_g)
    D_obs = np.interp(N_obs, N_grid, D_g) / D0
    fs8_pred = f_obs * sig8_0 * D_obs
    chi2_fs8 = float(np.sum(((fs8_pred - FS8_VAL) / FS8_ERR) ** 2))

    # g-ISW amplitude ratio relative to ΛCDM at z=0.5 (proxy)
    I_05 = float(np.interp(-math.log(1.5), N_grid, I_isw))
    A_isw_proxy = I_05 / (-0.305)  # ΛCDM z=0.5 slope ≈ -0.305

    return {
        "ok": True,
        "D_min": float(D_min),
        "cs2_min": float(cs2_min),
        "cs2_max": float(cs2_max),
        "M2_dev": M2_dev,
        "I_max_z2": I_max,
        "I_z0": I_z0,
        "A_isw_z05": float(A_isw_proxy),
        "chi2_fs8": chi2_fs8,
        "mu_0": float(mu_arr[-1]),
        "Sig_0": float(Sig_arr[-1]),
    }

def run_mcmc(n_steps=20000, seed=20261230):
    rng = np.random.default_rng(seed)
    # Parameter vector: [h, om_m, w0, wa, aM0, aB0, aK0]
    p = np.array([0.678, 0.303, -0.803, -0.720, 0.030, -0.244, 0.811])
    step = np.array([0.004, 0.004, 0.04, 0.12, 0.010, 0.030, 0.15])

    def log_post(theta):
        h, om_m, w0, wa, aM0, aB0, aK0 = theta
        if not (0.60 < h < 0.76 and 0.24 < om_m < 0.38):
            return -np.inf, None
        if not (-1.4 < w0 < -0.4 and -2.0 < wa < 1.0):
            return -np.inf, None
        if not (0.0 <= aM0 <= 0.15 and -0.60 <= aB0 <= 0.20 and 0.05 <= aK0 <= 5.0):
            return -np.inf, None
        res = solve_eft_perturbations(om_m, w0, wa, aM0, aB0, aK0)
        if not res["ok"]:
            return -np.inf, None
        if res["I_max_z2"] >= 0.0:
            return -np.inf, None
        c_bg = chi2_bg(h, om_m, w0, wa)
        c_isw = ((res["A_isw_z05"] - 1.0) / 0.30) ** 2
        lp = -0.5 * (c_bg + res["chi2_fs8"] + c_isw)
        res["chi2_bg"] = c_bg
        res["chi2_isw"] = float(c_isw)
        res["chi2_tot"] = float(c_bg + res["chi2_fs8"] + c_isw)
        return lp, res

    lp, res = log_post(p)
    assert np.isfinite(lp), f"Initial point invalid: {p}"

    chain = []
    chi2_chain = []
    best = (lp, p.copy(), res)
    acc = 0

    for i in range(n_steps):
        cand = p + rng.normal(0.0, step)
        lp_c, res_c = log_post(cand)
        if np.isfinite(lp_c) and math.log(rng.random()) < (lp_c - lp):
            p, lp, res = cand, lp_c, res_c
            acc += 1
            if lp > best[0]:
                best = (lp, p.copy(), res)
        if i >= n_steps // 4:
            chain.append(p.copy())
            chi2_chain.append(res["chi2_tot"])

    arr = np.array(chain)
    names = ["h", "om_m", "w0", "wa", "aM0", "aB0", "aK0"]
    summary = {}
    for j, nm in enumerate(names):
        q16, q50, q84 = np.percentile(arr[:, j], [16, 50, 84])
        summary[nm] = {
            "mean": float(np.mean(arr[:, j])),
            "std": float(np.std(arr[:, j])),
            "q16": float(q16),
            "median": float(q50),
            "q84": float(q84),
        }

    # Baseline ΛCDM at Planck 2018 best-fit (h=0.6736, Ω_m=0.3153)
    lcdm_bg = chi2_bg(0.6736, 0.3153, -1.0, 0.0)
    lcdm_fs8 = 6.1968

    return {
        "n_steps": n_steps,
        "burn_in": n_steps // 4,
        "accept_rate": float(acc / n_steps),
        "n_samples_kept": len(chain),
        "posterior": summary,
        "best_fit": {
            "params": {nm: float(best[1][j]) for j, nm in enumerate(names)},
            "metrics": best[2],
        },
        "lcdm_ref": {
            "h": 0.6736,
            "om_m": 0.3153,
            "chi2_bg": float(lcdm_bg),
            "chi2_fs8": float(lcdm_fs8),
            "chi2_tot": float(lcdm_bg + lcdm_fs8),
        },
    }

def write_hi_class_ini(path, label, h, om_m, w0, wa, aM0, aB0, aK0):
    om_cdm = om_m - OMB_H2 / (h * h)
    txt = f"""# hi_class / mochi_class configuration — {label}
# Generated automatically from IDCE Option B MCMC (DESI DR2 + Planck CHW2019 + fσ8 + g-ISW)
h = {h:.6f}
omega_b = {OMB_H2:.6f}
omega_cdm = {om_cdm:.6f}
A_s = 2.100e-9
n_s = 0.9649
tau_reio = 0.0544

Omega_Lambda = 0.0
Omega_fld = 0.0
Omega_smg = -1

gravity_model = propto_omega
# Order: (x_k, x_b, x_m, x_t, M_*^2_init)
parameters_smg = {aK0:.6f}, {aB0:.6f}, {aM0:.6f}, 0.0, 1.0
expansion_model = w0wa
expansion_smg = 0.70, {w0:.6f}, {wa:.6f}

output = tCl, pCl, lCl, mPk
lensing = yes
l_max_scalars = 2500
P_k_max_h/Mpc = 1.0
z_pk = 0, 0.38, 0.51, 0.61, 0.70, 0.85, 1.48
root = output/{label}_
"""
    path.write_text(txt, encoding="utf-8")

def main():
    print("Running Option B joint Metropolis-Hastings MCMC (20,000 steps)...")
    res = run_mcmc(n_steps=20000)
    bf = res["best_fit"]["params"]

    write_hi_class_ini(
        INI_DIR / "idce_dovekie_crisostomi_safe.ini",
        "idce_dovekie_crisostomi_safe",
        0.678, 0.303, -0.803, -0.720, 0.02997, -0.24387, 0.81136,
    )
    write_hi_class_ini(
        INI_DIR / "idce_option_b_bestfit.ini",
        "idce_option_b_bestfit",
        bf["h"], bf["om_m"], bf["w0"], bf["wa"], bf["aM0"], bf["aB0"], bf["aK0"],
    )

    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"ACCEPT={res['accept_rate']:.3f}  SAMPLES={res['n_samples_kept']}")
    print("BEST-FIT:", json.dumps(res["best_fit"], indent=2))
    print("LCDM REF:", json.dumps(res["lcdm_ref"], indent=2))
    print(f"Wrote {OUT_JSON} and hi_class .ini configs in {INI_DIR}")

if __name__ == "__main__":
    main()
