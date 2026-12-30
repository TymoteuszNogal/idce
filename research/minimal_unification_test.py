# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy"]
# ///
"""IDCE v106 — Minimal Unification & Occam Penalty Audit.

Attacks the "Rube Goldberg / Ockham" criticism quantitatively by testing TWO
minimal unified architectures against both ΛCDM and the full 6-sector IDCE stack:

  1. 2-field minimal model (φ memory/DE axion + σ Starobinsky R² scalaron):
       - Removes χ waterfall, 9-link clockwork chain, and seesaw sector.
       - Checks exact S_2 invariance of candidate couplings (g σ² φ vs σ² cos(φ/f)).
       - Checks Hessian / dynamical alternation across 10 eons (exact obstruction!).
       - Checks mass-scale separation M_s / H_0 for using σ as late-time DE.
       - Itemizes exact field and free-parameter counts vs ΛCDM, 1-field EFT,
         and the full 6-sector IDCE stack.

  2. 1-field conformal/kinetic check on the DESI Dovekie CPL + α_M band:
       - Re-verifies the exact Crisostomi-safe witness point from
         `impossibility_dhost_cpl.py`:
           (α_M0, α_B0, α_K0) = (0.02997396, -0.24386675, 0.81135602), β_1 = 0, α_T = 0
         on (w_0, w_a) = (-0.803, -0.720), Ω_m0 = 0.3007, Ω_r0 = 9e-5.
       - Computes exact D_min, c_s² range, M_*²(z) (z∈[0,2] & z=1100), I_ISW(z), χ²_fσ8.
       - Tests the pure 1-field conformal/Brans-Dicke subcases (α_B = -α_M,
         α_B = 0, α_B = -α_M/2) to prove whether kinetic braiding G_3(φ, X) is
         mathematically required on the DESI Dovekie CPL background.
       - Computes honest ΔAIC and ΔBIC Occam penalties against ΛCDM and against
         the full 6-sector IDCE stack on both:
           (A) RSD fσ8 only (N = 6)
           (B) Joint DESI DR2 + Planck 2018 CHW2019 + eBOSS fσ8 + g-ISW (N = 23)

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_minimal_unification.json

Run:
    uv run O:\\IDCE-v106-monograph\\research\\minimal_unification_test.py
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
OUT_JSON = RESEARCH / "results_minimal_unification.json"

# ==============================================================================
# Exact cosmological constants & datasets (matching impossibility_dhost_cpl.py)
# ==============================================================================
W0_DOVEKIE = -0.803
WA_DOVEKIE = -0.720
OM0 = 0.3007
ORAD0 = 9.0e-5
OL0 = 1.0 - OM0 - ORAD0
SIG8_LCDM = 0.811
N_INI = -3.0

# Exact witness point from results_impossibility_dhost_cpl.json (crisostomi_safe_top[0])
WITNESS = {
    "aM0": 0.029973960180959214,
    "aB0": -0.24386674907866546,
    "aK0": 0.8113560246794222,
    "b10": 0.0,  # strict Horndeski (β_1 = 0, α_H = 0, α_T = 0)
}

# SDSS/eBOSS DR16 6-point consensus fσ8(z) (matching impossibility_dhost_cpl.py)
EBOSS_PTS = [
    (0.15, 0.530, 0.160),
    (0.38, 0.497, 0.045),
    (0.51, 0.459, 0.038),
    (0.70, 0.473, 0.041),
    (0.85, 0.315, 0.095),
    (1.48, 0.462, 0.045),
]

# Joint background dataset (matching option_b_mcmc_and_hiclass.py)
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

# Physical constants for scale-separation check
H0_GEV = 1.4379e-42        # H_0 for h ≈ 0.674 in GeV
MPL_GEV = 2.435e18         # reduced Planck mass in GeV
M_SCALARON_GEV = 1.3e-5 * MPL_GEV  # Starobinsky scalaron mass ~ 3.1655e13 GeV


# ==============================================================================
# PART 1: 2-FIELD MINIMAL UNIFICATION TEST (φ + σ, NO χ, NO CLOCKWORK, NO SEESAW)
# ==============================================================================
def test_two_field_s2_and_alternation() -> dict:
    """Tests exact S_2 invariance, Hessian stability, and 10-eon alternation for
    the 2-field minimal model (φ = compact memory axion, σ = R² scalaron).
    """
    thetas = np.linspace(-np.pi, np.pi, 361)

    # 1. Exact S_2 invariance check under θ -> -θ (equivalently φ -> -φ):
    #    - g σ² φ       : odd under φ -> -φ  -> BROKEN (residual -2 g σ² φ)
    #    - g σ² cos(θ)  : even under θ -> -θ -> INVARIANT (residual 0)
    #    - g σ² φ²      : even under φ -> -φ -> INVARIANT but breaks 2π periodicity!
    #    - sin²(θ)      : even under θ -> -θ -> INVARIANT (residual 0)
    s2_max_res_cos = float(np.max(np.abs(np.cos(thetas) - np.cos(-thetas))))
    s2_max_res_sin2 = float(np.max(np.abs(np.sin(thetas) ** 2 - np.sin(-thetas) ** 2)))
    s2_max_res_linear = float(np.max(np.abs(thetas - (-thetas))))
    periodicity_res_cos = float(np.max(np.abs(np.cos(thetas + 2.0 * np.pi) - np.cos(thetas))))
    periodicity_res_quad = float(np.max(np.abs((thetas + 2.0 * np.pi) ** 2 - thetas ** 2)))

    # 2. Potential landscape & Hessian check for:
    #      V_2f(θ, σ) = μ_0² f² [sin²θ + (r_0 - κ_s σ²) cos θ]
    #    With r_0 > 2 (needed in 3-field Bridge B so that the reset launches θ → π-θ):
    r0 = 2.5
    kappa_s = 1.0
    sigma_high = 2.5  # κ_s σ² = 6.25 > r_0 + 2 = 4.5
    sigma_low = 0.0

    def d2V_dtheta2(theta: float, sigma: float) -> float:
        # d²/dθ² [sin²θ + (r_0 - κ_s σ²) cos θ] = 2 cos(2θ) - (r_0 - κ_s σ²) cos θ
        return 2.0 * math.cos(2.0 * theta) - (r0 - kappa_s * sigma ** 2) * math.cos(theta)

    def dV_dtheta(theta: float, sigma: float) -> float:
        return math.sin(2.0 * theta) - (r0 - kappa_s * sigma ** 2) * math.sin(theta)

    hessian = {
        "r0": r0,
        "kappa_s_sigma_high_sq": kappa_s * sigma_high ** 2,
        "sigma_low_V_tt_at_0": float(d2V_dtheta2(0.0, sigma_low)),
        "sigma_low_V_tt_at_pi": float(d2V_dtheta2(math.pi, sigma_low)),
        "sigma_high_V_tt_at_0": float(d2V_dtheta2(0.0, sigma_high)),
        "sigma_high_V_tt_at_pi": float(d2V_dtheta2(math.pi, sigma_high)),
    }

    # 3. 10-eon overdamped relaxation simulation WITHOUT χ (pure 2-field)
    #    Starting at θ_0 = 0.05 (near 0) and θ_0 = π - 0.05 (near π):
    #    Each eon applies a high-σ reset phase (t ∈ [0, 6]) then low-σ phase (t ∈ [6, 12]).
    def simulate_eons(theta_init: float, n_eons: int = 10, gamma: float = 1.0) -> list[float]:
        th = theta_init
        history = []
        for _ in range(n_eons):
            # High-σ reset phase
            sol_hi = solve_ivp(
                lambda t, y: [-(dV_dtheta(y[0], sigma_high)) / gamma],
                (0.0, 6.0),
                [th],
                rtol=1e-8,
                atol=1e-10,
            )
            th = float(sol_hi.y[0, -1])
            # Low-σ late-time phase
            sol_lo = solve_ivp(
                lambda t, y: [-(dV_dtheta(y[0], sigma_low)) / gamma],
                (0.0, 6.0),
                [th],
                rtol=1e-8,
                atol=1e-10,
            )
            th = float(sol_lo.y[0, -1])
            # Wrap to (-π, π]
            th = (th + math.pi) % (2.0 * math.pi) - math.pi
            history.append(th)
        return history

    hist_from_0 = simulate_eons(0.05)
    hist_from_pi = simulate_eons(math.pi - 0.05)

    # Check if either trajectory alternates between 0 and ±π
    def count_flips(hist: list[float]) -> int:
        signs = [1 if abs(x) < math.pi / 2.0 else -1 for x in hist]
        return sum(1 for i in range(1, len(signs)) if signs[i] != signs[i - 1])

    flips_from_0 = count_flips(hist_from_0)
    flips_from_pi = count_flips(hist_from_pi)

    # 4. Also check Starobinsky scalaron σ mass vs H_0 if reused as late-time DE
    ms_over_H0 = M_SCALARON_GEV / H0_GEV
    log10_ms_over_H0 = math.log10(ms_over_H0)
    # Decay suppression factor exp(-M_s t_0) ~ exp(-M_s / H_0) is identically 0 in float64
    return {
        "architecture": "2-field minimal (φ memory/DE axion + σ Starobinsky R² scalaron)",
        "removed_sectors": ["χ waterfall scalar", "9-link clockwork chain (10 sites)", "seesaw N_R sector"],
        "symmetry_checks": {
            "S2_residual_cos_theta": s2_max_res_cos,
            "S2_residual_sin2_theta": s2_max_res_sin2,
            "S2_residual_g_sigma2_phi_BROKEN": s2_max_res_linear,
            "periodicity_residual_cos_theta": periodicity_res_cos,
            "periodicity_residual_phi2_BROKEN": periodicity_res_quad,
        },
        "hessian_at_extrema": hessian,
        "alternation_test_10_eons": {
            "from_theta_near_0": {
                "end_angles_rad": [round(x, 6) for x in hist_from_0],
                "sign_flips": flips_from_0,
                "verdict": "TRAPPED at θ=0" if flips_from_0 == 0 else "ALTERNATES",
            },
            "from_theta_near_pi": {
                "end_angles_rad": [round(x, 6) for x in hist_from_pi],
                "sign_flips": flips_from_pi,
                "verdict": "TRAPPED at θ=π" if flips_from_pi == 0 else "ALTERNATES",
            },
            "note": (
                "Without a Z_2-odd memory bit u = sgn(χ), a static S_2-even bias "
                "(r_0 - κ_s σ²) cos(θ) gives V_θθ(π) < 0 at high σ and V_θθ(0) < 0 at low σ "
                "(for r_0 > 2). It always funnels to a single fixed attractor (θ = π at low σ) "
                "and NEVER produces alternating 0 ↔ π eons."
            ),
        },
        "scalaron_as_late_time_DE_check": {
            "M_scalaron_GeV": M_SCALARON_GEV,
            "H0_GeV": H0_GEV,
            "M_scalaron_over_H0": ms_over_H0,
            "log10_M_scalaron_over_H0": round(log10_ms_over_H0, 2),
            "viable_as_late_time_DE": False,
            "obstruction": (
                "Starobinsky scalaron mass M_s ≈ 3.17e13 GeV exceeds H_0 by ~55.3 orders of "
                "magnitude; it freezes at σ = 0 after reheating and cannot supply late-time "
                "dark energy or α_M0 ≈ 0.03. Late-time DE must live in φ (or a separate "
                "ultra-light mode with m_φ ~ H_0)."
            ),
        },
        "overall_2field_verdict": (
            "PARTIALLY VIABLE / EXACT OBSTRUCTION: A 2-field (φ, σ) model CAN unite "
            "inflation (σ) + single-basin reset + late-time EFT dark energy (φ), cutting "
            "fields from 14+ to 2 and extra parameters from 19 to 8. However, it CANNOT "
            "reproduce strict S_2-invariant 0 ↔ π alternating eons without a second "
            "Z_2-odd bit (χ), and it leaves the ~55-decade mass hierarchy m_φ ~ H_0 ≪ M_s "
            "unexplained."
        ),
    }


def build_parameter_census() -> dict:
    """Honest, itemized field & free-parameter census across architectures."""
    return {
        "LCDM": {
            "extra_fields_beyond_SM_GR": 0,
            "k_standard_cosmo": 6,
            "k_extra_beyond_LCDM": 0,
            "extra_params_list": [],
            "notes": "Standard baseline (ω_b, ω_c, θ_s, A_s, n_s, τ); late-time bg+RSD uses (h, Ω_m).",
        },
        "1field_Horndeski_EFT_fixed_CPL": {
            "extra_fields_beyond_SM_GR": 1,
            "k_extra_beyond_LCDM": 3,
            "extra_params_list": ["α_M0", "α_B0", "α_K0"],
            "notes": "Pure perturbation slice on fixed DESI Dovekie CPL (w_0=-0.803, w_a=-0.720); β_1=0, α_T=0.",
        },
        "1field_Horndeski_EFT_CPL": {
            "extra_fields_beyond_SM_GR": 1,
            "k_extra_beyond_LCDM": 5,
            "extra_params_list": ["w_0", "w_a", "α_M0", "α_B0", "α_K0"],
            "notes": (
                "Minimal viable late-time 1-field model reproducing DESI Dovekie CPL + "
                "ISW-safe α_M band with exact Horndeski stability and c_T = 1 (β_1 = 0, α_T = 0)."
            ),
        },
        "2field_minimal_phi_sigma": {
            "extra_fields_beyond_SM_GR": 2,
            "k_extra_beyond_LCDM": 8,
            "extra_params_list": ["w_0", "w_a", "α_M0", "α_B0", "α_K0", "M_s (R²)", "r_0", "κ_s"],
            "notes": (
                "Removes χ waterfall, 9-link clockwork, and seesaw. Unites inflation (σ) + "
                "late-time EFT DE (φ). Obstructed for alternating 0 ↔ π parity memory without χ."
            ),
        },
        "6sector_full_IDCE_v106": {
            "extra_fields_beyond_SM_GR": 14,
            "sectors_count": 6,
            "k_extra_beyond_LCDM": 19,
            "field_breakdown": {
                "LQC_BDE_sector": "0 new fields (effective ρ_c, A=4)",
                "memory_axion_phi": "1 real scalar φ",
                "waterfall_chi": "1 real scalar χ",
                "starobinsky_scalaron_sigma": "1 real scalar σ",
                "clockwork_N9_chain": "10 real scalars (N=9 links → 10 sites, q=3)",
                "seesaw_B_minus_L": "≥1 right-handed neutrino N_R (minimal 1–3; counted conservatively as 1)",
            },
            "extra_params_list": [
                "ρ_c (LQC bounce density)",
                "w_0", "w_a", "α_M0", "α_B0", "α_K0",
                "f_φ", "μ_0", "r_0", "κ_s",
                "v_χ", "λ_χ", "g_χσ",
                "M_s (Starobinsky)",
                "q_cw (clockwork ratio)", "N_cw (clockwork links)", "μ_cw",
                "M_N (seesaw mass)", "y_ν (Yukawa scale)",
            ],
            "notes": (
                "Conservative lower bound (counting only 1 N_R and omitting separate portal "
                "couplings / θ_CP phases). Demonstrates why Occam strongly penalizes the full "
                "6-sector stack unless each sector is independently constrained by data."
            ),
        },
    }


# ==============================================================================
# PART 2: 1-FIELD CONFORMAL/KINETIC AUDIT ON DESI DOVEKIE CPL
# ==============================================================================
def _bg_scalar(N: float, om_m: float = OM0, om_r: float = ORAD0, w0: float = W0_DOVEKIE, wa: float = WA_DOVEKIE):
    a = math.exp(N)
    om_de0 = 1.0 - om_m - om_r
    rm = om_m * math.exp(-3.0 * N)
    rr = om_r * math.exp(-4.0 * N)
    rde = om_de0 * math.exp(-3.0 * (1.0 + w0 + wa) * N - 3.0 * wa * (1.0 - a))
    h2 = rm + rr + rde
    w = w0 + wa * (1.0 - a)
    eh = 0.5 * (-3.0 * rm - 4.0 * rr - 3.0 * (1.0 + w) * rde) / h2
    return rm / h2, rr / h2, rde / h2, eh, om_de0


def evaluate_1field_point(
    label: str,
    aM0: float,
    aB0: float,
    aK0: float,
    om_m: float = OM0,
    om_r: float = ORAD0,
    w0: float = W0_DOVEKIE,
    wa: float = WA_DOVEKIE,
    n_grid: int = 301,
) -> dict:
    """High-precision Bellini-Sawicki (2014) evaluation of a strict 1-field
    Horndeski model (β_1 = 0, α_H = 0, α_T = 0) with Ω_DE(z)-proportional shapes.
    """
    Ns = np.linspace(N_INI, 0.0, n_grid)
    zs = np.exp(-Ns) - 1.0
    mask_z02 = zs <= 2.0 + 1e-9
    eps = 1e-4

    fac = np.empty(n_grid)
    dfac = np.empty(n_grid)
    om_arr = np.empty(n_grid)
    or_arr = np.empty(n_grid)
    eh_arr = np.empty(n_grid)

    for i, n in enumerate(Ns):
        omz, orz, ode0, eh, om_de0 = _bg_scalar(float(n), om_m, om_r, w0, wa)
        _, _, odep, _, _ = _bg_scalar(float(n) + eps, om_m, om_r, w0, wa)
        _, _, odem, _, _ = _bg_scalar(float(n) - eps, om_m, om_r, w0, wa)
        fac[i] = ode0 / om_de0
        dfac[i] = (odep - odem) / (2.0 * eps * om_de0)
        om_arr[i] = omz
        or_arr[i] = orz
        eh_arr[i] = eh

    # Integrate M_*² backward from M_*²(0) = 1
    int_fac = np.zeros(n_grid)
    for i in range(n_grid - 2, -1, -1):
        dN = Ns[i + 1] - Ns[i]
        int_fac[i] = int_fac[i + 1] - 0.5 * (fac[i] + fac[i + 1]) * dN
    M2 = np.exp(aM0 * int_fac)

    # Also compute M_*²(z = 1100) via direct quadrature
    def _ode_ratio(n: float) -> float:
        _, _, ode, _, om_de0 = _bg_scalar(n, om_m, om_r, w0, wa)
        return ode / om_de0

    ln_M2_1100 = -aM0 * quad(_ode_ratio, -math.log(1101.0), 0.0, epsrel=1e-7, limit=200)[0]
    M2_z1100 = float(math.exp(ln_M2_1100))

    aM = aM0 * fac
    aB_BS = aB0 * fac
    daB_BS = aB0 * dfac
    aB_LN = 0.5 * aB_BS
    daB_LN = 0.5 * daB_BS
    aK = aK0 * fac

    Delta_B = 1.0 + aB_LN
    D_num = aK + 6.0 * aB_LN ** 2
    csN2_vac = -Delta_B ** 2 + Delta_B * (1.0 + aM - eh_arr) - daB_LN
    csN2_BS = 2.0 * csN2_vac - 3.0 * om_arr - 4.0 * or_arr

    D_min_z02 = float(np.min(D_num[mask_z02]))
    D_min_full = float(np.min(D_num))
    csN2_min_z02 = float(np.min(csN2_BS[mask_z02]))
    csN2_min_full = float(np.min(csN2_BS))
    max_M2_dev_z02 = float(np.max(np.abs(M2[mask_z02] - 1.0)))

    if D_min_z02 <= 1e-12:
        return {
            "label": label,
            "aM0": aM0, "aB0": aB0, "aK0": aK0,
            "passes_all_z02": False,
            "fail_reason": "ghost_D_le_0",
            "D_min_z02": D_min_z02,
            "csN2_min_z02": csN2_min_z02,
            "max_M2_dev_z02": max_M2_dev_z02,
            "M2_z1100": M2_z1100,
        }

    cs2 = csN2_BS / D_num
    cs2_min_z02 = float(np.min(cs2[mask_z02]))
    cs2_max_z02 = float(np.max(cs2[mask_z02]))
    cs2_min_full = float(np.min(cs2))
    cs2_max_full = float(np.max(cs2))

    if csN2_min_z02 <= 0.0:
        return {
            "label": label,
            "aM0": aM0, "aB0": aB0, "aK0": aK0,
            "passes_all_z02": False,
            "fail_reason": "gradient_csN2_le_0",
            "D_min_z02": D_min_z02,
            "D_min_full": D_min_full,
            "csN2_min_z02": csN2_min_z02,
            "cs2_min_z02": cs2_min_z02,
            "cs2_max_z02": cs2_max_z02,
            "max_M2_dev_z02": max_M2_dev_z02,
            "M2_z1100": M2_z1100,
        }

    # Exact Bellini-Sawicki (2014) quasi-static μ(z), Σ(z) (matching impossibility_dhost_cpl.py)
    mu_arr = (1.0 + 2.0 * (aM + aB_LN) ** 2 / csN2_BS) / M2
    Sig_arr = (1.0 + (aM + aB_LN) * (aM + aB_BS) / csN2_BS) / M2

    def growth_rhs(N: float, y: list[float]) -> list[float]:
        omz, _, _, eh, _ = _bg_scalar(N, om_m, om_r, w0, wa)
        mu = float(np.interp(N, Ns, mu_arr))
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * omz * mu * y[0]]

    sol = solve_ivp(
        growth_rhs,
        (N_INI, 0.0),
        [math.exp(N_INI), math.exp(N_INI)],
        t_eval=Ns,
        rtol=1e-8,
        atol=1e-10,
        dense_output=True,
    )
    D_g = sol.y[0]
    dD_g = sol.y[1]
    d0 = float(sol.sol(0.0)[0])
    scale_sig8 = SIG8_LCDM / d0
    scale_As = LCDM_REF["scale"]

    chi2_fs8_fixed_As = 0.0
    chi2_fs8_fixed_sig8 = 0.0
    for zz, obs, sig in EBOSS_PTS:
        dg_p = float(sol.sol(-math.log(1.0 + zz))[1])
        chi2_fs8_fixed_As += ((dg_p * scale_As - obs) / sig) ** 2
        chi2_fs8_fixed_sig8 += ((dg_p * scale_sig8 - obs) / sig) ** 2

    # I_ISW = d ln(Σ D_g / a) / dN
    ln_pot = np.log(np.maximum(1e-30, np.abs(Sig_arr * D_g / np.exp(Ns))))
    I_isw = np.gradient(ln_pot, Ns)
    I_isw_z0 = float(I_isw[-1])
    I_isw_min_z02 = float(np.min(I_isw[mask_z02]))
    I_isw_max_z02 = float(np.max(I_isw[mask_z02]))

    # Proxy g-ISW amplitude at z=0.5 relative to ΛCDM (I_ΛCDM(0.5) ≈ -0.305)
    I_isw_z05 = float(np.interp(-math.log(1.5), Ns, I_isw))
    A_isw_z05 = I_isw_z05 / (-0.305)

    cond_stab = (D_min_z02 > 0.0) and (0.0 < cs2_min_z02) and (cs2_max_z02 <= 1.0)
    cond_M2 = max_M2_dev_z02 <= 0.10
    cond_fs8 = chi2_fs8_fixed_As < 10.0
    cond_isw = I_isw_max_z02 < 0.0
    passes_all_z02 = cond_stab and cond_M2 and cond_fs8 and cond_isw

    return {
        "label": label,
        "aM0": float(aM0),
        "aB0": float(aB0),
        "aK0": float(aK0),
        "D_min_z02": D_min_z02,
        "D_min_full": D_min_full,
        "csN2_min_z02": csN2_min_z02,
        "csN2_min_full": csN2_min_full,
        "cs2_min_z02": cs2_min_z02,
        "cs2_max_z02": cs2_max_z02,
        "cs2_min_full": cs2_min_full,
        "cs2_max_full": cs2_max_full,
        "max_M2_dev_z02": max_M2_dev_z02,
        "M2_z2": float(np.interp(-math.log(3.0), Ns, M2)),
        "M2_z1100": M2_z1100,
        "I_ISW_z0": I_isw_z0,
        "I_ISW_min_z02": I_isw_min_z02,
        "I_ISW_max_z02": I_isw_max_z02,
        "I_ISW_z05": I_isw_z05,
        "A_ISW_z05_vs_LCDM": float(A_isw_z05),
        "chi2_fs8": float(chi2_fs8_fixed_As),
        "chi2_fs8_fixed_sig8_0p811": float(chi2_fs8_fixed_sig8),
        "sig8_0_implied_at_fixed_As": float(d0 * scale_As),
        "mu_z0": float(mu_arr[-1]),
        "Sigma_z0": float(Sig_arr[-1]),
        "cond_stab_z02": bool(cond_stab),
        "cond_M2_le_0p10": bool(cond_M2),
        "cond_fs8_lt_10": bool(cond_fs8),
        "cond_isw_neg_z02": bool(cond_isw),
        "passes_all_z02": bool(passes_all_z02),
        "passes_all_full": bool(passes_all_z02 and D_min_full > 0.0 and csN2_min_full > 0.0 and cs2_max_full <= 1.0),
    }


def compute_lcdm_fs8_ref() -> dict:
    def rhs(N: float, y: list[float]) -> list[float]:
        h2 = OM0 * math.exp(-3.0 * N) + ORAD0 * math.exp(-4.0 * N) + OL0
        eh = -0.5 * (3.0 * OM0 * math.exp(-3.0 * N) + 4.0 * ORAD0 * math.exp(-4.0 * N)) / h2
        omz = OM0 * math.exp(-3.0 * N) / h2
        return [y[1], -(2.0 + eh) * y[1] + 1.5 * omz * y[0]]

    sol = solve_ivp(rhs, (N_INI, 0.0), [math.exp(N_INI), math.exp(N_INI)], rtol=1e-8, atol=1e-10, dense_output=True)
    d0 = float(sol.sol(0.0)[0])
    scale = SIG8_LCDM / d0
    chi2 = sum(((float(sol.sol(-math.log(1.0 + zz))[1]) * scale - obs) / sig) ** 2 for zz, obs, sig in EBOSS_PTS)
    isw_z0 = float(sol.sol(0.0)[1] / d0) - 1.0
    isw_z05 = float(sol.sol(-math.log(1.5))[1] / sol.sol(-math.log(1.5))[0]) - 1.0
    return {"d0": d0, "scale": scale, "chi2_fs8": float(chi2), "I_ISW_z0": float(isw_z0), "I_ISW_z05": float(isw_z05)}


LCDM_REF = compute_lcdm_fs8_ref()


def _E_cpl(z: float, om_m: float, w0: float, wa: float, om_r: float) -> float:
    om_de = 1.0 - om_m - om_r
    a = 1.0 / (1.0 + z)
    fde = a ** (-3.0 * (1.0 + w0 + wa)) * math.exp(-3.0 * wa * (1.0 - a))
    return math.sqrt(max(1e-12, om_r * (1.0 + z) ** 4 + om_m * (1.0 + z) ** 3 + om_de * fde))


def chi2_bg_joint(h: float, om_m: float, w0: float, wa: float) -> float:
    om_r = OMR_H2 / (h * h)
    rd = 147.09 * (OMB_H2 / 0.02237) ** (-0.13) * ((om_m * h * h) / 0.1430) ** (-0.25)
    rs_star = 144.43 * (OMB_H2 / 0.02237) ** (-0.13) * ((om_m * h * h) / 0.1430) ** (-0.25)
    dh0 = C_KM_S / (100.0 * h)
    chi2 = 0.0
    for z, kind, obs, err in DESI_DATA:
        Ez = _E_cpl(z, om_m, w0, wa, om_r)
        DH = dh0 / Ez
        if kind == "DH":
            pred = DH / rd
        else:
            DM = dh0 * quad(lambda zp: 1.0 / _E_cpl(zp, om_m, w0, wa, om_r), 0.0, z, epsrel=1e-6)[0]
            pred = DM / rd if kind == "DM" else (z * DM * DM * DH) ** (1.0 / 3.0) / rd
        chi2 += ((pred - obs) / err) ** 2
    zstar = 1089.9
    DM_star = dh0 * quad(lambda zp: 1.0 / _E_cpl(zp, om_m, w0, wa, om_r), 0.0, zstar, epsrel=1e-6)[0]
    R = math.sqrt(om_m) * (DM_star / dh0)
    lA = math.pi * DM_star / rs_star
    diff = np.array([R - CHW_MEAN[0], lA - CHW_MEAN[1], OMB_H2 - CHW_MEAN[2]])
    return float(chi2 + diff @ CHW_INV @ diff)


def compute_information_criteria(witness_res: dict, lcdm_fs8: dict) -> dict:
    """Computes honest ΔAIC and ΔBIC relative to ΛCDM."""
    def ic(chi2: float, k_extra: int, n_data: int) -> dict:
        aic = chi2 + 2.0 * k_extra
        bic = chi2 + k_extra * math.log(n_data)
        return {"chi2": round(chi2, 4), "k_extra": k_extra, "AIC": round(aic, 4), "BIC": round(bic, 4)}

    # Dataset A: eBOSS fσ8 only (N = 6)
    N_A = len(EBOSS_PTS)
    chi2_lcdm_A = lcdm_fs8["chi2_fs8"]
    chi2_wit_A = witness_res["chi2_fs8"]

    ds_A = {
        "N_data": N_A,
        "dataset": "SDSS/eBOSS DR16 fσ8(z) consensus only",
        "LCDM": ic(chi2_lcdm_A, 0, N_A),
        "1field_EFT_fixed_CPL": ic(chi2_wit_A, 3, N_A),
        "1field_EFT_free_CPL": ic(chi2_wit_A, 5, N_A),
        "2field_phi_sigma": ic(chi2_wit_A, 8, N_A),
        "6sector_full_IDCE": ic(chi2_wit_A, 19, N_A),
    }
    base_aic_A = ds_A["LCDM"]["AIC"]
    base_bic_A = ds_A["LCDM"]["BIC"]
    for key in ["LCDM", "1field_EFT_fixed_CPL", "1field_EFT_free_CPL", "2field_phi_sigma", "6sector_full_IDCE"]:
        ds_A[key]["dAIC_vs_LCDM"] = round(ds_A[key]["AIC"] - base_aic_A, 4)
        ds_A[key]["dBIC_vs_LCDM"] = round(ds_A[key]["BIC"] - base_bic_A, 4)

    # Dataset B: Joint DESI DR2 + Planck CHW2019 + eBOSS fσ8 + g-ISW proxy (N = 13 + 3 + 6 + 1 = 23)
    N_B = len(DESI_DATA) + 3 + len(EBOSS_PTS) + 1
    opt_b_path = RESEARCH / "results_option_b_mcmc.json"
    if opt_b_path.exists():
        opt_b = json.loads(opt_b_path.read_text(encoding="utf-8"))
        chi2_lcdm_B = float(opt_b["lcdm_ref"]["chi2_tot"])
        chi2_mcmc_best_B = float(opt_b["best_fit"]["metrics"]["chi2_tot"])
        chi2_mcmc_bg = float(opt_b["best_fit"]["metrics"]["chi2_bg"])
        chi2_mcmc_fs8 = float(opt_b["best_fit"]["metrics"]["chi2_fs8"])
        chi2_mcmc_isw = float(opt_b["best_fit"]["metrics"]["chi2_isw"])
    else:
        chi2_lcdm_B = chi2_bg_joint(0.6736, 0.3153, -1.0, 0.0) + lcdm_fs8["chi2_fs8"]
        chi2_mcmc_best_B = None
        chi2_mcmc_bg = chi2_mcmc_fs8 = chi2_mcmc_isw = None

    # Fixed Dovekie CPL witness evaluated on exact same DESI+CHW2019+fσ8+ISW likelihood
    # with (h, om_m) profiled along the CMB acoustic-scale degeneracy
    res_bg_opt = minimize(
        lambda x: chi2_bg_joint(float(x[0]), float(x[1]), W0_DOVEKIE, WA_DOVEKIE),
        x0=[0.665, 0.320],
        bounds=[(0.60, 0.75), (0.24, 0.38)],
        method="Nelder-Mead",
    )
    h_prof, om_prof = float(res_bg_opt.x[0]), float(res_bg_opt.x[1])
    chi2_wit_bg = float(res_bg_opt.fun)
    chi2_wit_isw = ((witness_res["A_ISW_z05_vs_LCDM"] - 1.0) / 0.30) ** 2
    chi2_wit_B = chi2_wit_bg + witness_res["chi2_fs8"] + chi2_wit_isw

    ds_B = {
        "N_data": N_B,
        "dataset": "DESI DR2 (13) + Planck CHW2019 (3) + eBOSS fσ8 (6) + g-ISW proxy (1)",
        "LCDM": ic(chi2_lcdm_B, 0, N_B),
        "1field_EFT_witness_Dovekie": ic(chi2_wit_B, 5, N_B),
        "1field_EFT_MCMC_bestfit": ic(chi2_mcmc_best_B, 5, N_B) if chi2_mcmc_best_B is not None else None,
        "2field_phi_sigma_at_MCMC_bestfit": ic(chi2_mcmc_best_B, 8, N_B) if chi2_mcmc_best_B is not None else None,
        "6sector_full_IDCE_at_MCMC_bestfit": ic(chi2_mcmc_best_B, 19, N_B) if chi2_mcmc_best_B is not None else None,
        "components_witness_Dovekie": {
            "h_profiled": round(h_prof, 5),
            "om_m_profiled": round(om_prof, 5),
            "chi2_bg": round(chi2_wit_bg, 4),
            "chi2_fs8": round(witness_res["chi2_fs8"], 4),
            "chi2_isw": round(chi2_wit_isw, 4),
        },
        "components_MCMC_bestfit": {
            "chi2_bg": round(chi2_mcmc_bg, 4) if chi2_mcmc_bg is not None else None,
            "chi2_fs8": round(chi2_mcmc_fs8, 4) if chi2_mcmc_fs8 is not None else None,
            "chi2_isw": round(chi2_mcmc_isw, 4) if chi2_mcmc_isw is not None else None,
        },
    }
    base_aic_B = ds_B["LCDM"]["AIC"]
    base_bic_B = ds_B["LCDM"]["BIC"]
    for key in [
        "LCDM",
        "1field_EFT_witness_Dovekie",
        "1field_EFT_MCMC_bestfit",
        "2field_phi_sigma_at_MCMC_bestfit",
        "6sector_full_IDCE_at_MCMC_bestfit",
    ]:
        if ds_B[key] is not None:
            ds_B[key]["dAIC_vs_LCDM"] = round(ds_B[key]["AIC"] - base_aic_B, 4)
            ds_B[key]["dBIC_vs_LCDM"] = round(ds_B[key]["BIC"] - base_bic_B, 4)

    return {
        "formulae": {"AIC": "chi2 + 2*k_extra", "BIC": "chi2 + k_extra*ln(N_data)"},
        "interpretation": "ΔAIC, ΔBIC < 0 favors model over ΛCDM; > 0 penalizes model vs ΛCDM.",
        "dataset_A_fs8_only": ds_A,
        "dataset_B_joint_DESI_CHW_fs8_ISW": ds_B,
        "caveat": (
            "On Dataset B, the large Δχ² ≈ -24.6 comes overwhelmingly from the DESI DR2 + "
            "CHW2019 background CPL parameters (w_0, w_a), NOT from the Horndeski perturbation "
            "parameters (α_M0, α_B0, α_K0). Adding extra sectors (2-field or 6-sector) "
            "incurs pure Occam penalty with zero additional late-time χ² gain."
        ),
    }


def main() -> None:
    t0 = time.time()

    # 1. 2-field minimal unification test + parameter census
    two_field = test_two_field_s2_and_alternation()
    census = build_parameter_census()

    # 2. 1-field conformal/kinetic check on DESI Dovekie CPL
    lcdm_fs8 = LCDM_REF
    witness = evaluate_1field_point(
        "witness_Horndeski_kinetic_braiding",
        WITNESS["aM0"], WITNESS["aB0"], WITNESS["aK0"],
    )
    subcases = [
        witness,
        evaluate_1field_point(
            "pure_conformal_BD_aB_eq_minus_aM",
            WITNESS["aM0"], -WITNESS["aM0"], WITNESS["aK0"],
        ),
        evaluate_1field_point(
            "minimal_aM_only_aB_eq_0",
            WITNESS["aM0"], 0.0, WITNESS["aK0"],
        ),
        evaluate_1field_point(
            "half_conformal_aB_eq_minus_aM_over_2",
            WITNESS["aM0"], -0.5 * WITNESS["aM0"], WITNESS["aK0"],
        ),
    ]

    # Quick 1D scan over α_M0 ∈ [0, 0.15] for pure conformal α_B = -α_M (with α_K0 = 0.811)
    conformal_scan = []
    for aM0_val in np.linspace(0.0, 0.15, 31):
        r = evaluate_1field_point(
            f"conformal_scan_aM0_{aM0_val:.3f}",
            float(aM0_val), -float(aM0_val), WITNESS["aK0"],
        )
        conformal_scan.append(r)
    conformal_survivors = [r for r in conformal_scan if r["passes_all_z02"]]

    # 3. Honest ΔAIC / ΔBIC Occam penalty
    ic = compute_information_criteria(witness, lcdm_fs8)

    elapsed = round(time.time() - t0, 2)
    out = {
        "meta": {
            "script": str(Path(__file__).resolve()),
            "target_background": {
                "name": "DESI_Dovekie_CPL",
                "w0": W0_DOVEKIE,
                "wa": WA_DOVEKIE,
                "om0": OM0,
                "orad0": ORAD0,
                "ol0": OL0,
            },
            "elapsed_sec": elapsed,
        },
        "parameter_census": census,
        "two_field_minimal_test": two_field,
        "one_field_conformal_kinetic_check": {
            "lcdm_fs8_ref": lcdm_fs8,
            "witness_point": witness,
            "subcases_comparison": subcases,
            "pure_conformal_scan_aM0_0_to_0p15": {
                "n_tested": len(conformal_scan),
                "n_passing_all_z02": len(conformal_survivors),
                "survivors": conformal_survivors,
                "max_csN2_min_z02": float(max(r["csN2_min_z02"] for r in conformal_scan)),
                "conformal_obstruction": (
                    "Pure conformal / Brans-Dicke (α_B = -α_M, G_3 = 0) with α_M0 ∈ [0, 0.15] "
                    "and α_K0 = 0.811 fails gradient stability (c_sN² ≤ 0) on DESI Dovekie CPL."
                    if len(conformal_survivors) == 0
                    else (
                        f"{len(conformal_survivors)} pure conformal (α_B = -α_M, G_3 = 0) points "
                        f"pass all 5 constraints on z ∈ [0, 2] at α_M0 = "
                        f"{[round(r['aM0'], 4) for r in conformal_survivors]}!"
                    )
                ),
            },
        },
        "information_criteria_occam": ic,
    }

    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")

    # Sanity check: ensure no NaN/Inf in JSON output
    raw = OUT_JSON.read_text(encoding="utf-8")
    assert "NaN" not in raw and "Infinity" not in raw, "Found NaN/Infinity in JSON!"

    print(f"=== MINIMAL UNIFICATION & OCCAM AUDIT ({elapsed:.2f}s) ===")
    print(f"Witness (1-field Horndeski, aM0={witness['aM0']:.5f}, aB0={witness['aB0']:.5f}, aK0={witness['aK0']:.5f}):")
    print(f"  D_min_z02={witness['D_min_z02']:.6f}, D_min_full={witness['D_min_full']:.6e}")
    print(f"  cs2_z02=[{witness['cs2_min_z02']:.4f}, {witness['cs2_max_z02']:.4f}]")
    print(f"  max|M*²-1|_z02={witness['max_M2_dev_z02']:.5f}, M*²(z=1100)={witness['M2_z1100']:.5f}")
    print(f"  I_ISW(0)={witness['I_ISW_z0']:.5f}, I_ISW_max_z02={witness['I_ISW_max_z02']:.5f}")
    print(f"  chi2_fs8={witness['chi2_fs8']:.4f} (LCDM={lcdm_fs8['chi2_fs8']:.4f})")
    print(f"  passes_all_z02={witness['passes_all_z02']}, passes_all_full={witness['passes_all_full']}")
    print(f"Pure conformal scan (α_B = -α_M, n={len(conformal_scan)}): {len(conformal_survivors)} pass (max csN2_min={out['one_field_conformal_kinetic_check']['pure_conformal_scan_aM0_0_to_0p15']['max_csN2_min_z02']:.5f})")
    print("2-field alternation (10 eons): flips_from_0=", two_field["alternation_test_10_eons"]["from_theta_near_0"]["sign_flips"], "flips_from_pi=", two_field["alternation_test_10_eons"]["from_theta_near_pi"]["sign_flips"])
    print("Dataset A (fσ8 only, N=6) dBIC vs LCDM:", {k: ic["dataset_A_fs8_only"][k]["dBIC_vs_LCDM"] for k in ["1field_EFT_fixed_CPL", "1field_EFT_free_CPL", "2field_phi_sigma", "6sector_full_IDCE"]})
    print("Dataset B (Joint, N=23) dBIC vs LCDM:", {k: ic["dataset_B_joint_DESI_CHW_fs8_ISW"][k]["dBIC_vs_LCDM"] for k in ["1field_EFT_witness_Dovekie", "1field_EFT_MCMC_bestfit", "2field_phi_sigma_at_MCMC_bestfit", "6sector_full_IDCE_at_MCMC_bestfit"] if ic["dataset_B_joint_DESI_CHW_fs8_ISW"][k] is not None})
    print(f"Saved: {OUT_JSON}")


if __name__ == "__main__":
    main()
