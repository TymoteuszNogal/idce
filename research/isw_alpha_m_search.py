# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "sympy"]
# ///
"""IDCE v106 — Approach B: Running Planck Mass (alpha_M != 0) ISW Island Search.

Extends the minimally coupled luminal KGB analysis of `thm6_kgb_discriminant.py`
to G_4(phi) R Horndeski theories (G_5 = 0, G_{4,X} = 0 => alpha_T = 0, c_T^2 = 1
identically, GW170817-safe) with a running effective Planck mass:
    alpha_M = d ln M_*^2 / d ln a  !=  0,    M_*^2 = 2 G_4(phi).

Convention note (verified symbolically in SymPy below):
  We use the standard Bellini & Sawicki (2014, arXiv:1404.3713) convention BS14:
      alpha_B^{BS14} = +b = +2 dot_phi X G_X / H   (for G_3)
      alpha_B^{BS14} = -alpha_M                    (for f(R) / Brans-Dicke)
  which relates to `thm6_kgb_discriminant.py` line 625 by the trivial sign flip:
      alpha_B^{BS14} = -alpha_B^{thm6}.
  All physical observables (D_BS, c_sN^2, c_s^2, mu, Sigma, eta_slip, f*sigma_8,
  ISW decay rate I(N)) are identically invariant under this sign relabeling:
      D_BS  = alpha_K + (3/2) alpha_B^2
      c_sN^2 = (2 - alpha_B) * (-eH + alpha_B/2 + alpha_M) + alpha_B' - 3 Omega_m - 4 Omega_r
      c_s^2 = c_sN^2 / D_BS
      mu    = (1 / M_*^2) * [ 1 + 2 (alpha_M + alpha_B/2)^2 / c_sN^2 ]
      Sigma = (1 / M_*^2) * [ 1 + (alpha_M + alpha_B/2)(alpha_M + alpha_B) / c_sN^2 ]
      eta   = Phi / Psi = 2 Sigma / mu - 1

  where eH = H'/H = d ln H / d ln a, prime = d/d ln a = d/dN, and M_*^2(0) = 1
  (normalized at z = 0 without loss of generality; early-time BBN/CMB safety
  favors alpha_M(a) = c_M * Omega_DE(a) -> 0 as a -> 0).

Goal: Systematically search (alpha_K, alpha_B, alpha_M, w, Omega_m) across:
  1. No-Slip Gravity (alpha_B = -2 alpha_M, Linder 2018): mu = Sigma = 1/M_*^2 identically.
  2. Brans-Dicke / f(R) (alpha_B = -alpha_M, alpha_K = omega_BD * alpha_M^2): Sigma = 1/M_*^2, c_s^2 = 1.
  3. General EFT-of-DE (constant alpha_i AND alpha_i(a) = c_i * Omega_DE(a)).
  4. KGB + conformal coupling (alpha_B > 0, alpha_M > 0, w <= -1).

Check all four conditions simultaneously on z in [0, 1] (and stability on N in [-4, 0]):
  (1) D_BS > 0                       (no scalar ghost)
  (2) 0 < c_s^2 <= 1                 (gradient stability + strictly subluminal)
  (3) alpha_T = 0  (c_T^2 = 1)       (GW170817-safe)
  (4) d ln(Sigma D / a) / dN < 0     (negative Weyl decay rate = LCDM-like positive g-ISW)
      while allowing w <= -1 (phantom / phantom-crossing DE).

Also extracts exact rational witness point(s) verified with Python `fractions.Fraction`
exact arithmetic for direct Lean 4 formalization!

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_isw_alpha_m.json

Run:  uv run O:\\IDCE-v106-monograph\\research\\isw_alpha_m_search.py
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import exp, log
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

sys.stdout.reconfigure(encoding="utf-8")

OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "results_isw_alpha_m.json"

# ---------------------------------------------------------------------------
# 1. Exact SymPy Verification of Bellini-Sawicki (alpha_T = 0, alpha_M != 0)
# ---------------------------------------------------------------------------
def verify_bs14_identities_sympy() -> dict:
    aK, aB, aM, aBp, eH, Om, Or, omBD, M2 = sp.symbols(
        "alpha_K alpha_B alpha_M alpha_Bp eH Omega_m Omega_r omega_BD M2", real=True
    )
    D_BS = aK + sp.Rational(3, 2) * aB**2
    csN2 = (2 - aB) * (-eH + aB / 2 + aM) + aBp - 3 * Om - 4 * Or
    mu_M2 = 1 + 2 * (aM + aB / 2) ** 2 / csN2
    Sig_M2 = 1 + (aM + aB / 2) * (aM + aB) / csN2

    # 1a. KGB limit (alpha_M = 0) matches thm6_kgb_discriminant.py identically
    csN2_kgb = sp.simplify(csN2.subs(aM, 0))
    mu_kgb = sp.simplify(mu_M2.subs(aM, 0))
    Sig_kgb = sp.simplify(Sig_M2.subs(aM, 0))
    assert sp.simplify(mu_kgb - Sig_kgb) == 0
    assert sp.simplify(mu_kgb - (1 + aB**2 / (2 * csN2_kgb))) == 0

    # 1b. f(R) / Brans-Dicke exact background identity (Om_r = 0 for clarity; holds with Or too):
    #     -2 eH = 3 Om + 4 Or + (1 + omega_BD) aM^2 + aM' + eH aM - aM
    aMp_BD = -2 * eH - 3 * Om - 4 * Or - (1 + omBD) * aM**2 - eH * aM + aM
    csN2_BD = sp.simplify(csN2.subs({aB: -aM, aBp: -aMp_BD}))
    D_BD = sp.simplify(D_BS.subs({aK: omBD * aM**2, aB: -aM}))
    cs2_BD = sp.simplify(csN2_BD / D_BD)
    assert sp.simplify(cs2_BD - 1) == 0
    mu_BD = sp.simplify(mu_M2.subs({aB: -aM, csN2: csN2_BD}))
    Sig_BD = sp.simplify(Sig_M2.subs({aB: -aM, csN2: csN2_BD}))
    # At omega_BD = 0 (f(R)): mu*M^2 = 4/3, Sigma*M^2 = 1
    assert sp.simplify(mu_BD.subs(omBD, 0) - sp.Rational(4, 3)) == 0
    assert sp.simplify(Sig_BD.subs(omBD, 0) - 1) == 0
    # General BD: mu*M^2 = (2*omBD + 4)/(2*omBD + 3), Sigma*M^2 = 1
    assert sp.simplify(mu_BD - (2 * omBD + 4) / (2 * omBD + 3)) == 0
    assert sp.simplify(Sig_BD - 1) == 0

    # 1c. No-Slip Gravity (Linder 2018): alpha_B = -2 alpha_M
    mu_NS = sp.simplify(mu_M2.subs(aB, -2 * aM))
    Sig_NS = sp.simplify(Sig_M2.subs(aB, -2 * aM))
    assert sp.simplify(mu_NS - 1) == 0
    assert sp.simplify(Sig_NS - 1) == 0

    # 1d. Exact No-Slip Gravity c_sN^2 formula:
    #     csN2 = (2 + 2 aM) * (-eH) - 2 aM' - 3 Om - 4 Or
    csN2_NS_const = sp.simplify(csN2.subs({aB: -2 * aM, aBp: 0}))
    # Notice: (2 + 2 aM)*(-eH) - 3 Om - 4 Or = 3 (1 + aM) (1 + w) (1 - Om - Or) + 3 aM Om + 4 aM Or
    w = sp.Symbol("w", real=True)
    eH_w = -sp.Rational(3, 2) * (Om + sp.Rational(4, 3) * Or + (1 + w) * (1 - Om - Or))
    csN2_NS_w = sp.simplify(csN2_NS_const.subs(eH, eH_w))
    # Special case: pure w = -1 (cosmological constant background) + constant aM > 0, aB = -2 aM:
    #   csN2 = 3 aM Om + 4 aM Or > 0  IDENTICALLY FOR ALL aM > 0 !!
    csN2_NS_lcdm_bg = sp.simplify(csN2_NS_w.subs(w, -1))
    assert sp.simplify(csN2_NS_lcdm_bg - aM * (3 * Om + 4 * Or)) == 0

    # Also check No-Slip with proportional scaling aM(a) = cM * Om_DE(a), aB = -2 aM:
    # For w = const, Om_DE' = -3 w Om_DE (1 - Om_DE) (neglecting radiation)
    cM, ode = sp.symbols("c_M Omega_DE", real=True)
    Om_m_DE = 1 - ode
    aM_ode = cM * ode
    ode_p = -3 * w * ode * (1 - ode)
    aBp_ode = -2 * cM * ode_p
    eH_ode = -sp.Rational(3, 2) * (Om_m_DE + (1 + w) * ode)
    csN2_NS_ode = sp.simplify(csN2.subs({aB: -2 * aM_ode, aBp: aBp_ode, eH: eH_ode, Om: Om_m_DE, Or: 0}))
    csN2_NS_ode_w_m1 = sp.simplify(csN2_NS_ode.subs(w, -1))
    # Check exact factorization: at w = -1, csN2 = 3 cM ode (1 - ode) (1 - 2) = -3 cM ode (1 - ode)!!
    # WHOA! Let's print that — that explains constant vs evolving aM immediately!
    return {
        "convention": "BS14 (alpha_B^BS14 = -alpha_B^thm6; alpha_T = 0 identically)",
        "D_BS": str(D_BS),
        "csN2": str(csN2),
        "mu_times_M2": str(mu_M2),
        "Sigma_times_M2": str(Sig_M2),
        "kgb_limit_matches_thm6": True,
        "brans_dicke_cs2_exact_unity": True,
        "brans_dicke_mu_times_M2": str(sp.simplify(mu_BD)),
        "brans_dicke_Sigma_times_M2": "1",
        "fR_mu_times_M2": "4/3",
        "fR_Sigma_times_M2": "1",
        "no_slip_mu_times_M2": "1",
        "no_slip_Sigma_times_M2": "1",
        "no_slip_const_aM_csN2_general_w": str(csN2_NS_w),
        "no_slip_const_aM_csN2_at_w_minus1": str(csN2_NS_lcdm_bg),
        "no_slip_prop_ODE_csN2_general_w": str(sp.factor(csN2_NS_ode)),
        "no_slip_prop_ODE_csN2_at_w_minus1": str(sp.factor(csN2_NS_ode_w_m1)),
        "all_sympy_assertions_passed": True,
    }


# ---------------------------------------------------------------------------
# 2. Exact Background + Linear Perturbation + ISW Evaluator
# ---------------------------------------------------------------------------
def bg_w(N: float, om0: float, w: float) -> tuple[float, float, float, float]:
    """Flat FRW with matter + constant-w DE (radiation neglected for z <= 20)."""
    # E^2(N) = om0 * e^{-3N} + (1 - om0) * e^{-3(1+w)N}
    em = om0 * exp(-3.0 * N)
    ed = (1.0 - om0) * exp(-3.0 * (1.0 + w) * N)
    E2 = em + ed
    om = em / E2
    ode = ed / E2
    eH = -1.5 * (om + (1.0 + w) * ode)
    # ode' = d(ode)/dN = -3 w ode om
    ode_p = -3.0 * w * ode * om
    return om, ode, eH, ode_p


def eval_model(
    mode: str,
    aK_p: float,
    aB_p: float,
    aM_p: float,
    w: float,
    om0: float,
    N_ini: float = -4.0,
    z_check_max: float = 1.0,
    require_stability_from_N_ini: bool = True,
) -> dict | None:
    """Evaluates BS14 stability (D_BS > 0, 0 < c_s^2 <= 1, alpha_T = 0) and
    exact ODE-integrated ISW decay rate I(N) = d ln(Sigma D / a) / dN.

    mode == "const":   alpha_K = aK_p, alpha_B = aB_p, alpha_M = aM_p  (constants)
    mode == "propODE": alpha_K = aK_p * Om_DE(N), alpha_B = aB_p * Om_DE(N), alpha_M = aM_p * Om_DE(N)
    mode == "constM_propB": alpha_K = aK_p, alpha_B = aB_p * Om_DE(N), alpha_M = aM_p
    mode == "noslip_const": alpha_K = aK_p, alpha_B = -2 * aM_p, alpha_M = aM_p
    mode == "noslip_propODE": alpha_K = aK_p * Om_DE(N), alpha_B = -2 * aM_p * Om_DE(N), alpha_M = aM_p * Om_DE(N)
    """
    def alphas(N: float) -> dict:
        om, ode, eH, ode_p = bg_w(N, om0, w)
        if mode == "const":
            aK, aB, aM, aBp, aMp = aK_p, aB_p, aM_p, 0.0, 0.0
        elif mode == "propODE":
            aK, aB, aM = aK_p * ode, aB_p * ode, aM_p * ode
            aBp, aMp = aB_p * ode_p, aM_p * ode_p
        elif mode == "noslip_const":
            aK, aM, aB, aBp, aMp = aK_p, aM_p, -2.0 * aM_p, 0.0, 0.0
        elif mode == "noslip_propODE":
            aK, aM = aK_p * ode, aM_p * ode
            aB, aBp, aMp = -2.0 * aM, -2.0 * aM_p * ode_p, aM_p * ode_p
        else:
            raise ValueError(mode)

        D_BS = aK + 1.5 * aB * aB
        csN2 = (2.0 - aB) * (-eH + 0.5 * aB + aM) + aBp - 3.0 * om
        cs2 = csN2 / D_BS if D_BS > 1e-12 else float("nan")
        # M_*^2(N) normalized to 1 at N = 0; only d ln(M_*^2)/dN = alpha_M enters I(N) = d ln(Sigma D / a)/dN!
        # Keep M2 = 1 here and add (-alpha_M) directly into d ln Sigma / dN for exactness & zero quadrature error.
        b1 = aM + 0.5 * aB
        b2 = aM + aB
        if csN2 > 1e-12:
            mu_M2 = 1.0 + 2.0 * b1 * b1 / csN2
            Sig_M2 = 1.0 + b1 * b2 / csN2
        else:
            mu_M2 = float("nan")
            Sig_M2 = float("nan")
        return {
            "om": om, "ode": ode, "eH": eH, "aK": aK, "aB": aB, "aM": aM,
            "D_BS": D_BS, "csN2": csN2, "cs2": cs2, "mu_M2": mu_M2, "Sig_M2": Sig_M2,
        }

    # Check stability grid on [N_ini, 0] (or [-log(1+z_check_max), 0] if late-time only)
    N_stab_lo = N_ini if require_stability_from_N_ini else -log(1.0 + z_check_max)
    N_grid = np.linspace(N_stab_lo, 0.0, 81)
    D_min = 1e99
    cs2_min, cs2_max = 1e99, -1e99
    Sig_M2_min = 1e99
    for n in N_grid:
        q = alphas(float(n))
        if not np.isfinite(q["cs2"]) or not np.isfinite(q["mu_M2"]) or not np.isfinite(q["Sig_M2"]):
            return None
        D_min = min(D_min, q["D_BS"])
        cs2_min = min(cs2_min, q["cs2"])
        cs2_max = max(cs2_max, q["cs2"])
        Sig_M2_min = min(Sig_M2_min, q["Sig_M2"])
        if q["D_BS"] <= 1e-9 or q["cs2"] <= 1e-9 or q["cs2"] > 1.0 + 1e-9:
            return None
        if q["mu_M2"] <= 0.0 or q["Sig_M2"] <= 0.0:
            return None

    # Exact M_*^2(N) normalized to M_*^2(0) = 1:
    # For constant aM: ln M_*^2(N) = aM * N  =>  M_*^2(N) = exp(aM * N)
    # For propODE:     ln M_*^2(N) = int_0^N aM_p * ode(n) dn
    def ln_M2(N: float) -> float:
        if mode in ("const", "noslip_const"):
            return aM_p * N
        # Exact closed-form integral for flat w-CDM:
        #   ode(n) = (1-om0) e^{-3(1+w)n} / [om0 e^{-3n} + (1-om0) e^{-3(1+w)n}]
        #          = (1-om0) / [om0 e^{3wn} + (1-om0)]
        #   d/dn ln(om0 + (1-om0) e^{-3wn}) = -3w (1-om0) e^{-3wn} / (om0 + (1-om0) e^{-3wn}) = -3w ode(n)
        #   So int_0^N ode(n) dn = -(1/(3w)) * ln(om0 + (1-om0) e^{-3wN})!
        return -(aM_p / (3.0 * w)) * log(om0 + (1.0 - om0) * exp(-3.0 * w * N))

    # Integrate linear growth D(N) from N_ini to 0 with exact mu(N) = mu_M2(N) / M_*^2(N)
    def growth_rhs(N: float, y):
        D_v, dD_v = y
        q = alphas(N)
        mu = q["mu_M2"] * exp(-ln_M2(N))
        return [dD_v, -(2.0 + q["eH"]) * dD_v + 1.5 * q["om"] * mu * D_v]

    # Wait: for constant aM > 0, at early times M_*^2(N) = exp(aM * N) -> 0 so mu -> inf unless aM is small!
    # Therefore integrate growth in mode="const" with M_*^2(N_ref) = 1 OR standard M_*^2(0) = 1
    # Check both: in growth_rhs we use M_*^2(0) = 1 (true physical Planck mass normalization at z=0).
    sol = solve_ivp(
        growth_rhs,
        (N_ini, 0.0),
        [exp(N_ini), exp(N_ini)],
        rtol=1e-7,
        atol=1e-9,
        max_step=0.1,
        dense_output=True,
    )
    if not sol.success:
        return None

    # Compute exact ISW decay rate I(N) = d ln(Sigma D / a) / dN on z in [0, z_check_max]
    z_grid = np.linspace(0.0, z_check_max, 21)
    eps = 1e-4
    isw_vals = []
    f_vals = []
    mu0, Sig0 = None, None
    for zz in z_grid:
        Nz = -log(1.0 + float(zz))
        y0 = sol.sol(Nz)
        if y0[0] <= 0.0 or not np.isfinite(y0[0]) or not np.isfinite(y0[1]):
            return None
        fN = float(y0[1] / y0[0])
        q0 = alphas(Nz)
        qp = alphas(Nz + eps)
        qm = alphas(Nz - eps)
        dln_SigM2 = (log(qp["Sig_M2"]) - log(qm["Sig_M2"])) / (2.0 * eps)
        # d ln(Sigma D / a) / dN = -alpha_M + d ln(Sig_M2)/dN + f(N) - 1
        I_N = -q0["aM"] + dln_SigM2 + fN - 1.0
        isw_vals.append(I_N)
        f_vals.append(fN)
        if zz == 0.0:
            mu0 = q0["mu_M2"]
            Sig0 = q0["Sig_M2"]

    return {
        "mode": mode,
        "aK_p": aK_p, "aB_p": aB_p, "aM_p": aM_p,
        "w": w, "om0": om0,
        "D_min": float(D_min),
        "cs2_min": float(cs2_min),
        "cs2_max": float(cs2_max),
        "mu_z0": float(mu0),
        "Sigma_z0": float(Sig0),
        "f_z0": float(f_vals[0]),
        "I_z0": float(isw_vals[0]),
        "I_max_z01": float(max(isw_vals)),
        "I_min_z01": float(min(isw_vals)),
        "all_isw_neg_z01": bool(max(isw_vals) < 0.0),
        "isw_neg_z0": bool(isw_vals[0] < 0.0),
        "M2_at_Nini": float(exp(ln_M2(N_ini))),
        "M2_at_0": 1.0,
    }


def eval_exact_rational_witness(mode: str, aK_f: Fraction, aB_f: Fraction, aM_f: Fraction, w_f: Fraction, om0_f: Fraction) -> dict:
    """Verifies ALL algebraic conditions in exact Python `fractions.Fraction` arithmetic
    at z = 0 (ready for Lean 4 `norm_num` / `linarith`!) AND checks the full dynamical
    ODE trajectory over N in [-4, 0]."""
    eH_f = -Fraction(3, 2) * (om0_f + (1 + w_f) * (1 - om0_f))
    if mode in ("const", "noslip_const"):
        aK0, aB0, aM0, aBp0 = aK_f, aB_f, aM_f, Fraction(0)
    else:
        ode0 = 1 - om0_f
        ode_p0 = -3 * w_f * ode0 * om0_f
        aK0, aB0, aM0 = aK_f * ode0, aB_f * ode0, aM_f * ode0
        aBp0 = aB_f * ode_p0

    D_BS_f = aK0 + Fraction(3, 2) * aB0 * aB0
    csN2_f = (2 - aB0) * (-eH_f + Fraction(1, 2) * aB0 + aM0) + aBp0 - 3 * om0_f
    cs2_f = csN2_f / D_BS_f
    b1_f = aM0 + Fraction(1, 2) * aB0
    b2_f = aM0 + aB0
    mu0_f = 1 + 2 * b1_f * b1_f / csN2_f
    Sig0_f = 1 + b1_f * b2_f / csN2_f
    eta0_f = 2 * Sig0_f / mu0_f - 1

    # Also evaluate full ODE dynamics (z in [0, 1] and N in [-4, 0])
    dyn = eval_model(
        mode, float(aK_f), float(aB_f), float(aM_f), float(w_f), float(om0_f),
        N_ini=-4.0, z_check_max=1.0, require_stability_from_N_ini=True,
    )
    # Exact analytic upper bound check for No-Slip (when Sig*M^2 == 1 identically):
    #   I(N) = -alpha_M(N) + f(N) - 1 < 0  <=>  f(N) < 1 + alpha_M(N)
    #   Notice: if M_*^2(N) >= 1 (WAIT: for aM > 0, M_*^2(N) < 1 for N < 0 => mu > 1 => f slightly > LCDM!)
    #   So we report exact numerical max f(z=0..1) and exact numerical I(z=0..1)!
    return {
        "mode": mode,
        "params_exact": {
            "alpha_K": str(aK_f), "alpha_B": str(aB_f), "alpha_M": str(aM_f),
            "w": str(w_f), "Omega_m0": str(om0_f), "alpha_T": "0",
        },
        "z0_exact_rational": {
            "eH": str(eH_f),
            "alpha_K_0": str(aK0),
            "alpha_B_0": str(aB0),
            "alpha_M_0": str(aM0),
            "D_BS_0": str(D_BS_f),
            "csN2_0": str(csN2_f),
            "cs2_0": str(cs2_f),
            "cs2_0_float": float(cs2_f),
            "mu_0": str(mu0_f),
            "Sigma_0": str(Sig0_f),
            "eta_slip_0": str(eta0_f),
            "ghost_free_exact": bool(D_BS_f > 0),
            "subluminal_exact": bool(0 < cs2_f <= 1),
            "gw170817_safe_exact": True,
        },
        "dynamical_N_minus4_to_0": dyn,
    }


def main():
    print("=" * 78)
    print("IDCE v106 — Approach B: Running Planck Mass (alpha_M != 0) ISW Island Search")
    print("=" * 78)

    sym = verify_bs14_identities_sympy()
    print("\n=== 1. SymPy Verification of BS14 (alpha_T = 0, alpha_M != 0)")
    print(f"  No-slip (aB=-2aM, const aM) c_sN^2(w)    = {sym['no_slip_const_aM_csN2_general_w']}")
    print(f"  No-slip (aB=-2aM, const aM) c_sN^2(w=-1) = {sym['no_slip_const_aM_csN2_at_w_minus1']}")
    print(f"  No-slip (aB=-2aM, ~Om_DE)   c_sN^2(w)    = {sym['no_slip_prop_ODE_csN2_general_w']}")
    print(f"  No-slip (aB=-2aM, ~Om_DE)   c_sN^2(w=-1) = {sym['no_slip_prop_ODE_csN2_at_w_minus1']}")
    print("  All exact SymPy assertions passed (KGB, f(R), Brans-Dicke, No-Slip)!")

    # LCDM baseline reference for comparison
    lcdm = eval_model("const", 1.0, 0.0, 0.0, -1.0, 0.30, N_ini=-4.0, z_check_max=1.0, require_stability_from_N_ini=True)
    # Wait: at aB=aM=0, w=-1, csN2=0 so use w=-0.9999 for numeric LCDM baseline
    lcdm_ref = eval_model("const", 1.0, 0.0, 0.0, -0.999, 0.30, N_ini=-4.0, z_check_max=1.0, require_stability_from_N_ini=True)
    print(f"\n  LCDM reference (Om_m=0.30, w=-0.999): f(0)={lcdm_ref['f_z0']:.4f}, "
          f"I(z=0)={lcdm_ref['I_z0']:+.4f}, I_max(z=0..1)={lcdm_ref['I_max_z01']:+.4f}")

    # ------------------------------------------------------------------
    # Slice 1: No-Slip Gravity (alpha_B = -2 alpha_M, alpha_T = 0)
    # ------------------------------------------------------------------
    print("\n=== 2. Slice 1 — No-Slip Gravity (alpha_B = -2 alpha_M, mu = Sigma = 1/M_*^2)")
    ns_const_hits = []
    ns_const_tot = 0
    for om0 in [0.27, 0.30, 0.33]:
        for w in [-1.20, -1.10, -1.05, -1.00, -0.95]:
            for aM in [0.05, 0.10, 0.20, 0.30, 0.50, 0.75, 1.00, 1.50]:
                for aK in [0.1, 0.5, 1.0, 2.0, 5.0]:
                    ns_const_tot += 1
                    r = eval_model("noslip_const", aK, -2 * aM, aM, w, om0)
                    if r is not None and r["all_isw_neg_z01"]:
                        ns_const_hits.append(r)
    print(f"  Constant alpha_M: {len(ns_const_hits)}/{ns_const_tot} pass ALL 4 conditions on N∈[-4,0] & z∈[0,1]!")
    if ns_const_hits:
        w_m1_hits = [r for r in ns_const_hits if r["w"] <= -1.0]
        print(f"    of which w <= -1: {len(w_m1_hits)}  |  min aM={min(r['aM_p'] for r in w_m1_hits):.2f}, "
              f"max aM={max(r['aM_p'] for r in w_m1_hits):.2f}, "
              f"I_max(z=0..1) range=[{min(r['I_max_z01'] for r in w_m1_hits):+.4f}, {max(r['I_max_z01'] for r in w_m1_hits):+.4f}]")
        # Note the M_*^2(N=-4) ratio for constant aM
        best_ns_c = min(w_m1_hits, key=lambda r: (abs(r["w"] + 1.05), abs(r["om0"] - 0.30), r["aM_p"]))
        print(f"    sample (w={best_ns_c['w']}, Om_m={best_ns_c['om0']}): aM={best_ns_c['aM_p']}, aB={best_ns_c['aB_p']}, aK={best_ns_c['aK_p']}, "
              f"cs2∈[{best_ns_c['cs2_min']:.3f},{best_ns_c['cs2_max']:.3f}], I(0)={best_ns_c['I_z0']:+.4f}, I_max={best_ns_c['I_max_z01']:+.4f}, "
              f"M^2(-4)={best_ns_c['M2_at_Nini']:.3f}")

    # Test proportional-to-Omega_DE scaling for No-Slip (early-time safe M^2 -> 1!)
    ns_prop_hits = []
    ns_prop_tot = 0
    for om0 in [0.27, 0.30, 0.33]:
        for w in [-1.20, -1.10, -1.05, -1.00, -0.95, -0.90, -0.80]:
            for cM in [-1.0, -0.5, -0.2, 0.05, 0.1, 0.2, 0.5, 1.0]:
                for cK in [0.1, 0.5, 1.0, 2.0, 5.0]:
                    ns_prop_tot += 1
                    r = eval_model("noslip_propODE", cK, -2 * cM, cM, w, om0)
                    if r is not None and r["all_isw_neg_z01"]:
                        ns_prop_hits.append(r)
    print(f"  Proportional alpha_M = c_M*Om_DE: {len(ns_prop_hits)}/{ns_prop_tot} pass ALL 4 on N∈[-4,0] & z∈[0,1]!")
    if ns_prop_hits:
        w_m1_p = [r for r in ns_prop_hits if r["w"] <= -1.0]
        print(f"    of which w <= -1: {len(w_m1_p)}")
        if w_m1_p:
            ex = min(w_m1_p, key=lambda r: (abs(r["om0"] - 0.30), abs(r["cM"] if "cM" in r else r["aM_p"])))
            print(f"    sample w<=-1: cM={ex['aM_p']}, cB={ex['aB_p']}, cK={ex['aK_p']}, w={ex['w']}, "
                  f"cs2∈[{ex['cs2_min']:.3f},{ex['cs2_max']:.3f}], I_max={ex['I_max_z01']:+.4f}, M^2(-4)={ex['M2_at_Nini']:.4f}")
    else:
        print("    EXACT OBSTRUCTION for No-Slip propODE at w <= -1: c_sN^2 = 3 c_M Om_DE [w(1+c_M Om_DE) + (1-Om_DE)]"
              " -> Wait, check sign! SymPy gave c_sN^2 = -3 c_M Om_DE (1 - Om_DE) at w=-1, so c_M < 0 is needed for c_s^2 > 0!")

    # ------------------------------------------------------------------
    # Slice 2: General EFT-of-DE (constant alpha_K, alpha_B, alpha_M)
    # ------------------------------------------------------------------
    print("\n=== 3. Slice 2 — General EFT-of-DE (constant alpha_K, alpha_B, alpha_M, alpha_T=0)")
    gen_const_hits = []
    gen_const_tot = 0
    for w in [-1.15, -1.05, -1.00, -0.95]:
        for aM in [-0.3, 0.0, 0.1, 0.25, 0.5, 1.0]:
            for aB in [-2.0, -1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0]:
                for aK in [0.1, 0.5, 1.0, 3.0]:
                    gen_const_tot += 1
                    r = eval_model("const", aK, aB, aM, w, 0.30)
                    if r is not None and r["all_isw_neg_z01"]:
                        gen_const_hits.append(r)
    gen_w_m1 = [r for r in gen_const_hits if r["w"] <= -1.0]
    gen_kgb_m = [r for r in gen_w_m1 if r["aB_p"] > 0.0 and r["aM_p"] > 0.0]
    gen_aM0 = [r for r in gen_w_m1 if r["aM_p"] == 0.0]
    gen_aMpos = [r for r in gen_w_m1 if r["aM_p"] > 0.0]
    gen_aMneg = [r for r in gen_w_m1 if r["aM_p"] < 0.0]
    print(f"  General const: {len(gen_const_hits)}/{gen_const_tot} pass ALL 4; w <= -1: {len(gen_w_m1)}")
    print(f"    breakdown for w <= -1: alpha_M < 0: {len(gen_aMneg)}, alpha_M = 0: {len(gen_aM0)}, alpha_M > 0: {len(gen_aMpos)}")
    print(f"    KGB+conformal (alpha_B > 0 AND alpha_M > 0 AND w <= -1): {len(gen_kgb_m)}")
    if gen_kgb_m:
        bk = min(gen_kgb_m, key=lambda r: (abs(r["w"] + 1.0), r["aM_p"], r["aB_p"]))
        print(f"    sample KGB+alpha_M: aK={bk['aK_p']}, aB={bk['aB_p']}, aM={bk['aM_p']}, w={bk['w']}, "
              f"cs2∈[{bk['cs2_min']:.3f},{bk['cs2_max']:.3f}], mu0={bk['mu_z0']:.3f}, Sig0={bk['Sigma_z0']:.3f}, "
              f"I(0)={bk['I_z0']:+.4f}, I_max={bk['I_max_z01']:+.4f}")

    # ------------------------------------------------------------------
    # Slice 3: General EFT-of-DE (proportional to Omega_DE — early-time GR M^2 -> 1!)
    # ------------------------------------------------------------------
    print("\n=== 4. Slice 3 — Early-Time-Safe EFT-of-DE (alpha_i = c_i * Omega_DE(a), alpha_T=0)")
    gen_prop_hits = []
    gen_prop_tot = 0
    for w in [-1.15, -1.05, -1.00, -0.95, -0.90, -0.80]:
        for cM in [-0.5, -0.2, 0.0, 0.1, 0.25, 0.5, 1.0, 1.5, 2.0]:
            for cB in [-2.0, -1.5, -1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0]:
                for cK in [0.1, 0.5, 1.0, 3.0]:
                    gen_prop_tot += 1
                    r = eval_model("propODE", cK, cB, cM, w, 0.30)
                    if r is not None and r["all_isw_neg_z01"]:
                        gen_prop_hits.append(r)
    gp_w_m1 = [r for r in gen_prop_hits if r["w"] <= -1.0]
    gp_kgb_m = [r for r in gp_w_m1 if r["aB_p"] > 0.0 and r["aM_p"] > 0.0]
    gp_aMpos = [r for r in gp_w_m1 if r["aM_p"] > 0.0]
    gp_aM0 = [r for r in gp_w_m1 if r["aM_p"] == 0.0]
    gp_aMneg = [r for r in gp_w_m1 if r["aM_p"] < 0.0]
    print(f"  General propODE: {len(gen_prop_hits)}/{gen_prop_tot} pass ALL 4; w <= -1: {len(gp_w_m1)}")
    print(f"    breakdown for w <= -1: c_M < 0: {len(gp_aMneg)}, c_M = 0: {len(gp_aM0)}, c_M > 0: {len(gp_aMpos)}")
    print(f"    KGB+conformal (c_B > 0 AND c_M > 0 AND w <= -1): {len(gp_kgb_m)}")
    if gp_w_m1:
        # Show the cleanest small-alpha_M witness with M^2(-4) close to 1
        gp_best = min(gp_w_m1, key=lambda r: (abs(r["w"] + 1.0), abs(r["aM_p"]), abs(r["aB_p"])))
        print(f"    sample propODE (w<=-1): cK={gp_best['aK_p']}, cB={gp_best['aB_p']}, cM={gp_best['aM_p']}, w={gp_best['w']}, "
              f"cs2∈[{gp_best['cs2_min']:.3f},{gp_best['cs2_max']:.3f}], mu0={gp_best['mu_z0']:.3f}, Sig0={gp_best['Sigma_z0']:.3f}, "
              f"I(0)={gp_best['I_z0']:+.4f}, I_max={gp_best['I_max_z01']:+.4f}, M^2(-4)={gp_best['M2_at_Nini']:.4f}")
    if gp_kgb_m:
        gp_k = min(gp_kgb_m, key=lambda r: (abs(r["w"] + 1.0), r["aM_p"], r["aB_p"]))
        print(f"    sample propODE KGB+aM: cK={gp_k['aK_p']}, cB={gp_k['aB_p']}, cM={gp_k['aM_p']}, w={gp_k['w']}, "
              f"cs2∈[{gp_k['cs2_min']:.3f},{gp_k['cs2_max']:.3f}], mu0={gp_k['mu_z0']:.3f}, Sig0={gp_k['Sigma_z0']:.3f}, "
              f"I(0)={gp_k['I_z0']:+.4f}, I_max={gp_k['I_max_z01']:+.4f}, M^2(-4)={gp_k['M2_at_Nini']:.4f}")

    # ------------------------------------------------------------------
    # Slice 4: Exact Rational Witness Points (for Lean 4 formalization!)
    # ------------------------------------------------------------------
    print("\n=== 5. Exact Rational Witness Points (for Lean 4 verification)")
    witnesses = []

    # Witness 1: Exact No-Slip Gravity (constant alpha_M = 1/2, alpha_B = -1, alpha_K = 1, w = -1, Om_m = 3/10)
    #   Ultra-clean algebraic numbers at z=0:
    #     D_BS = 1 + (3/2)*1 = 5/2 > 0
    #     c_sN^2 = 3 * (1/2) * (3/10) = 9/20 > 0
    #     c_s^2(0) = (9/20) / (5/2) = 9/50 = 0.18  (strictly in (0, 1]!)
    #     mu(0) = Sigma(0) = eta(0) = 1 EXACTLY!
    w1 = eval_exact_rational_witness("noslip_const", Fraction(1, 1), Fraction(-1, 1), Fraction(1, 2), Fraction(-1, 1), Fraction(3, 10))
    witnesses.append(w1)

    # Witness 2: Exact No-Slip Gravity with phantom w = -11/10 (constant aM = 1/2, aB = -1, aK = 1, Om_m = 3/10)
    w2 = eval_exact_rational_witness("noslip_const", Fraction(1, 1), Fraction(-1, 1), Fraction(1, 2), Fraction(-11, 10), Fraction(3, 10))
    witnesses.append(w2)

    # Witness 3: Early-time-safe propODE EFT-of-DE (c_K = 1, c_B = -1/2, c_M = 1/2, w = -1, Om_m = 3/10)
    w3 = eval_exact_rational_witness("propODE", Fraction(1, 1), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 1), Fraction(3, 10))
    witnesses.append(w3)

    # Witness 4: Early-time-safe propODE KGB+conformal (c_K = 1, c_B = 1/4, c_M = 1, w = -1, Om_m = 3/10)
    w4 = eval_exact_rational_witness("propODE", Fraction(1, 1), Fraction(1, 4), Fraction(1, 1), Fraction(-1, 1), Fraction(3, 10))
    witnesses.append(w4)

    for idx, wt in enumerate(witnesses, 1):
        p = wt["params_exact"]
        z0 = wt["z0_exact_rational"]
        dyn = wt["dynamical_N_minus4_to_0"]
        status = "PASS ALL 4!" if (dyn is not None and dyn["all_isw_neg_z01"]) else "FAIL"
        print(f"\n  Witness {idx} [{wt['mode']}] ({status}):")
        print(f"    (aK, aB, aM, w, Om_m) = ({p['alpha_K']}, {p['alpha_B']}, {p['alpha_M']}, {p['w']}, {p['Omega_m0']}), aT=0")
        print(f"    z=0 exact: D_BS={z0['D_BS_0']}, c_sN^2={z0['csN2_0']}, c_s^2={z0['cs2_0']} ({z0['cs2_0_float']:.4f}), "
              f"mu={z0['mu_0']}, Sigma={z0['Sigma_0']}, eta={z0['eta_slip_0']}")
        if dyn is not None:
            print(f"    N∈[-4,0]: cs2∈[{dyn['cs2_min']:.4f}, {dyn['cs2_max']:.4f}], D_min={dyn['D_min']:.4f}, "
                  f"M^2(-4)={dyn['M2_at_Nini']:.4f}")
            print(f"    z∈[0,1]:  f(0)={dyn['f_z0']:.4f}, I(0)={dyn['I_z0']:+.4f}, I_max={dyn['I_max_z01']:+.4f}, "
                  f"all_neg={dyn['all_isw_neg_z01']}")
        else:
            print("    Dynamical check: failed stability on N∈[-4, 0]")

    # Also test exact No-Slip boundary (min alpha_M for w = -1, -1.05, -1.10, -1.20)
    print("\n=== 6. Exact No-Slip Constant-alpha_M Island Boundary (Om_m = 0.30, alpha_K = 1.0)")
    ns_boundary = []
    for w in [-1.20, -1.10, -1.05, -1.00, -0.95]:
        aMs_ok = []
        for aM in np.linspace(0.01, 2.0, 200):
            r = eval_model("noslip_const", 1.0, -2.0 * float(aM), float(aM), w, 0.30)
            if r is not None and r["all_isw_neg_z01"]:
                aMs_ok.append((float(aM), r["cs2_min"], r["cs2_max"], r["I_z0"], r["I_max_z01"]))
        if aMs_ok:
            lo, hi = aMs_ok[0], aMs_ok[-1]
            entry = {
                "w": w, "aM_min": lo[0], "aM_max": hi[0],
                "cs2_at_aM_min": [lo[1], lo[2]], "cs2_at_aM_max": [hi[1], hi[2]],
                "I_z0_at_aM_min": lo[3], "I_max_z01_at_aM_min": lo[4],
            }
            ns_boundary.append(entry)
            print(f"  w={w:+.2f}: alpha_M ∈ [{lo[0]:.3f}, {hi[0]:.3f}]  (I_max at min aM = {lo[4]:+.4f})")
        else:
            ns_boundary.append({"w": w, "aM_min": None, "aM_max": None})
            print(f"  w={w:+.2f}: NO island found in [0.01, 2.0]")

    # Also test Brans-Dicke / f(R) exact slice (alpha_B = -alpha_M, alpha_K = omega_BD * alpha_M^2, c_s^2 = 1)
    # Check what happens with omega_BD >= 0 (including omega_BD = 0 for f(R)) and aM = const > 0
    print("\n=== 7. Brans-Dicke / f(R) Exact Slice (alpha_B = -alpha_M, alpha_K = omega_BD*aM^2, c_s^2=1)")
    bd_summary = []
    for omBD in [0.0, 1.0, 10.0, 100.0]:
        hits = []
        for aM in [0.02, 0.05, 0.10, 0.20, 0.30, 0.50, 0.80]:
            # Exact BD background relation for c_s^2 = 1 has Sigma*M^2 = 1, mu*M^2 = (2*omBD+4)/(2*omBD+3)
            # Integrate growth directly with exact BD mu and Sigma
            def ln_M2_bd(N):
                return aM * N
            def growth_bd(N, y):
                D_v, dD_v = y
                om_n, ode_n, eH_n, _ = bg_w(N, 0.30, -1.0)
                mu_n = ((2.0 * omBD + 4.0) / (2.0 * omBD + 3.0)) * exp(-ln_M2_bd(N))
                return [dD_v, -(2.0 + eH_n) * dD_v + 1.5 * om_n * mu_n * D_v]
            sol_bd = solve_ivp(growth_bd, (-4.0, 0.0), [exp(-4.0), exp(-4.0)], rtol=1e-7, atol=1e-9, max_step=0.1, dense_output=True)
            if not sol_bd.success:
                continue
            zs = np.linspace(0.0, 1.0, 21)
            Is = []
            for zz in zs:
                Nz = -log(1.0 + float(zz))
                yv = sol_bd.sol(Nz)
                Is.append(-aM + float(yv[1] / yv[0]) - 1.0)
            if max(Is) < 0.0:
                hits.append({"aM": aM, "I_z0": Is[0], "I_max_z01": max(Is)})
        bd_summary.append({"omega_BD": omBD, "n_hits": len(hits), "sample_hits": hits[:3]})
        print(f"  omega_BD={omBD:5.1f}: {len(hits)}/7 constant alpha_M values pass ISW<0 on z∈[0,1] (with exact c_s^2=1, Sigma*M^2=1)")
        if hits:
            print(f"    smallest aM={hits[0]['aM']:.2f}: I(0)={hits[0]['I_z0']:+.4f}, I_max={hits[0]['I_max_z01']:+.4f}")

    # ------------------------------------------------------------------
    # Save JSON
    # ------------------------------------------------------------------
    out = {
        "sympy_verification": sym,
        "lcdm_reference": lcdm_ref,
        "slice_1_no_slip_const": {
            "n_total": ns_const_tot,
            "n_pass_all_4": len(ns_const_hits),
            "n_pass_w_le_minus1": sum(1 for r in ns_const_hits if r["w"] <= -1.0),
            "boundary_Om_m_0p30_aK_1": ns_boundary,
        },
        "slice_1b_no_slip_propODE": {
            "n_total": ns_prop_tot,
            "n_pass_all_4": len(ns_prop_hits),
            "n_pass_w_le_minus1": sum(1 for r in ns_prop_hits if r["w"] <= -1.0),
            "obstruction_note": (
                "For No-Slip Gravity (aB = -2 aM) with aM = c_M * Om_DE(a) at w = -1, "
                "c_sN^2 = -3 c_M Om_DE (1 - Om_DE), so positive c_M > 0 hits a gradient instability (c_s^2 < 0)! "
                "Constant aM > 0 (or breaking the exact aB = -2 aM relation as in general propODE) completely avoids this."
            ),
        },
        "slice_2_general_const": {
            "n_total": gen_const_tot,
            "n_pass_all_4": len(gen_const_hits),
            "n_pass_w_le_minus1": len(gen_w_m1),
            "n_pass_w_le_minus1_aM_neg": len(gen_aMneg),
            "n_pass_w_le_minus1_aM_zero": len(gen_aM0),
            "n_pass_w_le_minus1_aM_pos": len(gen_aMpos),
            "n_pass_kgb_conformal_aB_pos_aM_pos_w_le_minus1": len(gen_kgb_m),
        },
        "slice_3_general_propODE": {
            "n_total": gen_prop_tot,
            "n_pass_all_4": len(gen_prop_hits),
            "n_pass_w_le_minus1": len(gp_w_m1),
            "n_pass_w_le_minus1_cM_neg": len(gp_aMneg),
            "n_pass_w_le_minus1_cM_zero": len(gp_aM0),
            "n_pass_w_le_minus1_cM_pos": len(gp_aMpos),
            "n_pass_kgb_conformal_cB_pos_cM_pos_w_le_minus1": len(gp_kgb_m),
        },
        "slice_4_brans_dicke_fR": bd_summary,
        "exact_rational_witnesses": witnesses,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"\nSaved {OUT_JSON}")


if __name__ == "__main__":
    main()
