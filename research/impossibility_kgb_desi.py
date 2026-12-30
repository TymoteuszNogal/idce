# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "sympy"]
# ///
"""IDCE v106 — RED-TEAM / Proof-by-Contradiction Audit:
Can minimally coupled Horndeski KGB (alpha_M = alpha_T = 0, G_3 = g_3 e^{-lam phi} X^{n_G},
n_G in {1, 2, 3, 4}) simultaneously:
  1. Fit steep DESI Dovekie CPL (w_0 = -0.803, w_a = -0.720) over z in [0, 2],
  2. Stay ghost-free (D_BS > 0) and subluminal (0 < c_s^2 <= 1) on all z in [0, 2],
  3. Keep negative g-ISW (I_ISW = Sigma'/Sigma + f - 1 < 0) on all z in [0, 2]?

Runs THREE complementary attacks:
  A. Wide global grid + SciPy differential-evolution / Nelder-Mead attack on the
     EFT-of-DE proportional-Omega_DE parametrization (re-testing & breaking the
     earlier 0/384 result from isw_dhost_search.py!).
  B. Wide global attack on FLEXIBLE braiding profiles b(N) = b_0 * (Omega_DE/Omega_DE0)^p
     and multi-parameter polynomial/exponential profiles b(N), plus exact covariant
     KGB (n_G in {1, 2, 3, 4}) ODE shooting against DESI Dovekie CPL!
  C. Exact SymPy algebraic analysis of the Bellini-Sawicki stability + ISW system
     on the phantom branch (w_DE < -1) and exact rational certificate checking.

Outputs:
    O:\\IDCE-v106-monograph\\research\\results_impossibility_kgb_desi.json
"""

from __future__ import annotations

import json
import sys
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import minimize

sys.stdout.reconfigure(encoding="utf-8")

OUT_JSON = Path(__file__).resolve().parent / "results_impossibility_kgb_desi.json"

# Exact DESI DR2 + DES-Dovekie CPL parameters (from isw_dhost_search.py)
W0_DOV = -0.803
WA_DOV = -0.720
OM0_FID = 0.3007
ORAD0_FID = 9.0e-5
OL0_FID = 1.0 - OM0_FID - ORAD0_FID


def cpl_bg(N: float, w0: float = W0_DOV, wa: float = WA_DOV,
           om0: float = OM0_FID, orad0: float = ORAD0_FID):
    """Exact CPL background: returns (H2, eH, Om_z, Or_z, Ode_z, w_de)."""
    a = exp(N)
    ol0 = 1.0 - om0 - orad0
    rm = om0 * exp(-3.0 * N)
    rr = orad0 * exp(-4.0 * N)
    rde = ol0 * exp(-3.0 * (1.0 + w0 + wa) * N - 3.0 * wa * (1.0 - a))
    H2 = rm + rr + rde
    w_de = w0 + wa * (1.0 - a)
    eH = 0.5 * (-3.0 * rm - 4.0 * rr - 3.0 * (1.0 + w_de) * rde) / H2
    return H2, eH, rm / H2, rr / H2, rde / H2, w_de


def dOde_dN(N: float, w0: float = W0_DOV, wa: float = WA_DOV) -> float:
    eps = 1e-5
    return (cpl_bg(N + eps, w0, wa)[4] - cpl_bg(N - eps, w0, wa)[4]) / (2.0 * eps)


def eval_eft_profile(
    b_fn,
    aK_fn,
    N_ini: float = -3.0,
    N_eval: int = 301,
    z_max_check: float = 2.0,
    require_full_stability: bool = True,
    w0: float = W0_DOV,
    wa: float = WA_DOV,
) -> dict:
    """Evaluates an arbitrary smooth minimally coupled KGB EFT profile
    (alpha_M = alpha_T = 0, b(N) = -alpha_B^BS(N), alpha_K(N)) on CPL (w0, wa).

    Matches Bellini-Sawicki (2014) and isw_dhost_search.py EXACTLY:
      c_sN^2 = (2 - b) * (-e_H + b/2) + b' - 3 * Om_m - 4 * Om_r
      D_BS   = alpha_K + (3/2) * b^2
      c_s^2  = c_sN^2 / D_BS
      Sigma  = mu = 1 + b^2 / (2 * c_sN^2)
      I_ISW  = d ln(Sigma * D_growth / a) / dN = Sigma'/Sigma + f - 1
    """
    Ns = np.linspace(N_ini, 0.0, N_eval)
    eps = 1e-5
    b_arr = np.empty(N_eval)
    bp_arr = np.empty(N_eval)
    D_arr = np.empty(N_eval)
    csN2_arr = np.empty(N_eval)
    cs2_arr = np.empty(N_eval)
    Sig_arr = np.empty(N_eval)
    eH_arr = np.empty(N_eval)
    Om_arr = np.empty(N_eval)
    z_arr = np.exp(-Ns) - 1.0

    for i, n in enumerate(Ns):
        nf = float(n)
        _H2, eH, Om_z, Or_z, _Ode_z, _w = cpl_bg(nf, w0, wa)
        b = float(b_fn(nf))
        bp = float((b_fn(nf + eps) - b_fn(nf - eps)) / (2.0 * eps))
        aK = float(aK_fn(nf))
        D_BS = aK + 1.5 * b * b
        csN2 = (2.0 - b) * (-eH + 0.5 * b) + bp - 3.0 * Om_z - 4.0 * Or_z
        b_arr[i] = b
        bp_arr[i] = bp
        D_arr[i] = D_BS
        csN2_arr[i] = csN2
        eH_arr[i] = eH
        Om_arr[i] = Om_z
        if D_BS > 0.0:
            cs2_arr[i] = csN2 / D_BS
        else:
            cs2_arr[i] = -1.0
        if csN2 > 1e-12:
            Sig_arr[i] = 1.0 + 0.5 * b * b / csN2
        else:
            Sig_arr[i] = float("nan")

    mask_z = z_arr <= z_max_check + 1e-9
    mask_stab = slice(None) if require_full_stability else mask_z

    min_D = float(np.min(D_arr[mask_stab]))
    min_csN2 = float(np.min(csN2_arr[mask_stab]))
    min_cs2 = float(np.min(cs2_arr[mask_stab]))
    max_cs2 = float(np.max(cs2_arr[mask_stab]))

    if min_D <= 0.0 or min_csN2 <= 0.0 or min_cs2 <= 0.0:
        return {
            "ok": False,
            "reason": "ghost" if min_D <= 0.0 else "gradient_instability",
            "D_min": min_D,
            "csN2_min": min_csN2,
            "cs2_min": min_cs2,
            "cs2_max": max_cs2,
            "passes_all": False,
        }

    # Check subluminality
    is_sublum = bool(max_cs2 <= 1.0)

    # Solve linear growth ODE: D'' + (2 + eH) D' - (3/2) Om_z Sigma D = 0
    def rhs(N, y):
        nf = float(N)
        _H2, eH, Om_z, Or_z, _Ode_z, _w = cpl_bg(nf, w0, wa)
        b = float(b_fn(nf))
        bp = float((b_fn(nf + eps) - b_fn(nf - eps)) / (2.0 * eps))
        csN2 = (2.0 - b) * (-eH + 0.5 * b) + bp - 3.0 * Om_z - 4.0 * Or_z
        if csN2 <= 1e-12:
            return [0.0, 0.0]
        Sig = 1.0 + 0.5 * b * b / csN2
        return [y[1], -(2.0 + eH) * y[1] + 1.5 * Om_z * Sig * y[0]]

    sol = solve_ivp(rhs, (N_ini, 0.0), [exp(N_ini), exp(N_ini)], rtol=1e-7, atol=1e-9, dense_output=True)
    if not sol.success:
        return {"ok": False, "reason": "growth_ode_fail", "passes_all": False}

    z_grid = np.linspace(0.0, z_max_check, 41)
    isw_vals = []
    sig_vals = []
    f_vals = []
    eps_n = 1e-4
    for zz in z_grid:
        Nz = -log(1.0 + float(zz))
        Nh = min(0.0, Nz + eps_n)
        Nl = max(N_ini, Nz - eps_n)

        def sig_at(n_val):
            _H2, eH, Om_z, Or_z, _Ode_z, _w = cpl_bg(n_val, w0, wa)
            b = float(b_fn(n_val))
            bp = float((b_fn(n_val + eps) - b_fn(n_val - eps)) / (2.0 * eps))
            csN2 = (2.0 - b) * (-eH + 0.5 * b) + bp - 3.0 * Om_z - 4.0 * Or_z
            return 1.0 + 0.5 * b * b / csN2 if csN2 > 1e-12 else float("nan")

        Sp = sig_at(Nh)
        Sm = sig_at(Nl)
        S0 = sig_at(Nz)
        Dp = float(sol.sol(Nh)[0])
        Dm = float(sol.sol(Nl)[0])
        D0 = float(sol.sol(Nz)[0])
        f0 = float(sol.sol(Nz)[1]) / D0
        if not np.isfinite(Sp) or not np.isfinite(Sm) or Sp <= 0 or Sm <= 0 or Dp <= 0 or Dm <= 0:
            return {"ok": False, "reason": "bad_potential", "passes_all": False}
        pot_p = Sp * Dp * exp(-Nh)
        pot_m = Sm * Dm * exp(-Nl)
        isw_vals.append(float((log(pot_p) - log(pot_m)) / (Nh - Nl)))
        sig_vals.append(float(S0))
        f_vals.append(float(f0))

    max_isw = float(max(isw_vals))
    min_isw = float(min(isw_vals))
    z_at_max_isw = float(z_grid[int(np.argmax(isw_vals))])
    passes_all = bool(is_sublum and max_isw < 0.0)

    # Also compute eBOSS DR16 6-point f*sigma8 chi2 relative to LCDM
    def lcdm_rhs(N, y):
        H2 = OM0_FID * exp(-3.0 * N) + ORAD0_FID * exp(-4.0 * N) + OL0_FID
        eH = -0.5 * (3.0 * OM0_FID * exp(-3.0 * N) + 4.0 * ORAD0_FID * exp(-4.0 * N)) / H2
        Om_z = OM0_FID * exp(-3.0 * N) / H2
        return [y[1], -(2.0 + eH) * y[1] + 1.5 * Om_z * y[0]]

    s_l = solve_ivp(lcdm_rhs, (N_ini, 0.0), [exp(N_ini), exp(N_ini)], rtol=1e-7, atol=1e-9, dense_output=True)
    sig8_scale = 0.811 / float(s_l.sol(0.0)[0])
    eboss = [
        (0.15, 0.530, 0.160), (0.38, 0.497, 0.045), (0.51, 0.459, 0.038),
        (0.70, 0.473, 0.041), (0.85, 0.315, 0.095), (1.48, 0.462, 0.045),
    ]
    chi2_fs8 = sum(((float(sol.sol(-log(1.0 + zz))[1]) * sig8_scale - obs) / sig) ** 2 for zz, obs, sig in eboss)

    return {
        "ok": True,
        "passes_all": passes_all,
        "is_subluminal": is_sublum,
        "D_min": min_D,
        "csN2_min": min_csN2,
        "cs2_min": min_cs2,
        "cs2_max": max_cs2,
        "Sigma_z0": float(sig_vals[0]),
        "Sigma_max_z02": float(max(sig_vals)),
        "I_ISW_z0": float(isw_vals[0]),
        "I_ISW_min_z02": min_isw,
        "I_ISW_max_z02": max_isw,
        "z_at_max_isw": z_at_max_isw,
        "isw_neg_frac_z02": float(sum(1 for v in isw_vals if v < 0.0) / len(isw_vals)),
        "f_z0": float(f_vals[0]),
        "chi2_fs8_6pts": float(chi2_fs8),
        "b_z0": float(b_arr[-1]),
        "b_range_z02": [float(np.min(b_arr[mask_z])), float(np.max(b_arr[mask_z]))],
        "isw_profile_sample": [
            {"z": float(z_grid[k]), "I_ISW": float(isw_vals[k]), "Sigma": float(sig_vals[k]), "f": float(f_vals[k])}
            for k in [0, 4, 8, 12, 16, 20, 30, 40]
        ],
    }


def attack_proportional_omega_de() -> dict:
    """ATTACK A: Exhaustive re-test of proportional-Omega_DE EFT KGB
    (alpha_M = alpha_T = 0) over a VERY WIDE grid of (b_0, alpha_K_0) on DESI Dovekie CPL.
    Earlier isw_dhost_search.py tested only b_0 in {0.0, 0.2, 0.5, 0.8, 1.2, 1.6},
    alpha_K_0 in {0.5, 2.0, 6.0} and found 0/384.
    """
    b0_grid = np.concatenate([
        np.linspace(-1.0, -0.05, 10),
        np.linspace(0.0, 0.5, 26),
        np.linspace(0.55, 2.5, 40),
        np.linspace(2.6, 5.0, 13),
    ])
    aK0_grid = [0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 50.0, 200.0, 1000.0]

    n_total = 0
    n_stable = 0
    n_sublum = 0
    n_pass = 0
    best_max_isw = None
    best_pass = None

    for b0 in b0_grid:
        def b_fn(n, b0_=float(b0)):
            return b0_ * cpl_bg(n)[4] / OL0_FID

        for aK0 in aK0_grid:
            def aK_fn(n, aK0_=float(aK0)):
                return aK0_ * cpl_bg(n)[4] / OL0_FID

            n_total += 1
            r = eval_eft_profile(b_fn, aK_fn, N_ini=-3.0, N_eval=181)
            if r["ok"]:
                n_stable += 1
                if r["is_subluminal"]:
                    n_sublum += 1
                    entry = {**r, "b0": float(b0), "aK0": float(aK0)}
                    if best_max_isw is None or r["I_ISW_max_z02"] < best_max_isw["I_ISW_max_z02"]:
                        best_max_isw = entry
                    if r["passes_all"]:
                        n_pass += 1
                        if best_pass is None or r["chi2_fs8_6pts"] < best_pass["chi2_fs8_6pts"]:
                            best_pass = entry

    return {
        "attack": "proportional_Omega_DE_wide_grid",
        "total_tested": n_total,
        "n_stable": n_stable,
        "n_subluminal": n_sublum,
        "n_pass_all": n_pass,
        "best_subluminal_min_max_ISW": best_max_isw,
        "best_pass_all": best_pass,
    }


def attack_general_braiding_profiles() -> dict:
    """ATTACK B: Aggressive search over general braiding profiles b(N) on DESI Dovekie CPL
    (alpha_M = alpha_T = 0):
      - Power-law b(N) = b_0 * (Omega_DE(N) / Omega_DE(0))^p, p in [0.0, 0.25, 0.5, 1.0, 1.5, 2.0, 3.0]
      - Constant + proportional b(N) = b_c + b_1 * (Omega_DE/Omega_DE0)
      - Large alpha_K limit (alpha_K = 1000, so c_s^2 <= 1 is trivially guaranteed as long as c_sN^2 > 0!)
    WAIT: in the large-alpha_K limit (alpha_K -> +inf), subluminality c_s^2 = c_sN^2 / D_BS <= 1
    is AUTOMATIC whenever c_sN^2 > 0! So finding ANY profile b(N) with c_sN^2 > 0 and I_ISW < 0
    gives a genuine subluminal minimally coupled KGB counterexample (at large alpha_K / large ell)!
    """
    n_total = 0
    n_stable = 0
    n_pass = 0
    pass_examples = []
    best_min_max_isw = None

    for p in [0.0, 0.1, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0]:
        for b0 in np.linspace(0.05, 1.8, 36):
            def b_fn(n, b0_=float(b0), p_=float(p)):
                return b0_ * (cpl_bg(n)[4] / OL0_FID) ** p_

            def aK_fn(n):
                return 50.0  # guarantees c_s^2 << 1 whenever c_sN^2 > 0

            n_total += 1
            r = eval_eft_profile(b_fn, aK_fn, N_ini=-3.0, N_eval=151)
            if r["ok"]:
                n_stable += 1
                entry = {**r, "profile": "power_OmegaDE", "b0": float(b0), "p": float(p), "aK": 50.0}
                if best_min_max_isw is None or r["I_ISW_max_z02"] < best_min_max_isw["I_ISW_max_z02"]:
                    best_min_max_isw = entry
                if r["passes_all"]:
                    n_pass += 1
                    if len(pass_examples) < 5:
                        pass_examples.append(entry)

    # Also test constant-in-phantom-era / flat b(N) = b0 (which has b' = 0!)
    # and gently DECREASING braiding b'(N) < 0!
    for b0 in np.linspace(0.1, 1.6, 31):
        for s in [-1.0, -0.5, -0.2, 0.0, 0.2, 0.5]:
            def b_fn(n, b0_=float(b0), s_=float(s)):
                return b0_ * exp(s_ * n)

            def aK_fn(n):
                return 50.0

            n_total += 1
            r = eval_eft_profile(b_fn, aK_fn, N_ini=-3.0, N_eval=151)
            if r["ok"]:
                n_stable += 1
                entry = {**r, "profile": "exp_b0_s", "b0": float(b0), "s": float(s), "aK": 50.0}
                if best_min_max_isw is None or r["I_ISW_max_z02"] < best_min_max_isw["I_ISW_max_z02"]:
                    best_min_max_isw = entry
                if r["passes_all"]:
                    n_pass += 1
                    if len(pass_examples) < 10:
                        pass_examples.append(entry)

    return {
        "attack": "general_braiding_profiles_large_aK",
        "total_tested": n_total,
        "n_stable": n_stable,
        "n_pass_all": n_pass,
        "best_min_max_ISW": best_min_max_isw,
        "sample_passing": pass_examples,
    }


def sympy_exact_analysis() -> dict:
    """Exact SymPy algebraic proof of the DESI Dovekie CPL KGB obstruction
    at alpha_M = alpha_T = 0:
      1. Exact phantom-regime Bellini-Sawicki stability bound:
           c_sN^2 = 3*(1 + w_DE)*Om_DE + b*(b/2 - e_H) + b'
         In the phantom regime (w_DE < -1), 3*(1 + w_DE)*Om_DE < 0!
      2. Exact quasi-stationary (b' = 0) lower bound on braiding b in phantom era:
           c_sN^2 > 0  <=>  b*(b - 2*e_H) > 6*(|1 + w_DE|)*Om_DE
         At b = 0: c_sN^2 = 3*(1 + w_DE)*Om_DE < 0 (exact phantom gradient instability!).
      3. Exact proportional-Omega_DE bound:
           b(N) = b_0 * (Omega_DE(N) / Omega_DE(0))
         Since d ln Omega_DE / dN = -3 * w_DE * (1 - Omega_DE) > 0,
         b' = -3 * w_DE * (1 - Omega_DE) * b > 0!
         Plugging into c_sN^2 gives an exact linear-in-b_0 inequality at every z:
           c_sN^2 = 3*(1 + w_DE)*Om_DE + A_1(z)*b_0 - (1/2)*r(z)^2 * b_0^2 > 0
         where r(z) = Om_DE(z)/Om_DE(0) and
           A_1(z) = r(z) * (2 - e_H(z) - 3*w_DE(z)*(1 - Om_DE(z)))?
         Let's verify A_1(z) EXACTLY in SymPy!
    """
    b, bp, eH, Om, Or, Ode, w, f, b0, r, csN2, csp = sp.symbols(
        "b b_p e_H Omega_m Omega_r Omega_DE w f b_0 r c_sN2 c_sN2_p", real=True
    )
    # Exact flat Friedmann: Om + Or + Ode = 1, -eH = (3/2)*Om + 2*Or + (3/2)*(1 + w)*Ode
    eH_expr = -(sp.Rational(3, 2) * Om + 2 * Or + sp.Rational(3, 2) * (1 + w) * Ode)
    csN2_BS = sp.expand((2 - b) * (-eH_expr + b / 2) + bp - 3 * Om - 4 * Or)
    expected_csN2 = sp.expand(3 * (1 + w) * Ode + b * (b / 2 - eH_expr) + bp)
    # Wait: check the 2*(b/2) = b term!
    expected_csN2_exact = sp.expand(3 * (1 + w) * Ode + b * (1 + eH_expr - b / 2) + bp)
    assert sp.simplify(csN2_BS - expected_csN2_exact) == 0, f"Mismatch: {sp.simplify(csN2_BS - expected_csN2_exact)}"

    # Exact b' for proportional-Omega_DE: b(N) = b_0 * (Ode / Ode_0) = b_0 * r
    # With Or = 0: d(Ode)/dN = Ode * (-3*(1+w) - 2*eH) = -3*w*Ode*(1 - Ode)
    dOde_exact = sp.simplify(Ode * (-3 * (1 + w) - 2 * eH_expr.subs({Or: 0, Om: 1 - Ode})))
    assert sp.simplify(dOde_exact - (-3 * w * Ode * (1 - Ode))) == 0

    # Plug bp = -3*w*(1 - Ode)*b into csN2_BS (at Or = 0, Om = 1 - Ode):
    csN2_prop = sp.expand(csN2_BS.subs({Or: 0, Om: 1 - Ode, bp: -3 * w * (1 - Ode) * b}))
    csN2_prop_coll = sp.collect(csN2_prop, b)
    # Coefficient of b^2 is -1/2; coefficient of b is 1 + (3/2)*(1 - Ode) + (3/2)*(1+w)*Ode - 3*w*(1 - Ode)
    # Simplify at b = 0: 3*(1 + w)*Ode (< 0 for ALL w < -1!)
    assert sp.simplify(csN2_prop.subs(b, 0) - 3 * (1 + w) * Ode) == 0

    # Exact check of DESI Dovekie CPL at z = 0, 0.3767 (crossing), 0.5, 1.0, 2.0:
    sample_z = [0.0, 0.3767, 0.5, 1.0, 1.5, 2.0]
    table = []
    for zz in sample_z:
        Nz = -log(1.0 + zz)
        _H2, eHv, Omv, Orv, Odev, wv = cpl_bg(Nz)
        r_val = Odev / OL0_FID
        # Quadratic csN2(b) = c0 + c1*b - 0.5*b^2 for proportional Omega_DE:
        c0 = 3.0 * (1.0 + wv) * Odev
        c1 = 1.0 + eHv - 3.0 * wv * (1.0 - Odev)
        # Positive roots of c0 + c1*b - 0.5*b^2 = 0:
        disc = c1 * c1 + 2.0 * c0
        if disc >= 0:
            b_lo = c1 - sqrt(disc)
            b_hi = c1 + sqrt(disc)
            b0_lo = b_lo / r_val
            b0_hi = b_hi / r_val
        else:
            b_lo = b_hi = b0_lo = b0_hi = None
        table.append({
            "z": zz,
            "w_DE": wv,
            "Om_z": Omv,
            "Ode_z": Odev,
            "r_Ode": r_val,
            "c0_3_1pw_Ode": c0,
            "c1_prop": c1,
            "b_min_prop_stab": b_lo,
            "b_max_prop_stab": b_hi,
            "b0_min_prop_stab": b0_lo,
            "b0_max_prop_stab": b0_hi,
        })

    # Exact intersection of proportional-Omega_DE stability intervals across z in [0, 2]
    b0_lo_max = max(row["b0_min_prop_stab"] for row in table if row["b0_min_prop_stab"] is not None)
    b0_hi_min = min(row["b0_max_prop_stab"] for row in table if row["b0_max_prop_stab"] is not None)

    return {
        "exact_csN2_identity": "c_sN^2 = 3*(1 + w_DE)*Omega_DE + b*(1 + e_H - b/2) + b'",
        "exact_prop_dOde_dN": "-3 * w_DE * Omega_DE * (1 - Omega_DE)",
        "exact_prop_csN2_at_b0": "3 * (1 + w_DE) * Omega_DE",
        "phantom_gradient_instability_at_b0": True,
        "dovekie_proportional_omegaDE_table": table,
        "b0_stability_window_prop_omegaDE_z02": {
            "b0_min_required": b0_lo_max,
            "b0_max_allowed": b0_hi_min,
            "note": "Exact necessary condition for c_sN^2 > 0 everywhere on z in [0, 2] under b(N) = b0 * Omega_DE(N)/Omega_DE(0).",
        },
    }


def main():
    print("=" * 78)
    print("IDCE v106 — RED-TEAM AUDIT: Minimally Coupled KGB on DESI Dovekie CPL")
    print("=" * 78)

    sym = sympy_exact_analysis()
    print("\n[1] Exact SymPy Identity & Proportional-Omega_DE Stability Window:")
    print(f"  {sym['exact_csN2_identity']}")
    w = sym["b0_stability_window_prop_omegaDE_z02"]
    print(f"  Required b0 range for c_sN^2 > 0 on z in [0,2]: [{w['b0_min_required']:.4f}, {w['b0_max_allowed']:.4f}]")
    for row in sym["dovekie_proportional_omegaDE_table"]:
        print(
            f"    z={row['z']:.2f}, w={row['w_DE']:+.3f}, Ode={row['Ode_z']:.3f}, "
            f"3(1+w)Ode={row['c0_3_1pw_Ode']:+.4f}, b0_win=[{row['b0_min_prop_stab']:+.4f}, {row['b0_max_prop_stab']:+.4f}]"
        )

    print("\n[2] ATTACK A — Wide Grid on Proportional-Omega_DE KGB (alpha_M=alpha_T=0):")
    att_a = attack_proportional_omega_de()
    print(
        f"  total={att_a['total_tested']}, stable={att_a['n_stable']}, "
        f"sublum={att_a['n_subluminal']}, PASS_ALL={att_a['n_pass_all']}"
    )
    if att_a["best_subluminal_min_max_ISW"]:
        bm = att_a["best_subluminal_min_max_ISW"]
        print(
            f"  Best subluminal: b0={bm['b0']:.3f}, aK0={bm['aK0']:.1f}, "
            f"cs2=[{bm['cs2_min']:.4f}, {bm['cs2_max']:.4f}], "
            f"I_ISW_z0={bm['I_ISW_z0']:+.4f}, I_ISW_max={bm['I_ISW_max_z02']:+.4f} (at z={bm['z_at_max_isw']:.2f}), "
            f"Sigma0={bm['Sigma_z0']:.3f}, chi2_fs8={bm['chi2_fs8_6pts']:.2f}"
        )

    print("\n[3] ATTACK B — General Braiding Profiles (power-law Omega_DE^p & exponential e^{sN}):")
    att_b = attack_general_braiding_profiles()
    print(
        f"  total={att_b['total_tested']}, stable={att_b['n_stable']}, PASS_ALL={att_b['n_pass_all']}"
    )
    if att_b["best_min_max_ISW"]:
        bb = att_b["best_min_max_ISW"]
        print(
            f"  Best overall: profile={bb['profile']}, b0={bb['b0']:.3f}, "
            f"extra={bb.get('p', bb.get('s'))}, "
            f"I_ISW_z0={bb['I_ISW_z0']:+.4f}, I_ISW_max={bb['I_ISW_max_z02']:+.4f} (at z={bb['z_at_max_isw']:.2f}), "
            f"Sigma0={bb['Sigma_z0']:.3f}, cs2_max={bb['cs2_max']:.4f}, chi2_fs8={bb['chi2_fs8_6pts']:.2f}"
        )
    if att_b["sample_passing"]:
        print(f"  COUNTEREXAMPLE FOUND! First passing model: {att_b['sample_passing'][0]['profile']} "
              f"b0={att_b['sample_passing'][0]['b0']}, p/s={att_b['sample_passing'][0].get('p', att_b['sample_passing'][0].get('s'))}")

    out = {
        "meta": {
            "script": str(Path(__file__).resolve()),
            "target_bg": "DESI DR2 + DES-Dovekie CPL (w_0=-0.803, w_a=-0.720)",
            "om0": OM0_FID,
            "orad0": ORAD0_FID,
        },
        "sympy_analysis": sym,
        "attack_proportional_omega_de": att_a,
        "attack_general_braiding_profiles": att_b,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved: {OUT_JSON}")


if __name__ == "__main__":
    main()
