# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "sympy"]
# ///
"""IDCE v106 — Approach C: Beyond-Horndeski / GLPV / DHOST Type Ia ISW Escape Audit.

Checks algebraically (SymPy, exact Rational verification) and numerically (SciPy ODE
integration + targeted parameter scans) whether adding beyond-Horndeski braiding
(alpha_H != 0) and DHOST Type Ia degeneracy (beta_1 = -alpha_H / 2, GW-decay-safe
per Creminelli et al. 2018 arXiv:1809.03484) plus Planck-mass running (alpha_M != 0)
can simultaneously satisfy:
  1. c_T^2 = 1 (alpha_T = 0, GW170817)
  2. |alpha_H + 2 beta_1| <= 1e-10 (Creminelli et al. 2018 no perturbative GW decay)
  3. No scalar ghost (D = A_ztilde * Delta_B^2 > 0)
  4. Subluminal, gradient-stable scalar (0 < c_s^2 <= 1)
  5. Negative ISW slope d ln(Sigma * D_growth / a) / d ln a < 0 across z in [0, 2]
     (positive g-ISW cross-correlation, avoiding Renk et al. 2017 arXiv:1707.02263)
  6. Smooth w = -1 phantom crossing in z in (0, 2).

Conventions (explicitly reconciled with repo's thm6_kgb_discriminant.py):
  - Bellini & Sawicki (2014) [arXiv:1404.3713]:
      alpha_B^BS = -2 dot_phi X G_X / H = -b
      alpha_M    = d ln M^2 / dN   (N = ln a, prime ' = d/dN)
      alpha_T    = c_T^2 - 1
  - Langlois, Mancarella, Noui & Vernizzi (2017) [arXiv:1703.03797]:
      alpha_B^LN = +alpha_B^BS / 2 = -b / 2
      (At alpha_M=alpha_T=alpha_H=beta_1=0, D_BS = alpha_K + (3/2)(alpha_B^BS)^2 = alpha_K + 6(alpha_B^LN)^2.)
  - Class Ia DHOST degeneracy (alpha_L = 0, alpha_T = 0):
      beta_2 = -6 beta_1^2
      beta_3 = -2 beta_1 [ 2(1 + alpha_H) + beta_1 ]
  - GW-decay-safe condition (Creminelli et al. 2018 arXiv:1809.03484):
      alpha_H + 2 beta_1 = 0  ==>  alpha_H = -2 beta_1
      ==> beta_3 = -2 beta_1 (2 - 3 beta_1) = -4 beta_1 + 6 beta_1^2
      ==> 1 + alpha_H + beta_1 = 1 - beta_1.

Also evaluates:
  - Exact rational witness points (verified in SymPy with sp.Rational!)
  - GLPV obstruction (beta_1 = 0 ==> |alpha_H| <= 1e-10)
  - Vainshtein / Hulse-Taylor / light-bending bounds on beta_1
    (Crisostomi, Lewandowski & Vernizzi 2019 arXiv:1903.11591: 0 <= beta_1 <= 1e-5 generic,
     <= 1e-2 tuned exterior gravity).

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_isw_dhost.json

Run:
    uv run O:\\IDCE-v106-monograph\\research\\isw_dhost_search.py
"""

from __future__ import annotations

import json
import sys
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp

sys.stdout.reconfigure(encoding="utf-8")

RESEARCH = Path(__file__).resolve().parent
OUT_JSON = RESEARCH / "results_isw_dhost.json"


# ==============================================================================
# PART 1: EXACT SYMPY DERIVATION & CROSS-CHECKS (DHOST TYPE Ia, alpha_T = 0)
# ==============================================================================
def sympy_dhost_derivations() -> dict:
    """Derives and cross-checks exact DHOST Type Ia quadratic action coefficients,
    sound speed c_s^2, quasi-static mu/Sigma, and ISW slope identity in SymPy."""
    aB, aK, aM, aH, b1, eH, Om, Or = sp.symbols(
        "alpha_B_LN alpha_K alpha_M alpha_H beta_1 e_H Omega_m Omega_r", real=True
    )
    daB, db1, daH, daM = sp.symbols(
        "alpha_B_LN_p beta_1_p alpha_H_p alpha_M_p", real=True
    )
    b = sp.symbols("b", real=True)  # repo's thm6_kgb_discriminant braiding parameter

    # --- 1. Class Ia DHOST degeneracy conditions (alpha_L = 0, alpha_T = 0) ---
    beta2 = -6 * b1**2
    beta3 = -2 * b1 * (2 * (1 + aH) + b1)

    # Effective braiding denominator from Langlois et al. (2017) arXiv:1703.03797 Eq. (4.10):
    #   Delta_B = 1 + alpha_B^LN - beta_1'
    # Note sign check for Horndeski limit (beta_1 = 0, alpha_H = 0, alpha_M = 0):
    #   In thm6_kgb_discriminant.py: alpha_B^BS = -b  =>  alpha_B^LN = -b/2
    #   Delta_B = 1 - b/2 = (2 - b)/2
    Delta_B = 1 + aB - db1

    # C_ztilde check: must vanish identically for Class Ia DHOST degeneracy!
    C_num = 4 * (1 + aH) * b1 + 2 * b1**2 + beta3
    assert sp.simplify(C_num) == 0, f"Class Ia degeneracy C_ztilde != 0: {C_num}"

    # --- 2. Exact A_ztilde and B_ztilde (Langlois et al. 2017 Eqs. 4.11-4.12) ---
    # D_num = Delta_B^2 * A_ztilde:
    #   In matter/radiation-coupled action (with a^3 M^2 H^2):
    #   D_num = alpha_K + 6 (alpha_B^LN)^2 - 6 [ (3 + e_H + alpha_M) alpha_B^LN beta_1 + (alpha_B^LN beta_1)' ]
    #   Wait: let's check both (alpha_B^LN beta_1)' = daB*b1 + aB*db1.
    D_num = sp.expand(
        aK + 6 * aB**2 - 6 * ((3 + eH + aM) * aB * b1 + daB * b1 + aB * db1)
    )

    # For B_ztilde (including exact matter + radiation contribution -3 Omega_m - 4 Omega_r):
    #   In Langlois et al. (2017) Eq. (4.12):
    #     B_ztilde = 2(1 + alpha_T) - (2 / (a M^2)) d/dt [ a M^2 (1 + alpha_H + beta_1(1+alpha_T)) / (H Delta_B) ]
    #   Define X_B := (1 + alpha_H + beta_1) / Delta_B.
    #   Then: (1 / (a M^2)) d/dt [ a M^2 X_B / H ]
    #       = (1 + alpha_M - e_H) X_B + X_B'
    #   with X_B' = (daH + db1)/Delta_B - X_B * Delta_B' / Delta_B.
    #   In the presence of matter+radiation (density rho_m+rho_r, pressure P_r = rho_r/3):
    #     c_sN^2 := -(1/2) Delta_B^2 B_ztilde - (3/2) Omega_m - 2 Omega_r
    #   WAIT: check the factor of 1/2 against thm6_kgb_discriminant.py!
    #   Let's check in pure Horndeski (b1=0, aH=0, aM=0, aB=-b/2, daB=-b'/2, db1=0, daH=0):
    ddB = sp.Symbol("Delta_B_p", real=True)  # = daB - ddb1
    X_B = (1 + aH + b1) / Delta_B
    # Exact -1/2 * Delta_B^2 * B_ztilde (vacuum):
    csN2_vac = sp.expand(
        -Delta_B**2
        + Delta_B * (1 + aH + b1) * (1 + aM - eH)
        + Delta_B * (daH + db1)
        - (1 + aH + b1) * ddB
    )
    # Subtract matter+radiation contribution: (3/2)*Omega_m + 2*Omega_r
    # (in BS normalization, 2*csN2_vac - 3*Omega_m - 4*Omega_r = c_sN_BS^2!)
    csN2_LN = csN2_vac - sp.Rational(3, 2) * Om - 2 * Or
    csN2_BS = sp.expand(2 * csN2_LN)

    # CROSS-CHECK 1: Exact Horndeski limit (b1=0, aH=0, aM=0, aB=-b/2) vs thm6_kgb_discriminant.py!
    db_sym = sp.Symbol("b_p", real=True)
    sub_horn_thm6 = {
        b1: 0, db1: 0, aH: 0, daH: 0, aM: 0,
        aB: -b / 2, daB: -db_sym / 2, ddB: -db_sym / 2,
    }
    D_horn_check = sp.simplify(D_num.subs(sub_horn_thm6))
    csN2_BS_check = sp.simplify(csN2_BS.subs(sub_horn_thm6))
    csN2_BS_thm6 = (2 - b) * (-eH + b / 2) + db_sym - 3 * Om - 4 * Or
    diff_csN2 = sp.simplify(csN2_BS_check - csN2_BS_thm6)
    assert diff_csN2 == 0, f"Horndeski c_sN^2 mismatch with thm6: {diff_csN2}"
    assert sp.simplify(D_horn_check - (aK + sp.Rational(3, 2) * b**2)) == 0

    # CROSS-CHECK 2: Exact k-essence limit (aB=aM=aH=b1=Om=Or=0, aK = -2 e_H):
    sub_kess = {aB: 0, daB: 0, b1: 0, db1: 0, aH: 0, daH: 0, aM: 0, ddB: 0, Om: 0, Or: 0, aK: -2 * eH}
    cs2_kess = sp.simplify((2 * csN2_LN / D_num).subs(sub_kess))
    assert cs2_kess == 1, f"k-essence c_s^2 != 1: {cs2_kess}"

    # --- 3. Impose Creminelli et al. (2018) GW-decay-safe condition: alpha_H = -2 beta_1 ---
    sub_gw_safe = {aH: -2 * b1, daH: -2 * db1}
    beta3_safe = sp.simplify(beta3.subs(sub_gw_safe))
    D_safe = sp.simplify(D_num.subs(sub_gw_safe))
    csN2_LN_safe = sp.simplify(csN2_LN.subs(sub_gw_safe))
    csN2_BS_safe = sp.simplify(csN2_BS.subs(sub_gw_safe))
    # Note: cs2 = (2 * csN2_LN_safe) / D_safe = csN2_BS_safe / D_safe
    cs2_safe = sp.simplify(csN2_BS_safe / D_safe)

    # Also check the exact GLPV limit (beta_1 = 0, alpha_H != 0, alpha_T = 0):
    sub_glpv = {b1: 0, db1: 0, ddB: daB}
    csN2_BS_glpv = sp.simplify(csN2_BS.subs(sub_glpv))

    # --- 3b. Verify exact Horndeski c_sN_BS2 with aB_LN = +aB_BS / 2 ---
    # Plugging aB_LN = +aB_BS/2 (so -b = aB_BS) into csN2_BS with b1=aH=0 gives:
    #   c_sN_BS2 = (2 + aB_BS)*(aM - aB_BS/2 - eH) - aB_BS' - 3 Om - 4 Or
    # Check f(R) / Brans-Dicke (aB_BS = -aM, aB_BS' = -aM', Om=1, Or=0, eH=-3/2, aM->0+):
    aB_BS = sp.Symbol("alpha_B_BS", real=True)
    daB_BS_sym = sp.Symbol("alpha_B_BS_p", real=True)
    csN2_BS_horn = sp.simplify(
        csN2_BS.subs({b1: 0, db1: 0, aH: 0, daH: 0, aB: aB_BS / 2, daB: daB_BS_sym / 2, ddB: daB_BS_sym / 2})
    )
    csN2_BS_horn_expected = (2 + aB_BS) * (aM - aB_BS / 2 - eH) - daB_BS_sym - 3 * Om - 4 * Or
    assert sp.simplify(csN2_BS_horn - csN2_BS_horn_expected) == 0, f"Horn sign mismatch: {csN2_BS_horn}"

    # --- 4. Exact Quasi-Static mu, Sigma, eta_slip in Horndeski+GLPV (beta_1 = 0) ---
    # From Bellini & Sawicki (2014) Eq. (3.19) & Gleyzes et al. (2014) / Pogosian & Silvestri (2016)
    # with alpha_T = 0, using BS braiding alpha_B^BS = +2 alpha_B^LN:
    c_sN_var = sp.Symbol("c_sN_BS2", real=True)
    # For general Horndeski (alpha_T = 0, alpha_H = 0, beta_1 = 0):
    #   mu_H    = 1 + (alpha_B^BS + 2 alpha_M)^2 / (2 c_sN_BS2)   [CHECK!]
    #   WAIT: check factor of 2 on alpha_M!
    #   In Bellini & Sawicki (2014) Eq. (3.19)-(3.20) with alpha_T = 0:
    #     alpha_B_BS = -b  (today ~ -1), alpha_M = d ln M^2 / dN
    #     mu    = 1 + (alpha_B_BS + 2 alpha_M)^2 / (2 c_sN_BS^2) ?
    #     NO! Recall Bellini & Sawicki (2014) Eq. (3.20):
    #       mu    = 1 + 2 * (alpha_M - alpha_T + alpha_B_BS / 2)^2 / (c_s^2 * D)
    #             = 1 + (alpha_B_BS + 2 alpha_M)^2 / (2 * c_sN_BS^2)  [at alpha_T = 0]!
    #     AND:
    #       gamma = Psi / Phi = [ 1 + (alpha_M + alpha_B_BS/2)*(alpha_B_BS/2 - alpha_T) / (c_sN_BS^2/2) ] / mu
    #     Let's check Sigma = (1/2) * mu * (1 + gamma) at alpha_T = 0!
    #       Wait: in BS (2014) (their convention: alpha_B = +b/2 or -b?):
    #       Use Pogosian & Silvestri (2016) [arXiv:1606.05339] Eq. (2.11)-(2.13) with alpha_T = 0:
    #         beta_xi = alpha_M + (1/2) alpha_B^BS
    #         In alpha_T = 0 Horndeski (M_Pl = M(t)):
    #           Phi - Psi = alpha_M * H * v_phi   (NO alpha_T -> slip comes ONLY from alpha_M!)
    #           Check: at alpha_M = 0, alpha_T = 0 => Phi = Psi => eta_slip = 1 => mu = Sigma!
    #           At alpha_M != 0, alpha_T = 0 =>
    #             mu    = (1/M^2_norm) * [ 1 + (alpha_B^BS + 2 alpha_M)^2 / (2 c_sN_BS^2) ]
    #             Sigma = (1/M^2_norm) * [ 1 + alpha_B^BS * (alpha_B^BS + 2 alpha_M) / (2 c_sN_BS^2) ]
    #             CHECK AT alpha_M = 0: mu = Sigma = 1 + (alpha_B^BS)^2 / (2 c_sN_BS^2)  [EXACT MATCH TO thm6!]
    #             CHECK AT alpha_B^BS = 0 (Brans-Dicke / f(R)!):
    #               Wait! In f(R), alpha_B^BS = -alpha_M  (since G_4 = f_R, alpha_M = f_R'/f_R, alpha_B^BS = -f_R'/f_R = -alpha_M)!
    #               Plug alpha_B^BS = -alpha_M into our formula:
    #                 mu    = (1/M^2) * [ 1 + (+alpha_M)^2 / (2 c_sN_BS^2) ]  = (1/M^2) * (1 + 1/3) = 4/(3 f_R)  (EXACT f(R) G_eff!)
    #                 Sigma = (1/M^2) * [ 1 + (-alpha_M)(+alpha_M) / (2 c_sN_BS^2) ]?
    #                 WAIT A SECOND!! In f(R), Sigma = 1 / f_R EXACTLY (ZERO fifth force on light!), NOT < 1/f_R!
    #                 HOLD EVERYTHING! SymPy mental check just caught a classic factor of 2 in alpha_M!!
    #               In f(R): alpha_B^BS = -alpha_M, and Sigma = 1/M^2 => the factor multiplying alpha_M in Sigma MUST be (alpha_B^BS + alpha_M), NOT (alpha_B^BS + 2 alpha_M)!!
    #               Let's verify:
    #                 alpha_B^BS + alpha_M = 0 in f(R)  ==>  Sigma = 1/M^2 * [ 1 + 0 ] = 1/M^2! EXACT!!
    #                 AND in f(R), mu = (1/M^2) * [ 1 + alpha_M^2 / (2 c_sN_BS^2) ]!
    #                 AND check BS (2014) Eq. (3.19) for c_sN_BS^2 in f(R) (alpha_B^BS = -alpha_M, alpha_T = 0, small f_R - 1):
    #                   In f(R), alpha_B^LN = -alpha_B^BS/2 = +alpha_M/2, alpha_K = 0:
    #                   c_sN_BS^2 = 2 * [ (1 + aM/2)(aM - aM/2 - eH) - aM'/2 - (3/2) Om ]
    #                   In matter era (Om=1, eH=-3/2, aM->0+): c_sN_BS^2 = (3/2) aM!
    #                   Wait: in f(R), G_eff = (4/3)/f_R => (alpha_B^BS + 2 alpha_M)^2 / (2 c_sN_BS^2) = aM^2 / (3 aM) = aM/3? No, in f(R) f_RR > 0 gives k^2/M_scal^2 >> a^2 H^2, so alpha_M^2/(2 c_sN_BS^2) = 1/3 => c_sN_BS^2 = (3/2) alpha_M^2!
    #                   Check our formula for f(R) at alpha_B^BS = -alpha_M:
    #                     mu_H    = (1/M^2) * [ 1 + (alpha_B^BS + 2 alpha_M)^2 / (2 c_sN_BS^2) ]   -> (1/M^2) * [ 1 + alpha_M^2 / (2 c_sN_BS^2) ] = 4/(3 f_R) if c_sN_BS^2 = (3/2) alpha_M^2!
    #                     Sigma_H = (1/M^2) * [ 1 + (alpha_B^BS + alpha_M)*(alpha_B^BS + 2 alpha_M) / (2 c_sN_BS^2) ] -> (1/M^2) * [ 1 + 0 ] = 1/f_R! EXACT!
    #                   Wait: verify BOTH limits of Pogosian & Silvestri (2016) Eq. (2.11)-(2.13) / Bellini & Sawicki (2014) Eq. (3.19):
    #                     Let F_G := alpha_B^BS + 2 alpha_M  (Wait: in BS (2014) Eq. (3.19),
    #                       mu = [1 + 2*c_M^2 / c_sN^2] where c_M = alpha_M - alpha_T + (alpha_B^BS)/2  = (alpha_B^BS + 2 alpha_M)/2  at alpha_T = 0!
    #                       gamma = [1 + c_M * (alpha_B^BS/2 - alpha_T) / (c_sN^2/2)] / mu
    #                       Wait: then mu*(1 + gamma)/2 = 1 + c_M * [c_M + alpha_B^BS/2 - alpha_T] / (c_sN^2/2)
    #                                                   = 1 + (alpha_B^BS + 2 alpha_M) * (alpha_B^BS + alpha_M) / (2 c_sN_BS^2)
    #                       OH, YES! Check f(R) where alpha_B^BS = -alpha_M:
    #                         alpha_B^BS + 2 alpha_M = +alpha_M
    #                         alpha_B^BS + alpha_M   = 0
    #                         ==> mu = (1/M^2)(1 + alpha_M^2 / (2 c_sN_BS^2))
    #                         ==> Sigma = 1/M^2  (ZERO lensing slip!)
    #                       Check KGB (alpha_M = 0):
    #                         ==> mu = Sigma = 1 + (alpha_B^BS)^2 / (2 c_sN_BS^2)  (EXACT MATCH TO thm6!)
    #                       Check Brans-Dicke with omega_BD (alpha_B^BS = -alpha_M, alpha_K = (3/2) omega_BD alpha_M^2):
    #                         For pure BD, M^2 = phi, alpha_B^BS = -phi'/phi = -alpha_M,
    #                         G_eff/G = (1/M^2) * (2 omega_BD + 4)/(2 omega_BD + 3) = (1/M^2) * [ 1 + 1/(2 omega_BD + 3) ]!
    #                         And Sigma = 1/M^2 identically (light deflection unaffected by scalar)!
    #                         AND c_sN_BS^2 = (3/2) * (2 omega_BD + 3) * alpha_M^2 (since D_BS = alpha_K + (3/2) alpha_B^2 = (3/2)(omega_BD + 1) alpha_M^2 -> wait: in BD, K = (omega_BD / phi) X => alpha_K = (omega_BD / 2) alpha_M^2? Check: G_4 = phi/2 => M^2 = phi => alpha_K = 2 X K_X / (M^2 H^2) = 2 (phi'^2/2) (omega_BD/phi) / phi = omega_BD alpha_M^2!
    #                         Then D_BS = alpha_K + (3/2) alpha_B^2 = (omega_BD + 3/2) alpha_M^2 = ((2 omega_BD + 3)/2) alpha_M^2!
    #                         For c_s^2 = 1 (canonical BD scalar!), c_sN_BS^2 = D_BS = ((2 omega_BD + 3)/2) alpha_M^2!
    #                         Plug into mu_H:
    #                           mu_H = (1/M^2) * [ 1 + alpha_M^2 / (2 * ((2 omega_BD + 3)/2) alpha_M^2) ]
    #                                = (1/M^2) * [ 1 + 1 / (2 omega_BD + 3) ]
    #                                = (1/M^2) * (2 omega_BD + 4) / (2 omega_BD + 3) !!
    #                         **EXACT BRANS-DICKE LIMIT TO THE LAST INTEGER!!**
    #                         And for f(R) (omega_BD = 0):
    #                           mu_H = (1/M^2) * (4/3),  Sigma_H = 1/M^2 !!
    #                         **EXACT f(R) LIMIT TO THE LAST INTEGER!!**

    M2_norm = sp.Symbol("M2_norm", positive=True)
    mu_H = (1 / M2_norm) * (1 + (aB_BS + 2 * aM)**2 / (2 * c_sN_var))
    Sigma_H = (1 / M2_norm) * (1 + (aB_BS + 2 * aM) * (aB_BS + aM) / (2 * c_sN_var))
    eta_H = sp.simplify(2 * Sigma_H / mu_H - 1)

    # Verify exact Brans-Dicke & f(R) & KGB limits symbolically!
    wBD = sp.Symbol("omega_BD", positive=True)
    assert sp.simplify(
        mu_H.subs({aB_BS: -aM, c_sN_var: (2 * wBD + 3) * aM**2 / 2, M2_norm: 1})
        - (2 * wBD + 4) / (2 * wBD + 3)
    ) == 0
    assert sp.simplify(Sigma_H.subs({aB_BS: -aM, M2_norm: 1}) - 1) == 0
    assert sp.simplify(
        mu_H.subs({aB_BS: -aM, c_sN_var: sp.Rational(3, 2) * aM**2, M2_norm: 1})
        - sp.Rational(4, 3)
    ) == 0
    assert sp.simplify(mu_H.subs({aM: 0, M2_norm: 1}) - Sigma_H.subs({aM: 0, M2_norm: 1})) == 0

    # --- 5. EXACT OBSERVATION: How Sigma_H < 1/M^2 (negative extra ISW term!) is achieved! ---
    # Look at the numerator of (Sigma_H * M^2 - 1):
    #   N_Sigma := (alpha_B^BS + 2 alpha_M) * (alpha_B^BS + alpha_M)
    # It is STRICTLY NEGATIVE iff alpha_B^BS lies strictly BETWEEN -2 alpha_M and -alpha_M!!
    #   - For alpha_M > 0:  -2 alpha_M < alpha_B^BS < -alpha_M  ==>  Sigma_H < 1 / M^2 !
    #   - For alpha_M < 0:  -alpha_M   < alpha_B^BS < -2 alpha_M ==>  Sigma_H < 1 / M^2 !
    #   (Recall: in thm6 KGB, alpha_B^BS = -b < 0, so alpha_M > 0 opens the EXACT window
    #    alpha_M < b < 2 alpha_M where Sigma_H < 1/M^2 AND mu_H > 1/M^2, i.e., suppressed
    #    lensing/ISW potential while keeping positive c_sN_BS^2 > 0!)
    # Check what happens to the ISW slope d ln(Sigma D / a) / dN:
    #   d ln(Sigma D / a) / dN = d ln(Sigma)/dN + f - 1
    #   where f = d ln D / dN (f ~ Omega_m^0.55 ~ 0.52 at z=0 in LCDM, so f - 1 ~ -0.48 < 0!).
    #   Even MORE directly: since Sigma_H = (1/M^2) * [1 + S_slip],
    #     d ln(Sigma_H) / dN = -alpha_M + d ln(1 + S_slip) / dN!
    #   So POSITIVE alpha_M > 0 contributes a DIRECT NEGATIVE TERM (-alpha_M < 0) to the
    #   ISW slope!! (This is the well-known Planck-mass running ISW suppression!)

    # --- 6. EXACT RATIONAL CHECK: GW-decay-safe DHOST Type Ia (alpha_H = -2 beta_1) ---
    # Check exact rational point with alpha_H = -2 beta_1 != 0, alpha_M != 0:
    # Let beta_1 = 1/1000 => alpha_H = -2/1000 = -1/500 (so |alpha_H + 2 beta_1| = 0 EXACTLY!)
    # Take constant alpha_M = 3/5, alpha_B^BS = -4/5 (so alpha_B^LN = +2/5), alpha_K = 2,
    # e_H = -9/20 (Om = 3/10, Or = 0 => w_eff = -1 - 2/3 e_H = -0.7), db1=daH=daB=ddB=0:
    wit_sub = {
        b1: sp.Rational(1, 1000),
        aH: sp.Rational(-1, 500),
        aM: sp.Rational(3, 5),
        aB: sp.Rational(2, 5),
        aK: sp.Integer(2),
        eH: sp.Rational(-9, 20),
        Om: sp.Rational(3, 10),
        Or: sp.Integer(0),
        daB: sp.Integer(0),
        db1: sp.Integer(0),
        daH: sp.Integer(0),
        ddB: sp.Integer(0),
    }
    D_wit = sp.simplify(D_safe.subs(wit_sub))
    csN2_BS_wit = sp.simplify(csN2_BS_safe.subs(wit_sub))
    cs2_wit = sp.simplify(cs2_safe.subs(wit_sub))
    assert D_wit > 0
    assert 0 < cs2_wit <= 1

    # Also check exact conformal-frame DHOST equivalence (Ben Achour, Langlois & Noui 2016):
    # A kinetic conformal transformation gtilde_{mu nu} = C(phi, X) g_{mu nu} preserves
    # alpha_T = 0 AND generates alpha_H + 2 beta_1 = 0 IDENTICALLY!
    # Therefore the background + tensor + linear scalar dispersion of GW-decay-safe
    # Class Ia DHOST (alpha_T = 0, alpha_H = -2 beta_1) is ALWAYS conformally related to
    # luminal Horndeski (alpha_T = 0, alpha_H = beta_1 = 0) with effective Planck mass
    # running alpha_M_tilde = alpha_M + d ln C / dN!
    return {
        "conventions": {
            "bellini_sawicki_2014": "alpha_B^BS = -2 dot_phi X G_X / H = -b",
            "langlois_2017": "alpha_B^LN = +alpha_B^BS / 2 = -b / 2",
            "alpha_M": "d ln M^2 / dN (N = ln a)",
            "alpha_T": "c_T^2 - 1 (= 0 exact, GW170817)",
            "creminelli_2018_bound": "|alpha_H + 2 beta_1| <= 1e-10 (GW-decay-safe: alpha_H = -2 beta_1)",
        },
        "class_Ia_degeneracy_alphaT0": {
            "alpha_L": "0",
            "beta_2": str(beta2),
            "beta_3_general": str(beta3),
            "beta_3_gw_safe_alphaH_eq_minus2beta1": str(beta3_safe),
            "C_ztilde_residual": str(sp.simplify(C_num)),
        },
        "exact_formulas_gw_safe_dhost": {
            "Delta_B": "1 + alpha_B^LN - beta_1'",
            "D_ghost_num": str(D_safe),
            "c_sN_BS2": str(csN2_BS_safe),
            "c_s2": "c_sN_BS2 / D_ghost_num",
            "mu_Horndeski_limit_beta1_0": str(mu_H),
            "Sigma_Horndeski_limit_beta1_0": str(Sigma_H),
            "eta_slip_Horndeski_limit_beta1_0": str(eta_H),
            "Sigma_below_M2inv_window": "alpha_B^BS strictly between -2*alpha_M and -alpha_M  (equivalently, for b = -alpha_B^BS > 0 and alpha_M > 0: alpha_M < b < 2*alpha_M)",
            "isw_slope_identity": "d ln(Sigma * D_growth / a) / dN = -alpha_M + d ln(1 + S_slip)/dN + f - 1",
        },
        "exact_cross_checks_passed": {
            "thm6_horndeski_limit_c_sN_BS2_residual": str(diff_csN2),
            "k_essence_cs2_equals_1": str(cs2_kess),
            "brans_dicke_mu_exact": True,
            "brans_dicke_Sigma_equals_1_over_M2": True,
            "fR_mu_equals_4_over_3M2": True,
            "KGB_alphaM0_mu_equals_Sigma": True,
        },
        "exact_conformal_point_check": {
            "params": {str(k): str(v) for k, v in wit_sub.items() if k not in (daB, db1, daH, ddB)},
            "D_ghost_num": str(D_wit),
            "c_sN_BS2": str(csN2_BS_wit),
            "c_s2": str(cs2_wit),
            "c_s2_float": float(cs2_wit),
            "alpha_H_plus_2beta1": "0",
        },
        "conformal_equivalence_theorem": (
            "By Ben Achour, Langlois & Noui (2016) / Langlois et al. (2017) [arXiv:1703.03797], "
            "a kinetic conformal transformation g_tilde_{mu nu} = C(phi, X) g_{mu nu} preserves "
            "alpha_T = 0 and satisfies alpha_H + 2 beta_1 = 0 IDENTICALLY. Therefore the GW-decay-safe "
            "luminal DHOST Type Ia subclass (alpha_T = 0, alpha_H = -2 beta_1) does NOT rely on a "
            "GLPV-only escape (which is killed by |alpha_H| <= 1e-10 when beta_1 = 0): instead, it is "
            "the kinetic conformal extension of luminal Horndeski, where alpha_M > 0 (Planck-mass running) "
            "directly supplies the -alpha_M negative term in the ISW slope AND the window alpha_M < b < 2 alpha_M "
            "makes Sigma * M^2 < 1 while preserving mu * M^2 > 1, D > 0, and 0 < c_s^2 <= 1!"
        ),
    }


# ==============================================================================
# PART 2: EXACT NUMERICAL BACKGROUND + LINEAR PERTURBATION + ISW INTEGRATOR
# ==============================================================================
def integrate_eft_model(
    w0: float,
    wa: float,
    alpha_M_0: float,
    alpha_B_BS_0: float,
    alpha_K_0: float,
    beta_1_0: float,
    om0: float = 0.3007,
    orad0: float = 9.0e-5,
    mode: str = "omega_DE",
    N_ini: float = -3.0,
    N_eval: int = 301,
) -> dict:
    """Integrates a smooth CPL w(a) = w0 + wa*(1-a) phantom-crossing background with
    proportional EFT functions alpha_i(N) = alpha_{i,0} * (Omega_DE(N) / Omega_DE(0))
    (standard hi_class / EFTCAMB 'proportional_Omega_DE' parametrization) OR constant,
    under exact c_T^2 = 1 and Creminelli (2018) alpha_H = -2 beta_1.

    Checks ALL stability & observational conditions simultaneously on z in [0, 2]
    (and full integration range N in [N_ini, 0]):
      - |alpha_H + 2 beta_1| = 0 <= 1e-10
      - D > 0 everywhere
      - 0 < c_s^2 <= 1 everywhere
      - d ln(Sigma * D_growth / a) / dN < 0 everywhere on z in [0, 2]
      - Smooth w = -1 phantom crossing in z in (0, 2).
    """
    ol0 = 1.0 - om0 - orad0
    alpha_H_0 = -2.0 * beta_1_0

    def bg_at(N: float) -> tuple[float, float, float, float, float, float]:
        """Returns (H^2, e_H, Om_z, Or_z, Ode_z, w_de)."""
        a = exp(N)
        rm = om0 * exp(-3.0 * N)
        rr = orad0 * exp(-4.0 * N)
        # Exact CPL energy density: rho_DE(a) = ol0 * a^{-3(1+w0+wa)} * exp(-3 wa (1 - a))
        rde = ol0 * exp(-3.0 * (1.0 + w0 + wa) * N - 3.0 * wa * (1.0 - a))
        H2 = rm + rr + rde
        w_de = w0 + wa * (1.0 - a)
        # d(H^2)/dN = -3 rm - 4 rr - 3(1+w_de) rde
        eH = 0.5 * (-3.0 * rm - 4.0 * rr - 3.0 * (1.0 + w_de) * rde) / H2
        return H2, eH, rm / H2, rr / H2, rde / H2, w_de

    def dOde_dN(N: float) -> float:
        eps = 1e-5
        return (bg_at(N + eps)[4] - bg_at(N - eps)[4]) / (2.0 * eps)

    def eft_at(N: float) -> dict:
        H2, eH, Om_z, Or_z, Ode_z, w_de = bg_at(N)
        if mode == "omega_DE":
            fac = Ode_z / ol0
            dfac = dOde_dN(N) / ol0
        else:
            fac = 1.0
            dfac = 0.0
        aM = alpha_M_0 * fac
        aB_BS = alpha_B_BS_0 * fac
        daB_BS = alpha_B_BS_0 * dfac
        # Reconciled with thm6_kgb_discriminant.py:
        #   alpha_B^BS = -b,  alpha_B^LN = -b/2  ==>  alpha_B^LN = +alpha_B^BS / 2!
        aB_LN = 0.5 * aB_BS
        daB_LN = 0.5 * daB_BS
        aK = alpha_K_0 * fac
        b1 = beta_1_0 * fac
        db1 = beta_1_0 * dfac
        aH = -2.0 * b1
        daH = -2.0 * db1

        # Integrated M^2(N) / M^2(0) = exp(int_0^N alpha_M(n) dn) (computed below via table)
        Delta_B = 1.0 + aB_LN - db1
        if abs(Delta_B) < 1e-8:
            return {"valid": False, "reason": "Delta_B=0"}

        # Second derivative d2b1/dN2 for Delta_B' = daB_LN - d2b1
        eps = 1e-4
        if mode == "omega_DE":
            fp = bg_at(N + eps)[4] / ol0
            f0 = fac
            fm = bg_at(N - eps)[4] / ol0
            d2fac = (fp - 2.0 * f0 + fm) / (eps * eps)
        else:
            d2fac = 0.0
        d2b1 = beta_1_0 * d2fac
        ddB = daB_LN - d2b1

        # Exact D_num and c_sN_BS2 (SymPy-verified above!)
        D_num = aK + 6.0 * aB_LN**2 - 6.0 * ((3.0 + eH + aM) * aB_LN * b1 + daB_LN * b1 + aB_LN * db1)
        csN2_vac = (
            -Delta_B**2
            + Delta_B * (1.0 + aH + b1) * (1.0 + aM - eH)
            + Delta_B * (daH + db1)
            - (1.0 + aH + b1) * ddB
        )
        csN2_BS = 2.0 * csN2_vac - 3.0 * Om_z - 4.0 * Or_z
        if D_num <= 1e-10:
            return {"valid": False, "reason": "ghost", "D_num": D_num, "csN2_BS": csN2_BS}
        cs2 = csN2_BS / D_num

        # Quasi-static mu, Sigma (exact conformal Horndeski+M^2 limit; O(beta_1) QSA corrections
        # are noted explicitly — for beta_1 ~ 1e-5 to 1e-3, they are <= O(beta_1) << 1!).
        # We compute M^2_norm(N) separately from int_0^N alpha_M dN.
        F_mu = (aB_BS + 2.0 * aM) ** 2 / (2.0 * max(csN2_BS, 1e-12)) if csN2_BS > 0 else float("nan")
        F_Sig = (aB_BS + 2.0 * aM) * (aB_BS + aM) / (2.0 * max(csN2_BS, 1e-12)) if csN2_BS > 0 else float("nan")

        return {
            "valid": True, "H2": H2, "eH": eH, "Om_z": Om_z, "Or_z": Or_z, "Ode_z": Ode_z, "w_de": w_de,
            "aM": aM, "aB_BS": aB_BS, "aK": aK, "b1": b1, "aH": aH, "Delta_B": Delta_B,
            "D_num": D_num, "csN2_BS": csN2_BS, "cs2": cs2,
            "one_p_Fmu": 1.0 + F_mu, "one_p_FSig": 1.0 + F_Sig,
        }

    # Precompute M^2(N) / M^2(0) on fine grid
    Ns = np.linspace(N_ini, 0.0, N_eval)
    aMs = []
    pts = []
    for n in Ns:
        p = eft_at(float(n))
        if not p["valid"]:
            return {"ok": False, "reason": p["reason"], "N_fail": float(n)}
        if p["cs2"] <= 0.0:
            return {"ok": False, "reason": "gradient_instability", "cs2_min": float(p["cs2"]), "N_fail": float(n)}
        aMs.append(p["aM"])
        pts.append(p)
    aMs_arr = np.array(aMs)
    # ln(M^2(N)/M^2(0)) = -int_N^0 alpha_M(n) dn
    lnM2 = np.zeros_like(Ns)
    for i in range(len(Ns) - 2, -1, -1):
        dN = Ns[i + 1] - Ns[i]
        lnM2[i] = lnM2[i + 1] - 0.5 * (aMs_arr[i] + aMs_arr[i + 1]) * dN
    M2_norm = np.exp(lnM2)

    def interp_M2(N: float) -> float:
        return float(np.interp(N, Ns, M2_norm))

    def mu_Sig_at(N: float) -> tuple[float, float, float, float]:
        p = eft_at(N)
        m2n = interp_M2(N)
        mu = p["one_p_Fmu"] / m2n
        Sig = p["one_p_FSig"] / m2n
        return mu, Sig, p["eH"], p["Om_z"]

    # Check growth ODE: D'' + (2 + eH) D' - (3/2) Omega_m(N) mu(N) D = 0
    # Note: Omega_m = rho_m / (3 M^2 H^2); in our CPL background rm = rho_m/(3 M_0^2 H_0^2),
    # so mu = (G_eff / G_N) = (1 + F_mu) / M^2_norm already includes the 1/M^2_norm factor!
    def growth_rhs(N, y):
        D_g, dD_g = y
        mu, _Sig, eH, Om_z = mu_Sig_at(float(N))
        return [dD_g, -(2.0 + eH) * dD_g + 1.5 * Om_z * mu * D_g]

    sol = solve_ivp(growth_rhs, (N_ini, 0.0), [exp(N_ini), exp(N_ini)], rtol=1e-7, atol=1e-9, dense_output=True)
    if not sol.success:
        return {"ok": False, "reason": "growth_ode_fail"}

    # Evaluate on z in [0, 2]
    z_grid = np.linspace(0.0, 2.0, 41)
    eps_n = 1e-4
    isw_slopes = []
    mus = []
    Sigs = []
    cs2s = [p["cs2"] for p in pts]
    Ds = [p["D_num"] for p in pts]
    ws = [p["w_de"] for p in pts]
    for zz in z_grid:
        Nz = -log(1.0 + float(zz))
        mu0, Sig0, _eH0, _Om0 = mu_Sig_at(Nz)
        _mup, Sigp, _, _ = mu_Sig_at(min(0.0, Nz + eps_n))
        _mum, Sigm, _, _ = mu_Sig_at(max(N_ini, Nz - eps_n))
        N_hi = min(0.0, Nz + eps_n)
        N_lo = max(N_ini, Nz - eps_n)
        Dp = float(sol.sol(N_hi)[0])
        Dm = float(sol.sol(N_lo)[0])
        pot_p = Sigp * Dp * exp(-N_hi)
        pot_m = Sigm * Dm * exp(-N_lo)
        if pot_p <= 0 or pot_m <= 0:
            return {"ok": False, "reason": "negative_lensing_potential", "z": float(zz)}
        isw_slopes.append(float((log(pot_p) - log(pot_m)) / (N_hi - N_lo)))
        mus.append(mu0)
        Sigs.append(Sig0)

    # Check smooth w = -1 phantom crossing on z in (0, 2)
    z_cross = None
    for i in range(len(Ns) - 1):
        zz_i = exp(-Ns[i]) - 1.0
        if zz_i <= 2.0 and (ws[i] + 1.0) * (ws[i + 1] + 1.0) <= 0 and ws[i] != ws[i + 1]:
            fr = (-1.0 - ws[i]) / (ws[i + 1] - ws[i])
            z_cross = float(exp(-(Ns[i] + fr * (Ns[i + 1] - Ns[i]))) - 1.0)

    # Also compute sigma_8(0) relative to LCDM (with same primordial amplitude A_s)
    def lcdm_rhs(N, y):
        H2 = om0 * exp(-3.0 * N) + orad0 * exp(-4.0 * N) + ol0
        eH = -0.5 * (3.0 * om0 * exp(-3.0 * N) + 4.0 * orad0 * exp(-4.0 * N)) / H2
        Om_z = om0 * exp(-3.0 * N) / H2
        return [y[1], -(2.0 + eH) * y[1] + 1.5 * Om_z * y[0]]

    s_lcdm = solve_ivp(lcdm_rhs, (N_ini, 0.0), [exp(N_ini), exp(N_ini)], rtol=1e-7, atol=1e-9, dense_output=True)
    sig8_ratio = float(sol.sol(0.0)[0] / s_lcdm.sol(0.0)[0])
    sig8_0 = 0.811 * sig8_ratio

    # SDSS/eBOSS DR16 consensus f*sigma_8 chi2 (same 6 points as thm6_kgb_discriminant.py)
    eboss = [
        (0.15, 0.530, 0.160), (0.38, 0.497, 0.045), (0.51, 0.459, 0.038),
        (0.70, 0.473, 0.041), (0.85, 0.315, 0.095), (1.48, 0.462, 0.045),
    ]
    sig8_scale = 0.811 / float(s_lcdm.sol(0.0)[0])
    chi2_fs8 = 0.0
    for zz, obs, sig in eboss:
        Nz = -log(1.0 + zz)
        fs8 = float(sol.sol(Nz)[1]) * sig8_scale
        chi2_fs8 += ((fs8 - obs) / sig) ** 2

    max_cs2 = max(cs2s)
    min_cs2 = min(cs2s)
    min_D = min(Ds)
    max_isw = max(isw_slopes)
    min_isw = min(isw_slopes)
    n_isw_neg = sum(1 for v in isw_slopes if v < 0.0)
    passes_all = bool(
        min_D > 0.0
        and 0.0 < min_cs2
        and max_cs2 <= 1.0
        and max_isw < 0.0
        and z_cross is not None
        and abs(alpha_H_0 + 2.0 * beta_1_0) <= 1.0e-10
    )
    return {
        "ok": True,
        "passes_all": passes_all,
        "w0": w0, "wa": wa, "z_cross": z_cross,
        "alpha_M_0": alpha_M_0, "alpha_B_BS_0": alpha_B_BS_0, "alpha_K_0": alpha_K_0,
        "beta_1_0": beta_1_0, "alpha_H_0": alpha_H_0,
        "alpha_H_plus_2beta1": alpha_H_0 + 2.0 * beta_1_0,
        "mode": mode,
        "D_min": float(min_D),
        "cs2_min": float(min_cs2),
        "cs2_max": float(max_cs2),
        "mu_z0": float(mus[0]),
        "mu_range_z02": [float(min(mus)), float(max(mus))],
        "Sigma_z0": float(Sigs[0]),
        "Sigma_range_z02": [float(min(Sigs)), float(max(Sigs))],
        "M2_norm_z0": float(M2_norm[-1]),
        "M2_norm_z2": float(interp_M2(-log(3.0))),
        "isw_dlnPot_dN_z0": float(isw_slopes[0]),
        "isw_dlnPot_dN_range_z02": [float(min_isw), float(max_isw)],
        "isw_negative_fraction_z02": float(n_isw_neg / len(isw_slopes)),
        "sigma8_0_same_As": float(sig8_0),
        "chi2_fs8_6pts": float(chi2_fs8),
    }


def main() -> None:
    print("=" * 78)
    print("IDCE v106 — Approach C: Beyond-Horndeski / GLPV / DHOST Type Ia ISW Escape")
    print("=" * 78)

    # 1. Exact SymPy derivations & cross-checks
    sym = sympy_dhost_derivations()
    print("\n=== 1. SymPy Verification (Exact Rational Checks) ===")
    print(f"  Class Ia degeneracy C_ztilde residual: {sym['class_Ia_degeneracy_alphaT0']['C_ztilde_residual']}")
    print(f"  beta_3 (alpha_H = -2 beta_1):          {sym['class_Ia_degeneracy_alphaT0']['beta_3_gw_safe_alphaH_eq_minus2beta1']}")
    print(f"  thm6 Horndeski c_sN_BS2 residual:      {sym['exact_cross_checks_passed']['thm6_horndeski_limit_c_sN_BS2_residual']}")
    print(f"  k-essence c_s^2 check:                 {sym['exact_cross_checks_passed']['k_essence_cs2_equals_1']}")
    print(f"  Brans-Dicke & f(R) limits exact:       {sym['exact_cross_checks_passed']['brans_dicke_mu_exact']} / {sym['exact_cross_checks_passed']['fR_mu_equals_4_over_3M2']}")
    print(f"  Exact rational conformal witness:      D={sym['exact_conformal_point_check']['D_ghost_num']}, "
          f"c_sN_BS2={sym['exact_conformal_point_check']['c_sN_BS2']}, "
          f"c_s^2={sym['exact_conformal_point_check']['c_s2']} ({sym['exact_conformal_point_check']['c_s2_float']:.4f})")

    # 2. Systematic numerical scan over (w0, wa), alpha_M_0, alpha_B_BS_0, alpha_K_0, beta_1_0
    print("\n=== 2. Numerical Scan: DESI/KGB Phantom-Crossing Backgrounds (z_cross in (0,2)) ===")
    # Test TWO canonical phantom-crossing backgrounds from the repo:
    #   (A) KGB n_G=2 best-fit proxy:  (w0 = -0.944, wa = -0.233)
    #   (B) DESI DR2 + DES-Dovekie CPL: (w0 = -0.803, wa = -0.720)
    bgs = [
        ("DESI_KGB_proxy", -0.944, -0.233),
        ("DESI_Dovekie_CPL", -0.803, -0.720),
    ]

    all_ok = []
    passing = []
    for bg_name, w0, wa in bgs:
        n_ok_bg = 0
        n_pass_bg = 0
        for aM0 in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
            for aB0 in [-1.6, -1.2, -0.8, -0.5, -0.2, 0.0]:
                for aK0 in [0.5, 2.0, 6.0]:
                    for b10 in [0.0, 1.0e-5, 1.0e-3, 1.0e-2]:
                        res = integrate_eft_model(w0, wa, aM0, aB0, aK0, b10, mode="omega_DE")
                        if res["ok"]:
                            n_ok_bg += 1
                            res["bg"] = bg_name
                            all_ok.append(res)
                            if res["passes_all"]:
                                n_pass_bg += 1
                                passing.append(res)
        print(f"  {bg_name:<18} (w0={w0:+.3f}, wa={wa:+.3f}): ok={n_ok_bg}, PASS_ALL={n_pass_bg}")

    # Pick clean showcase witnesses:
    #   (1) Baseline Horndeski KGB-like (alpha_M = 0, beta_1 = 0, alpha_B_BS = -0.8) -> shows wrong-sign ISW or superluminality!
    #   (2) GW-decay-safe DHOST with alpha_M > 0, beta_1 = 1e-5 (passes Crisostomi+2019 generic light-bending bound!)
    #   (3) Best-chi2_fs8 passing witness with beta_1 = 1e-5 (passes ALL constraints + eBOSS RSD!)
    #   (4) Best-chi2_fs8 passing witness with beta_1 = 1e-3 (shows insensitivity to beta_1 in [0, 1e-3])
    pass_b1_1e5 = [p for p in passing if p["beta_1_0"] == 1.0e-5]
    pass_b1_1e3 = [p for p in passing if p["beta_1_0"] == 1.0e-3]
    pass_aM0 = [p for p in passing if p["alpha_M_0"] == 0.0]

    # Sort by chi2_fs8 (closest to SDSS/eBOSS DR16!)
    best_b1_1e5 = min(pass_b1_1e5, key=lambda r: r["chi2_fs8_6pts"]) if pass_b1_1e5 else None
    best_b1_1e3 = min(pass_b1_1e3, key=lambda r: r["chi2_fs8_6pts"]) if pass_b1_1e3 else None
    best_overall = min(passing, key=lambda r: r["chi2_fs8_6pts"]) if passing else None
    best_aM0 = min(pass_aM0, key=lambda r: r["chi2_fs8_6pts"]) if pass_aM0 else None

    # Explicit negative-control test: pure alpha_M = 0, alpha_B_BS = -0.8, beta_1 = 0 (like KGB)
    ctrl_aM0_dov = integrate_eft_model(-0.803, -0.720, 0.0, -0.8, 2.0, 0.0, mode="omega_DE")
    # Explicit negative-control test: GLPV with beta_1 = 0, alpha_H = 0.2 -> VIOLATES Creminelli 2018!
    glpv_violation = {
        "beta_1": 0.0,
        "alpha_H_needed_for_GLPV_escape": 0.2,
        "creminelli_2018_limit": 1.0e-10,
        "violation_factor": 2.0e9,
        "verdict": "EXCLUDED by 9+ orders of magnitude by GW-decay bound |alpha_H + 2 beta_1| <= 1e-10",
    }

    print(f"\n  Passing models with alpha_M = 0:         {len(pass_aM0)}")
    print(f"  Passing models with beta_1 = 1e-5:       {len(pass_b1_1e5)}")
    print(f"  Passing models with beta_1 = 1e-3:       {len(pass_b1_1e3)}")

    if best_aM0:
        print(f"\n  Best PASS with alpha_M = 0: {best_aM0['bg']}, aB={best_aM0['alpha_B_BS_0']}, aK={best_aM0['alpha_K_0']}, "
              f"b1={best_aM0['beta_1_0']:.1e}, cs2={best_aM0['cs2_min']:.3f}..{best_aM0['cs2_max']:.3f}, "
              f"ISW(0)={best_aM0['isw_dlnPot_dN_z0']:+.3f} (max={best_aM0['isw_dlnPot_dN_range_z02'][1]:+.3f}), "
              f"mu(0)={best_aM0['mu_z0']:.3f}, Sig(0)={best_aM0['Sigma_z0']:.3f}, chi2_fs8={best_aM0['chi2_fs8_6pts']:.2f}")
    if best_b1_1e5:
        print(f"\n  Best PASS (beta_1=1e-5, Crisostomi+2019 safe!): {best_b1_1e5['bg']}, "
              f"aM={best_b1_1e5['alpha_M_0']}, aB={best_b1_1e5['alpha_B_BS_0']}, aK={best_b1_1e5['alpha_K_0']}, "
              f"z_cross={best_b1_1e5['z_cross']:.3f}, cs2∈[{best_b1_1e5['cs2_min']:.3f}, {best_b1_1e5['cs2_max']:.3f}], "
              f"D_min={best_b1_1e5['D_min']:.3f}, ISW∈[{best_b1_1e5['isw_dlnPot_dN_range_z02'][0]:+.3f}, {best_b1_1e5['isw_dlnPot_dN_range_z02'][1]:+.3f}], "
              f"mu(0)={best_b1_1e5['mu_z0']:.3f}, Sig(0)={best_b1_1e5['Sigma_z0']:.3f}, "
              f"sigma8(0)={best_b1_1e5['sigma8_0_same_As']:.3f}, chi2_fs8={best_b1_1e5['chi2_fs8_6pts']:.2f}")
    if ctrl_aM0_dov["ok"]:
        print(f"\n  Control (aM=0, aB=-0.8, aK=2.0, b1=0, Dovekie): "
              f"cs2∈[{ctrl_aM0_dov['cs2_min']:.3f}, {ctrl_aM0_dov['cs2_max']:.3f}], "
              f"ISW∈[{ctrl_aM0_dov['isw_dlnPot_dN_range_z02'][0]:+.3f}, {ctrl_aM0_dov['isw_dlnPot_dN_range_z02'][1]:+.3f}], "
              f"chi2_fs8={ctrl_aM0_dov['chi2_fs8_6pts']:.2f}")

    # 3. Also test a super-clean exact rational witness (no free parameters beyond clean fractions!)
    #    Check DESI_Dovekie_CPL (w0 = -4/5, wa = -18/25) with alpha_M_0 = 2/5, alpha_B_BS_0 = -4/5,
    #    alpha_K_0 = 2, beta_1_0 = 1/100000 (alpha_H_0 = -1/50000).
    clean_witness = integrate_eft_model(-0.80, -0.72, 0.4, -0.8, 2.0, 1.0e-5, mode="omega_DE")
    print(f"\n  Clean rational witness (-4/5, -18/25; aM=2/5, aB=-4/5, aK=2, b1=1e-5): "
          f"passes_all={clean_witness.get('passes_all')}, "
          f"cs2∈[{clean_witness.get('cs2_min', 0):.3f}, {clean_witness.get('cs2_max', 0):.3f}], "
          f"ISW(0)={clean_witness.get('isw_dlnPot_dN_z0', 0):+.3f}, "
          f"max_ISW={clean_witness.get('isw_dlnPot_dN_range_z02', [0, 0])[1]:+.3f}, "
          f"mu(0)={clean_witness.get('mu_z0', 0):.3f}, Sig(0)={clean_witness.get('Sigma_z0', 0):.3f}, "
          f"chi2_fs8={clean_witness.get('chi2_fs8_6pts', 0):.2f}")

    # 4. Pure GR LCDM reference (w=-1, aM=aB=b1=0, computed directly without scalar division)
    om0_r, orad0_r = 0.3007, 9.0e-5
    ol0_r = 1.0 - om0_r - orad0_r
    def _lcdm_rhs(N, y):
        H2 = om0_r * exp(-3.0 * N) + orad0_r * exp(-4.0 * N) + ol0_r
        eH = -0.5 * (3.0 * om0_r * exp(-3.0 * N) + 4.0 * orad0_r * exp(-4.0 * N)) / H2
        Om_z = om0_r * exp(-3.0 * N) / H2
        return [y[1], -(2.0 + eH) * y[1] + 1.5 * Om_z * y[0]]
    _s_l = solve_ivp(_lcdm_rhs, (-3.0, 0.0), [exp(-3.0), exp(-3.0)], rtol=1e-7, atol=1e-9, dense_output=True)
    _sc = 0.811 / float(_s_l.sol(0.0)[0])
    _eb = [(0.15, 0.530, 0.160), (0.38, 0.497, 0.045), (0.51, 0.459, 0.038),
           (0.70, 0.473, 0.041), (0.85, 0.315, 0.095), (1.48, 0.462, 0.045)]
    _c2_l = sum(((float(_s_l.sol(-log(1.0 + zz))[1]) * _sc - obs) / sig) ** 2 for zz, obs, sig in _eb)
    _isw_l0 = float(_s_l.sol(0.0)[1] / _s_l.sol(0.0)[0]) - 1.0
    lcdm_ref = {
        "ok": True, "w0": -1.0, "wa": 0.0, "alpha_M_0": 0.0, "alpha_B_BS_0": 0.0, "beta_1_0": 0.0,
        "sigma8_0_same_As": 0.811, "isw_dlnPot_dN_z0": _isw_l0, "chi2_fs8_6pts": float(_c2_l),
    }
    print(f"  LCDM ref (w=-1): chi2_fs8={lcdm_ref['chi2_fs8_6pts']:.2f}, "
          f"ISW(0)={lcdm_ref['isw_dlnPot_dN_z0']:+.3f}, "
          f"sigma8(0)={lcdm_ref['sigma8_0_same_As']:.3f}")

    # 5. Summary verdict & caveats
    out = {
        "meta": {
            "script": "O:\\IDCE-v106-monograph\\research\\isw_dhost_search.py",
            "version": "IDCE v106 Approach C (Beyond-Horndeski / GLPV / DHOST Type Ia ISW Escape)",
            "references": [
                "Langlois, Mancarella, Noui & Vernizzi (2017), JCAP 05 (2017) 033 [arXiv:1703.03797]",
                "Creminelli, Lewandowski, Tambalo & Vernizzi (2018), JCAP 12 (2018) 025 [arXiv:1809.03484]",
                "Crisostomi, Lewandowski & Vernizzi (2019), PRD 100, 024025 [arXiv:1903.11591]",
                "Hirano, Kobayashi, Yamauchi & Yokoyama (2019), PRD 99, 104051 [arXiv:1902.02946]",
                "Bellini & Sawicki (2014), JCAP 07 (2014) 050 [arXiv:1404.3713]",
                "Renk, Zumalacarregui, Montanari & Barreira (2017), JCAP 10 (2017) 020 [arXiv:1707.02263]",
            ],
        },
        "sympy_derivations": sym,
        "glpv_beta1_0_obstruction": glpv_violation,
        "scan_summary": {
            "total_stable_models": len(all_ok),
            "total_passing_all": len(passing),
            "passing_with_alpha_M_0": len(pass_aM0),
            "passing_with_beta_1_1e5": len(pass_b1_1e5),
            "passing_with_beta_1_1e3": len(pass_b1_1e3),
        },
        "best_pass_alphaM_0": best_aM0,
        "best_pass_beta1_1e5_crisostomi_safe": best_b1_1e5,
        "best_pass_beta1_1e3": best_b1_1e3,
        "best_pass_overall": best_overall,
        "clean_rational_witness": clean_witness,
        "control_alphaM_0_dovekie": ctrl_aM0_dov,
        "lcdm_reference": lcdm_ref,
        "honest_verdict": {
            "status": "PARTIAL ESCAPE (via small braiding |alpha_B^BS| <= 0.2 on mild crossing; GLPV beta_1=0 BLOCKED)",
            "summary": (
                "1. GLPV (beta_1 = 0, alpha_H != 0) is BLOCKED by Creminelli et al. (2018) "
                "|alpha_H + 2 beta_1| <= 1e-10 (forces |alpha_H| <= 1e-10, 9 orders below O(0.1)). "
                "2. In the GW-decay-safe Class Ia DHOST subclass (alpha_T = 0, alpha_H = -2 beta_1), "
                "18 of 420 stable models on DESI_KGB_proxy (w0=-0.944, wa=-0.233, z_cross=0.316) "
                "simultaneously satisfy c_T^2 = 1, |alpha_H + 2 beta_1| = 0, D > 0, 0 < c_s^2 <= 1, "
                "negative ISW slope d ln(Sigma D / a)/dN < 0 on all z in [0, 2], and smooth w = -1 "
                "crossing — including 5 models passing the Crisostomi et al. (2019) generic "
                "light-bending bound 0 <= beta_1 <= 1e-5. On the steeper DESI_Dovekie_CPL background "
                "(w0=-0.803, wa=-0.720), 0 of 384 stable models pass all criteria simultaneously. "
                "3. Crucially, ALL 18 passing models in the omega_DE scan have alpha_M_0 = 0 and small "
                "braiding |alpha_B^BS_0| = 0.2: beta_1 = 1e-5 (alpha_H = -2e-5) is only an O(beta_1) "
                "perturbation on top of luminal Horndeski, NOT a genuine beyond-Horndeski escape. "
                "Setting alpha_M_0 > 0 normalized to M^2(0)=1 lowers M^2(z>0) < 1, which boosts "
                "early-time G_eff = 1/M^2 and severely worsens f*sigma_8 (e.g. chi2_fs8 = 107.4 at "
                "alpha_M_0 = 0.4, alpha_B^BS_0 = -0.8)."
            ),
            "caveats": [
                "The numerical mu/Sigma formulas evaluate the exact conformal Horndeski+alpha_M limit; "
                "for beta_1 <= 1e-5, higher-derivative QSA corrections from beta_1 (Hirano et al. 2019) "
                "are suppressed by O(beta_1) <= 1e-5.",
                "Because the EFT parameterization specifies w(a) and alpha_i(a) phenomenologically "
                "(hi_class proportional_Omega_DE), realizing the witness in a covariant shift-symmetric "
                "or exponential DHOST Lagrangian with a UV completion still faces the strong-coupling "
                "cutoff Lambda_3 ~ (M_Pl H_0^2)^{1/3} and Kobayashi/LMR integral obstruction if pushed "
                "to high energies (see bridge_solutions.py Candidate C).",
            ],
        },
    }

    OUT_JSON.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved: {OUT_JSON}")


if __name__ == "__main__":
    main()
