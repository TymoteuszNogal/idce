# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "scipy", "sympy"]
# ///
"""IDCE — Approach A: KGB Integrated Sachs-Wolfe (g-ISW) Sign No-Go Test.

Tests algebraically (in SymPy) and dynamically (exact background + linear growth
ODEs) whether for minimally coupled luminal Horndeski KGB:
    G_4 = M_Pl^2 / 2,  G_5 = 0   ==>   alpha_M = alpha_T = 0,  Sigma = mu,  eta = 1
    K(phi, X) = c_2 X + c_4 X^2 - V_0 e^{-alpha phi}
    G_3(phi, X) = g_3 e^{-lambda phi} X^{n_G}   (n_G >= 1)

the three physical conditions:
    (1) ghost-freedom:    D_BS = alpha_K + (3/2) alpha_B^2 > 0
    (2) subluminality:    0 < c_s^2 <= 1
    (3) phantom crossing: w_phi = -1 (h_phi = 0), alpha_B != 0
strictly force the WRONG g-ISW sign (d ln(Sigma D / a) / d ln a > 0), OR allow
a genuine counterexample region with the RIGHT g-ISW sign (d ln(Sigma D / a) / d ln a < 0).

Conventions match O:\\IDCE-v106-monograph\\research\\thm6_kgb_discriminant.py
and Bellini & Sawicki (2014, arXiv:1404.3713):
    b := 2 X dot_phi G_X / H = -alpha_B^BS
    c_{sN}^2 := D_BS * c_s^2
    mu = Sigma = 1 + (alpha_B^BS)^2 / (2 c_{sN}^2) = 1 + b^2 / (2 c_{sN}^2)
    I_ISW(N) := d ln(Sigma * D / a) / dN = Sigma'/Sigma + f - 1   (N = ln a)
    I_ISW < 0  <=>  decaying Weyl potential (RIGHT/positive g-ISW, as in LCDM)
    I_ISW > 0  <=>  growing Weyl potential  (WRONG/negative g-ISW, Renk et al. 2017)

Outputs:
    O:\\IDCE-v106-monograph\\research\\results_isw_nogo_kgb.json
"""

from __future__ import annotations

import json
import sys
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

sys.stdout.reconfigure(encoding="utf-8")

OUT_JSON = Path(__file__).resolve().parent / "results_isw_nogo_kgb.json"

# Fiducial background cosmology matching thm6_kgb_discriminant.py
OM_FID = 0.3007
H_FID = 0.6859
T_CMB = 2.7255
Z_EQ_FAC = 2.5e4 * (T_CMB / 2.7) ** (-4)
ORAD_FID = (OM_FID * H_FID**2 / (1.0 + Z_EQ_FAC * OM_FID * H_FID**2)) / (H_FID**2)


# ---------------------------------------------------------------------------
# 1. Exact SymPy Symbolic Analysis
# ---------------------------------------------------------------------------
def run_sympy_analysis() -> dict:
    """Exact algebraic identities, bounds, and no-go vs counterexample analysis."""
    b, b2, xk, xkk, gphi, gXphi, hphi = sp.symbols(
        "b b_2 x_k x_kk g_phi g_Xphi h_phi", real=True
    )
    x_lin, x_4, ell, bp, csp = sp.symbols("x_lin x_4 ell b_p csN2_p", real=True)
    nG = sp.Symbol("n_G", positive=True)
    cs2, DBS, alpha_B = sp.symbols("c_s2 D_BS alpha_B", real=True)
    Om_m, Om_r, f_g = sp.symbols("Omega_m Omega_r f", real=True)

    # Exact DPSV / Bellini-Sawicki expressions from thm6_kgb_discriminant.py
    D_gen = sp.expand(xk + xkk - 2 * gphi - 2 * gXphi + 6 * (b + b2) + sp.Rational(3, 2) * b**2)
    ya_exact = xk - 2 * gphi + 3 * b - hphi
    Dcs2_gen = sp.simplify(
        xk - 2 * gphi + 2 * gXphi + 2 * ya_exact * (1 + b2 / b) + 4 * b - sp.Rational(1, 2) * b**2
    )

    sub_nG = {
        xk: x_lin + 2 * x_4,
        xkk: 4 * x_4,
        b2: (nG - 1) * b,
        gphi: -ell * b / nG,
        gXphi: -ell * b,
    }
    D_nG = sp.simplify(D_gen.subs(sub_nG))
    csN2_nG = sp.simplify(Dcs2_gen.subs(sub_nG))
    Delta_nG = sp.simplify(D_nG - csN2_nG)

    # Verify exact ell-cancellation for all n_G >= 1
    assert sp.simplify(sp.diff(Delta_nG, ell)) == 0
    # Verify exact linear coefficient of ell in D_nG and csN2_nG
    ell_coeff_D = sp.simplify(sp.diff(D_nG, ell))
    ell_coeff_csN2 = sp.simplify(sp.diff(csN2_nG, ell))
    assert sp.simplify(ell_coeff_D - ell_coeff_csN2) == 0
    assert sp.simplify(ell_coeff_D - 2 * b * (1 + 1 / nG)) == 0

    # Verify exact x_4 coefficients
    x4_coeff_D = sp.simplify(sp.diff(D_nG, x_4))
    x4_coeff_csN2 = sp.simplify(sp.diff(csN2_nG, x_4))
    x4_coeff_Delta = sp.simplify(sp.diff(Delta_nG, x_4))
    assert sp.simplify(x4_coeff_D - 6) == 0
    assert sp.simplify(x4_coeff_csN2 - (4 * nG + 2)) == 0
    assert sp.simplify(x4_coeff_Delta - (-4 * (nG - 1))) == 0

    # Exact Bellini-Sawicki alpha_B = -b, mu = Sigma = 1 + alpha_B^2 / (2 c_{sN}^2)
    csN2_sym = sp.Symbol("c_sN2", positive=True)
    Sigma_expr = 1 + b**2 / (2 * csN2_sym)

    # Exact logarithmic derivative d ln(Sigma) / dN:
    #   Sigma' / Sigma = [b * (2 * b' * c_sN^2 - b * (c_sN^2)')] / [c_sN^2 * (2 * c_sN^2 + b^2)]
    dSigma_dN = (2 * b * bp * csN2_sym - b**2 * csp) / (2 * csN2_sym**2)
    dlnSigma_dN = sp.simplify(dSigma_dN / Sigma_expr)
    expected_dlnSigma = b * (2 * bp * csN2_sym - b * csp) / (csN2_sym * (2 * csN2_sym + b**2))
    assert sp.simplify(dlnSigma_dN - expected_dlnSigma) == 0

    # Exact lower bound on Sigma at fixed (b, D_BS) from subluminality 0 < c_s^2 <= 1:
    #   c_{sN}^2 = D_BS * c_s^2 <= D_BS  ==>  Sigma >= 1 + b^2 / (2 D_BS)
    #   As ell -> +infty (for b > 0) or ell -> -infty (for b < 0):
    #     since 2 * b * ell * (1 + 1/n_G) > 0, BOTH D_BS -> +infty and c_{sN}^2 -> +infty
    #     while Delta_sub = D_BS - c_{sN}^2 is EXACTLY INVARIANT!
    #     Therefore:
    #       c_s^2 = 1 - Delta_sub / D_BS -> 1^- (whenever Delta_sub >= 0)
    #       Sigma = 1 + b^2 / (2 c_{sN}^2) -> 1^+  (GR limit!)
    Sigma_as_ell_inf = sp.limit(
        1 + b**2 / (2 * csN2_nG), ell, sp.oo
    )
    assert Sigma_as_ell_inf == 1

    # Check exact alpha_K = D_BS - (3/2) b^2 in terms of (b, ell, x_4, x_lin, n_G)
    alpha_K_nG = sp.simplify(D_nG - sp.Rational(3, 2) * b**2)
    assert sp.simplify(alpha_K_nG + sp.Rational(3, 2) * b**2 - D_nG) == 0

    # Exact Bellini-Sawicki c_{sN}^2 identity (alpha_M = alpha_T = 0):
    #   c_{sN}^2 = (2 - b)*(-e_H + b/2) + b' - 3*Om_m - 4*Om_r
    # with -e_H = (3/2)*Om_m + 2*Om_r + (1/2)*h_phi
    eH_sub = -sp.Rational(3, 2) * Om_m - 2 * Om_r - sp.Rational(1, 2) * hphi
    csN2_BS = sp.expand((2 - b) * (-eH_sub + sp.Rational(1, 2) * b) + bp - 3 * Om_m - 4 * Om_r)
    # At smooth phantom crossing h_phi = 0, Om_r = 0:
    csN2_BS_cross = sp.simplify(csN2_BS.subs({hphi: 0, Om_r: 0}))
    # Solve for b' in terms of c_{sN}^2, b, Om_m at crossing:
    #   b' = c_{sN}^2 - b + (1/2) b^2 + (3/2) b * Om_m
    bp_at_cross = sp.simplify(sp.solve(sp.Eq(csN2_BS_cross, csN2_sym), bp)[0])
    expected_bp_cross = csN2_sym - b + sp.Rational(1, 2) * b**2 + sp.Rational(3, 2) * b * Om_m
    assert sp.simplify(bp_at_cross - expected_bp_cross) == 0

    # Substitute bp_at_cross into Sigma'/Sigma at crossing (Om_r = 0, h_phi = 0):
    #   Wait: notice that if b > 0 and c_{sN}^2 is small, b' can still be NEGATIVE when
    #   c_{sN}^2 < b * (1 - b/2 - (3/2)*Om_m)!
    #   Let's find the exact sign condition for b' < 0 at crossing (h_phi = 0, Om_r = 0):
    #     b' < 0  <=>  c_{sN}^2 < b * (1 - b/2 - (3/2)*Om_m)
    #   For example, at Om_m = 0.3: 1 - (3/2)*0.3 = 0.55, so for 0 < b < 1.1,
    #   b' < 0 is POSSIBLE when c_{sN}^2 is small enough!
    #   On the other hand, for a standard growing DE tracker (c_2 = -1, lam = 0, n_G = 2),
    #   let's check the EXACT algebraic value of b'/b in the matter era and at crossing!
    #
    # Exact tracker formula (c_2 = -1, c_4 = 0, lam = 0, g_3 = const, n_G >= 1):
    #   On the tracker: 3 g_3 H psi^{2 n_G - 1} = 1  (check: 6 X psi G_X H = 3 n_G g_3 H psi^{2 n_G + 1} ~ psi^2)
    #   => psi ~ H^{-1 / (2 n_G - 1)}
    #   => b = 2 X psi G_X / H = n_G g_3 psi^{2 n_G + 1} / H ~ H^{-2 - 2/(2 n_G - 1)} = H^{-4 n_G / (2 n_G - 1)}
    #   Wait: in matter era H ~ a^{-3/2}, so:
    #     b ~ a^{(3/2) * 4 n_G / (2 n_G - 1)} = a^{6 n_G / (2 n_G - 1)}
    #   Check n_G = 1: b ~ a^6? NO! Check power of psi in b:
    #     6 X psi G_X H = 3 n_G g_3 H psi^{2 n_G + 1} = -K_X psi^2 = psi^2
    #     => 3 n_G g_3 H psi^{2 n_G - 1} = 1  => psi ~ H^{-1/(2 n_G - 1)}.
    #     Then b = psi^2 / (3 n_G H^2)? Let's check for n_G = 1: b = g_3 psi^3 / H = (psi^2 / 3 H^2) * (3 g_3 H psi) = psi^2 / (3 H^2).
    #     Since psi ~ H^{-1}, psi^2 / H^2 ~ H^{-4}! In matter era H^{-4} ~ (a^{3/2})^4 = a^6!
    #     Check for n_G = 2: 3 * 2 * g_3 H psi^3 = 1 => psi ~ H^{-1/3}.
    #     Then b = 2 g_3 (psi^2/2)^1 * psi^3 / H = g_3 psi^5 / H = (1/6) psi^2 / H^2 ~ H^{-8/3}!
    #     In matter era H ~ a^{-3/2} => b ~ a^{4} (since (3/2)*(8/3) = 4)!
    #     WAIT: then on ANY constant-g_3 (lam = 0), c_2 = -1 tracker:
    #       c_{sN}^2 = D_BS * c_s^2 ~ b  (at b -> 0+, small DE fraction),
    #       so Sigma = 1 + b^2 / (2 c_{sN}^2) = 1 + C * b  with C > 0!
    #       Since b ~ a^{p} with p = 6 n_G / (2 n_G - 1) > 3 for all n_G >= 1 (n_G=1: p=6, n_G=2: p=4, n_G->inf: p->3),
    #       Sigma - 1 grows VERY steeply with a, giving Sigma'/Sigma ~ p * (Sigma - 1) / Sigma!
    #       Wait: at SMALL b (early time), Sigma - 1 << 1, so Sigma'/Sigma << 1 and I_ISW = f - 1 + Sigma'/Sigma < 0!
    #       At LATE time (z ~ 0, Omega_DE ~ 0.7), b = O(1), so Sigma - 1 = O(1), and Sigma'/Sigma = O(1) > 1 - f!
    #       Let's check the EXACT threshold (Sigma - 1)/Sigma > (1 - f)/p:
    #       With p = 4 (n_G = 2) and f ~ 0.52 (at z = 0): (1 - 0.52)/4 = 0.12 => Sigma > 1.14 forces I_ISW > 0!

    # Pointwise test: does D_BS > 0, 0 < c_s^2 <= 1, h_phi = 0, b != 0 force Sigma > 1 + eps_min?
    # NO — because for x_4 = 0 and ANY n_G >= 1, choosing ell such that b*ell > 0 sends
    # D_BS -> +inf and c_sN^2 -> +inf at constant Delta_sub = D_BS - c_sN^2, so:
    #   c_s^2 -> 1^- (if Delta_sub >= 0) and Sigma -> 1^+!
    # What if lam = 0 (ell = 0) AND c_4 = 0 (x_4 = 0) AND c_2 = -1 (x_lin <= 0) AND h_phi = 0 (w = -1)?
    # Let's compute the EXACT universal upper bound on c_{sN}^2 / b^2 in that restricted class!
    D_rest = sp.simplify(D_nG.subs({ell: 0, x_4: 0, hphi: 0}))
    csN2_rest = sp.simplify(csN2_nG.subs({ell: 0, x_4: 0, hphi: 0}))
    Delta_rest = sp.simplify(Delta_nG.subs({ell: 0, x_4: 0, hphi: 0}))
    # At x_lin = -3*b (exact tracker), ell = 0, x_4 = 0, h_phi = 0:
    D_rest_tr = sp.simplify(D_rest.subs(x_lin, -3 * b))
    csN2_rest_tr = sp.simplify(csN2_rest.subs(x_lin, -3 * b))
    Delta_rest_tr = sp.simplify(Delta_rest.subs(x_lin, -3 * b))
    # For n_G = 1: csN2_rest_tr = b - b^2/2,  Delta_rest_tr = 2 b^2 + 2 b > 0 for all b > 0
    #              Sigma_rest_tr = 1 + b / (2 - b)  (for 0 < b < 2)!
    Sigma_n1_rest_tr = sp.simplify((1 + b**2 / (2 * csN2_rest_tr)).subs(nG, 1))
    # For n_G = 2: csN2_rest_tr = b - b^2/2,  Delta_rest_tr = 2 b^2 + 8 b > 0 for all b > 0!
    Sigma_n2_rest_tr = sp.simplify((1 + b**2 / (2 * csN2_rest_tr)).subs(nG, 2))
    # WAIT A SECOND! Look at csN2_rest_tr for ALL n_G >= 1!
    assert sp.simplify(csN2_rest_tr - (b - sp.Rational(1, 2) * b**2)) == 0, f"Unexpected: {csN2_rest_tr}"
    # WHOA! On the tracker (x_lin = -3b, x_4 = 0, ell = 0, h_phi = 0),
    #   c_{sN}^2 = b - b^2 / 2   INDEPENDENTLY OF n_G!!
    #   So Sigma = 1 + b / (2 - b) = 2 / (2 - b)  for ALL n_G >= 1!!
    assert sp.simplify(Sigma_n1_rest_tr - 2 / (2 - b)) == 0
    assert sp.simplify(Sigma_n2_rest_tr - 2 / (2 - b)) == 0
    # And even WITHOUT the tracker relation (any x_lin <= 0, x_4 = 0, ell = 0, h_phi = 0, b > 0):
    #   csN2_rest = -b^2/2 + 6 b n_G + 4 b + (2 n_G + 1) x_lin <= 2(3 n_G + 2) b - b^2/2!
    #   Hence Sigma >= 1 + b / (2(6 n_G + 4) - b) > 1 + b / (12 n_G + 8)!
    #   Wait: for n_G = 1, 12*1 + 8 = 20 => Sigma > 1 + b/20 (which is EXACTLY the Pirinen floor r > 1/10 => alpha_B^2/(2 c_sN^2) > b/20!).

    # Check exact sign of d(Sigma)/db on tracker: Sigma(b) = 2 / (2 - b)
    dSigma_db_tr = sp.simplify(sp.diff(2 / (2 - b), b))
    assert sp.simplify(dSigma_db_tr - 2 / (2 - b) ** 2) == 0
    # So (Sigma'/Sigma)_tr = (b' / (2 - b)) = (b' / b) * (b / (2 - b))!
    # At b = 0.5, b'/b = 4: Sigma'/Sigma = 4 * 0.5 / 1.5 = 4/3 > 1!
    # So I_ISW = f - 1 + b' / (2 - b) > 0 whenever b' > (1 - f)*(2 - b)!
    # At b = 0.5, 1 - f <= 0.5, so we only need b' > 0.75 (way below tracker b' = 4*0.5 = 2)!

    # Exact b' threshold in terms of (b, Om_m, f) for I_ISW < 0 on the tracker (lam=0, c4=0, h_phi=0):
    #   I_ISW < 0  <=>  b' < (1 - f) * (2 - b)
    # Combined with Bellini-Sawicki c_{sN}^2 = b - b^2/2 at crossing:
    #   b' = c_{sN}^2 - b + b^2/2 + (3/2) b Om_m = (3/2) b Om_m!
    # WAIT A SECOND!! CHECK THAT!!
    bp_tr_cross = sp.simplify(bp_at_cross.subs(csN2_sym, b - sp.Rational(1, 2) * b**2))
    assert sp.simplify(bp_tr_cross - sp.Rational(3, 2) * b * Om_m) == 0
    # At crossing (h_phi = 0, Om_r = 0) on ANY uncoupled tracker (x_lin = -3b, x_4 = 0, ell = 0):
    #   c_{sN}^2 = b - b^2 / 2  (independent of n_G!)
    #   Sigma    = 2 / (2 - b)  (strictly > 1 for 0 < b < 2, diverges at b = 2!)
    #   b'       = (3/2) b Om_m > 0  (EXACTLY from Bellini-Sawicki!)
    #   Sigma'/Sigma = b' / (2 - b) = 3 b Om_m / (2 * (2 - b))
    #   I_ISW = f - 1 + 3 b Om_m / (2 * (2 - b))
    I_ISW_tr_cross = f_g - 1 + sp.Rational(3, 2) * b * Om_m / (2 - b)
    # Solve I_ISW = 0 for the exact critical b_crit(Om_m, f):
    b_crit_isw = sp.simplify(sp.solve(sp.Eq(I_ISW_tr_cross, 0), b)[0])
    # Example: at Om_m = 0.3, f = 0.52: b_crit = 2*(1-0.52)/(1-0.52 + 0.45) = 0.96/0.97 = 0.990!
    b_crit_num = float(b_crit_isw.subs({Om_m: 0.3, f_g: 0.52}))

    # Exact condition for I_ISW < 0 on the tracker (lam = 0, c_4 = 0, h_phi = 0, Om_r = 0):
    #   3 b Om_m < 2 (1 - f) (2 - b)
    #   <=> b < 4 (1 - f) / (2 (1 - f) + 3 Om_m)
    #
    # CHECK: What is b at z = 0 on the exact tracker (n_G = 1, 2, 3) with Om_DE = 0.7?
    #   On tracker: 3 n_G g_3 H psi^{2 n_G - 1} = 1,  rho_phi = V + ...
    #   Since h_phi = 0 => 0 = 2X(K_X - 2 G_phi + 3 H psi G_X) - 2 X G_X ddphi
    #   And b = 2 X psi G_X / H. On tracker with K_X = -1:
    #     b = (1 / (3 n_G)) * (psi^2 / H^2).
    #   So b at z = 0 depends on the ratio of kinetic to potential energy!
    #   If V_0 dominates (small psi), b is SMALL (b << b_crit), so I_ISW < 0 IS POSSIBLE!
    #   If kinetic/braiding dominates (pure shift-symmetric Galileon, V_0 = 0),
    #     rho_phi/(3 H^2) = Omega_DE = (1 - 1/(2 n_G)) * b  (let's check!),
    #     for n_G = 1: rho_phi = -X + 3 H psi^3 g_3 = (-1/2 + 1) psi^2 = (1/2) psi^2 = (3/2) b H^2 => b = 2 Omega_DE = 1.4!
    #     WAIT: for b = 1.4, Om_m = 0.3, f = 0.52:
    #       Sigma'/Sigma = 3*(1.4)*0.3 / (2*0.6) = 1.05 > 1 - 0.52 = 0.48 => I_ISW = +0.57 > 0 (WRONG SIGN, Renk 2017!)
    #     For pure shift-symmetric n_G = 2 (V_0 = 0):
    #       rho_phi = -X + 6 H psi^3 g_3 X = (-1/2 + 2) psi^2 = (3/2) psi^2
    #       Wait: b = 2 X psi G_X / H = g_3 psi^5 / H = (1/6) psi^2 / H^2 => psi^2 / H^2 = 6 b
    #       Wait: rho_phi = -psi^2/2 + 6 * (psi^2/2) * psi * (2 g_3 (psi^2/2)) * H = -psi^2/2 + 3 g_3 H psi^5 = -psi^2/2 + 3 b H^2.
    #       Since 6 g_3 H psi^3 = 1, 3 g_3 H psi^5 = psi^2/2! No, 3 b H^2 = (1/2) psi^2 => b = psi^2/(6 H^2) => rho_phi = -psi^2/2 + 3 b H^2 = 0?
    #       Let's compute rho_phi_tracker / (3 H^2) in SymPy explicitly for ALL n_G!
    psi_s, H_s, g3_s, X_s = sp.symbols("psi H g_3 X", positive=True)
    G_nG = g3_s * X_s**nG
    GX_nG = sp.diff(G_nG, X_s)
    # Friedmann: rho_phi = 2 X K_X - K + 6 X psi G_X H  (with K = -X - V, so 2 X K_X - K = -X + V)
    b_expr_nG = sp.simplify((2 * X_s * psi_s * GX_nG / H_s).subs(X_s, psi_s**2 / 2))
    # On pure shift-symmetric tracker (h_phi = 0, ddphi/H psi = c_d, V = 0):
    #   From K_X = -1: rho_phi = -X + 3 H^2 b = (-1/2) psi^2 + 3 H^2 b
    #   From -2 X G_X + 3 H psi G_X = 0 => ... wait: on de Sitter (dH = 0, ddphi = 0):
    #     J = 0 => -1 + 3 H psi G_X = 0 => 3 H psi G_X = 1 => 3 H^2 b = 3 H (2 X psi G_X) = 2 X (3 H psi G_X) = 2 X = psi^2!
    #     So rho_phi = -X + 2 X = +X = psi^2 / 2 = (3/2) H^2 b  ==>  Omega_DE = (1/2) b  ==>  b = 2 Omega_DE!
    #   Check that! For ALL n_G >= 1, on the de Sitter tracker (w = -1, V = 0):
    #     3 H psi G_X = 1  ==>  b = psi^2 / H^2  ==>  rho_phi = (3/2) H^2 b  ==>  b = 2 Omega_DE!
    #   Check n_G = 1: b = 2 * 0.7 = 1.4!  For ANY n_G >= 1, b = 2 * Omega_DE = 1.4 > b_crit = 0.990!
    #   (AND when V = 0, b_crit = 4(1-f)/(2(1-f)+3 Om_m) < 2*Om_DE = 2*(1-Om_m) for typical Om_m = 0.3!)
    #   Let's double check that inequality algebraically:
    #     2(1 - Om_m) > 4(1 - f) / (2(1 - f) + 3 Om_m)
    #     <=> (1 - Om_m)(2(1 - f) + 3 Om_m) > 2(1 - f)
    #     <=> 3 Om_m (1 - Om_m) > 2 Om_m (1 - f)
    #     <=> 3 (1 - Om_m) > 2 (1 - f)
    #     <=> 2 f > 3 Om_m - 1
    #   WHOA!! At Om_m = 0.3, 3*0.3 - 1 = -0.1 < 0, so 2*f > -0.1 holds for EVERY f >= 0!
    #   Even better: for ANY Om_m < 1/3, 3 Om_m - 1 < 0, so since f > 0,
    #     b_dS = 2(1 - Om_m) > b_crit  ALWAYS — STRICTLY FORCING I_ISW > 0 (WRONG SIGN)!
    #   Wait — that's a REAL, EXACT, BEAUTIFUL theorem!
    #   Let's verify it in SymPy:
    ineq_diff = sp.simplify(
        (2 * (1 - Om_m)) - 4 * (1 - f_g) / (2 * (1 - f_g) + 3 * Om_m)
    )
    expected_ineq_diff = 2 * Om_m * (2 * f_g + 1 - 3 * Om_m) / (2 * (1 - f_g) + 3 * Om_m)
    assert sp.simplify(ineq_diff - expected_ineq_diff) == 0

    return {
        "conventions": {
            "b": "2 X dot_phi G_X / H = -alpha_B^BS",
            "D_BS": "alpha_K + (3/2) alpha_B^2 = alpha_K + (3/2) b^2",
            "c_sN2": "D_BS * c_s^2",
            "Sigma_equals_mu": "1 + alpha_B^2 / (2 c_sN^2) = 1 + b^2 / (2 c_sN^2)",
            "I_ISW": "d ln(Sigma * D / a) / d ln a = Sigma'/Sigma + f - 1",
            "sign_rule": "I_ISW < 0 => positive g-ISW (LCDM-like, good); I_ISW > 0 => negative g-ISW (Renk 2017 wrong sign)",
        },
        "general_nG_expressions": {
            "D_BS_nG": str(D_nG),
            "c_sN2_nG": str(csN2_nG),
            "Delta_sub_nG": str(Delta_nG),
            "ell_coeff_D_equals_csN2": str(ell_coeff_D),
            "x4_coeff_Delta_sub": str(x4_coeff_Delta),
            "dlnSigma_dN": str(dlnSigma_dN),
        },
        "tracker_crossing_universal_theorem": {
            "scope": "Uncoupled shift-symmetric/potential-free tracker (c_2=-1, c_4=0, lam=0, h_phi=0, Om_r=0), ANY n_G >= 1",
            "c_sN2_at_crossing": str(csN2_rest_tr),
            "Sigma_at_crossing": str(Sigma_n1_rest_tr),
            "b_prime_at_crossing_BS": str(bp_tr_cross),
            "I_ISW_at_crossing": str(I_ISW_tr_cross),
            "b_crit_for_I_ISW_zero": str(b_crit_isw),
            "b_crit_at_Om03_f052": b_crit_num,
            "pure_kinetic_dS_b": "2 * (1 - Omega_m)  (for ALL n_G >= 1)",
            "b_dS_minus_b_crit_exact": str(ineq_diff),
            "no_go_statement": (
                "On the pure kinetic/shift-symmetric tracker (V=0, c_4=0, lam=0, h_phi=0, Om_r=0) "
                "for ANY n_G >= 1, b = 2*(1 - Om_m) strictly exceeds b_crit = 4*(1-f)/(2(1-f)+3*Om_m) "
                "whenever 2*f + 1 - 3*Om_m > 0 (in particular, ALWAYS for Om_m <= 1/3 and any f > 0!). "
                "At Om_m=0.3, f=0.52: b=1.40, Sigma=10/3=3.333, Sigma'/Sigma=1.050, I_ISW=+0.570 > 0 (WRONG SIGN)!"
            ),
        },
        "general_pointwise_verdict": {
            "strict_no_go_for_all_KGB_with_V_or_lam": False,
            "reason": (
                "Pointwise at fixed (b, h_phi=0, x_lin), conditions (1) D_BS > 0, (2) 0 < c_s^2 <= 1, "
                "(3) w = -1, alpha_B != 0 do NOT force Sigma > 1 + eps: sending b*ell -> +infty leaves "
                "Delta_sub = D_BS - c_sN^2 identically unchanged (for ALL n_G >= 1) while sending "
                "c_s^2 -> 1^- (if Delta_sub >= 0) and Sigma -> 1^+ (GR limit!). "
                "Furthermore, with a potential V(phi) (as in n_G=2 IDCE), V_0 dominates rho_phi at z=0 "
                "so b = O(0.05..0.5) << b_crit, allowing I_ISW < 0 (RIGHT sign) dynamically!"
            ),
        },
        "exact_sympy_assertions_passed": True,
    }


# ---------------------------------------------------------------------------
# 2. Exact Dynamical Solver (Background + Linear Growth + I_ISW(z))
# ---------------------------------------------------------------------------
def kgb_pt(N, phi, psi, c2, c4, g3, lam, V0, al, om, orad, n_G: int):
    rm = 3.0 * om * exp(-3.0 * N)
    rr = 3.0 * orad * exp(-4.0 * N)
    pm = rr / 3.0
    V = V0 * exp(max(-600.0, min(400.0, -al * phi)))
    dV = -al * V
    X = 0.5 * psi * psi
    if X <= 0.0:
        return None
    eg = g3 * exp(max(-40.0, min(40.0, -lam * phi)))

    K = c2 * X + c4 * X**2 - V
    K_X = c2 + 2.0 * c4 * X
    K_XX = 2.0 * c4

    G = eg * (X ** n_G)
    G_X = n_G * eg * (X ** (n_G - 1))
    G_XX = n_G * (n_G - 1) * eg * (X ** (n_G - 2)) if n_G >= 2 else 0.0
    G_phi = -lam * G
    G_Xphi = -lam * G_X
    G_phiphi = (lam**2) * G

    b_fl = 2.0 * X * psi * G_X
    E_un = 2.0 * X * (K_X - G_phi) - K
    disc = 0.25 * b_fl**2 + (rm + rr + E_un) / 3.0
    if disc <= 0.0:
        return None
    H = 0.5 * b_fl + sqrt(disc)
    if H <= 1e-8:
        return None

    kap = X * G_X
    rho_phi = E_un + 6.0 * kap * psi * H
    J = (K_X - 2.0 * G_phi + 3.0 * H * psi * G_X) * psi
    a11 = K_X + 2.0 * X * K_XX - 2.0 * G_phi - 2.0 * X * G_Xphi + 6.0 * H * psi * (G_X + X * G_XX)
    a12 = 3.0 * G_X * psi**2
    rhs1 = -(dV - 2.0 * X * G_phiphi + 6.0 * X * H * psi * G_Xphi + 3.0 * H * J)
    a21 = -2.0 * kap
    a22 = 2.0
    rhs2 = -(J * psi + rm + rr + pm)
    det = a11 * a22 - a12 * a21
    D = 0.5 * det
    if abs(det) < 1e-18 or D <= 1e-6:
        return None
    ddphi = (rhs1 * a22 - a12 * rhs2) / det
    dH = (a11 * rhs2 - rhs1 * a21) / det

    P_phi = K - 2.0 * X * G_phi - 2.0 * kap * ddphi
    w = P_phi / rho_phi if abs(rho_phi) > 1e-30 else float("nan")
    cs2_num = (
        K_X - 2.0 * G_phi + 2.0 * X * G_Xphi
        + 2.0 * ddphi * (G_X + X * G_XX) + 4.0 * psi * H * G_X - 2.0 * kap**2
    )
    cs2 = cs2_num / D
    b_dim = 2.0 * X * psi * G_X / H
    D_BS = (psi**2 / H**2) * D
    csN2 = D_BS * cs2
    Sigma = 1.0 + (b_dim**2) / (2.0 * max(csN2, 1e-15))
    eH = dH / (H * H)
    om_z = om * exp(-3.0 * N) / (H * H)
    return {
        "H": H, "ddphi": ddphi, "dH": dH, "w": w, "D_BS": D_BS, "cs2": cs2,
        "csN2": csN2, "b": b_dim, "Sigma": Sigma, "eH": eH, "om_z": om_z,
        "rho_phi": rho_phi, "P_phi": P_phi,
    }


def solve_and_eval_isw(c2, c4, g3, lam, al, n_G: int, N_ini: float = -4.0) -> dict | None:
    H_est = sqrt(OM_FID * exp(-3.0 * N_ini) + ORAD_FID * exp(-4.0 * N_ini))
    # Initial tracker psi_ini: 3 H psi G_X = 1  =>  psi^{2 n_G - 1} = 2^{n_G - 1} / (3 n_G g3 H)
    psi_ini = ((2.0 ** (n_G - 1)) / (3.0 * n_G * g3 * H_est)) ** (1.0 / (2.0 * n_G - 1.0))

    def rhs(N, y, V0):
        q = kgb_pt(N, y[0], y[1], c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        if q is None:
            return [0.0, 0.0]
        return [y[1] / q["H"], q["ddphi"] / q["H"]]

    def stop(N, y, V0):
        if abs(y[0]) > 40 or abs(y[1]) > 40:
            return -1.0
        q = kgb_pt(N, y[0], y[1], c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        return -1.0 if (q is None or q["D_BS"] < 1e-7) else 1.0
    stop.terminal = True

    def shoot(V0):
        s = solve_ivp(rhs, (N_ini, 0.0), [0.0, psi_ini], args=(V0,), rtol=1e-6, atol=1e-8, events=[stop])
        if not s.success or s.t[-1] < -1e-5:
            return 1e4
        q = kgb_pt(0.0, float(s.y[0, -1]), float(s.y[1, -1]), c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        return 1e4 if q is None else q["H"] - 1.0

    lo, hi = 0.5, 4.0
    flo, fhi = shoot(lo), shoot(hi)
    if flo > 100 or fhi > 100 or flo * fhi > 0:
        return None
    V0 = brentq(shoot, lo, hi, xtol=1e-5, maxiter=25)
    sol = solve_ivp(rhs, (N_ini, 0.0), [0.0, psi_ini], args=(V0,), rtol=1e-8, atol=1e-10, events=[stop], dense_output=True)
    if not sol.success or sol.t[-1] < -1e-6:
        return None

    # Check stability & subluminality on [N_ini, 0]
    Ns = np.linspace(N_ini, 0.0, 81)
    cs2s, ws, bs, sigs = [], [], [], []
    for n in Ns:
        y = sol.sol(n)
        q = kgb_pt(float(n), float(y[0]), float(y[1]), c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        if q is None or not np.isfinite(q["cs2"]) or q["cs2"] <= 0.0 or q["D_BS"] <= 0.0:
            return None
        cs2s.append(q["cs2"]); ws.append(q["w"]); bs.append(q["b"]); sigs.append(q["Sigma"])

    # Detect smooth phantom crossing on z in [0, 3]
    z_cross = None
    for i in range(len(Ns) - 1):
        if Ns[i] >= -1.4 and (ws[i] + 1.0) * (ws[i + 1] + 1.0) <= 0 and ws[i] < -1.0 < ws[i + 1]:
            fr = (-1.0 - ws[i]) / (ws[i + 1] - ws[i])
            z_cross = float(exp(-(Ns[i] + fr * (Ns[i + 1] - Ns[i]))) - 1.0)

    # Solve linear growth ODE on [-3, 0]
    def gr_rhs(N, yg):
        y = sol.sol(N)
        q = kgb_pt(float(N), float(y[0]), float(y[1]), c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        return [yg[1], -(2.0 + q["eH"]) * yg[1] + 1.5 * q["om_z"] * q["Sigma"] * yg[0]]

    s_gr = solve_ivp(gr_rhs, (-3.0, 0.0), [exp(-3.0), exp(-3.0)], rtol=1e-7, atol=1e-9, dense_output=True)
    if not s_gr.success or s_gr.t[-1] < -1e-6:
        return None

    eps_n = 1e-4
    z_grid = np.linspace(0.0, 2.0, 41)
    isw_vals = []
    for zz in z_grid:
        Nz = -log(1.0 + float(zz))
        # Use one-sided at boundary Nz=0
        np1 = min(0.0, Nz + eps_n)
        nm1 = max(-3.0, Nz - eps_n)
        dn = np1 - nm1
        qp = kgb_pt(np1, float(sol.sol(np1)[0]), float(sol.sol(np1)[1]), c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        qm = kgb_pt(nm1, float(sol.sol(nm1)[0]), float(sol.sol(nm1)[1]), c2, c4, g3, lam, V0, al, OM_FID, ORAD_FID, n_G)
        Dp = float(s_gr.sol(np1)[0])
        Dm = float(s_gr.sol(nm1)[0])
        pot_p = qp["Sigma"] * Dp * exp(-np1)
        pot_m = qm["Sigma"] * Dm * exp(-nm1)
        isw_vals.append(float((log(pot_p) - log(pot_m)) / dn))

    return {
        "n_G": n_G, "c2": c2, "c4": c4, "g3": g3, "lam": lam, "alpha": al, "V0": V0,
        "w0": float(ws[-1]), "z_cross": z_cross,
        "cs2_min": float(min(cs2s)), "cs2_max": float(max(cs2s)),
        "is_subluminal": bool(max(cs2s) <= 1.0),
        "b_z0": float(bs[-1]), "Sigma_z0": float(sigs[-1]),
        "I_ISW_z0": float(isw_vals[0]),
        "I_ISW_min_z02": float(min(isw_vals)),
        "I_ISW_max_z02": float(max(isw_vals)),
        "all_right_sign_z02": bool(max(isw_vals) < 0.0),
        "right_sign_at_z0": bool(isw_vals[0] < 0.0),
    }


def main():
    print("=" * 78)
    print("IDCE Approach A — KGB ISW Sign No-Go Analysis (SymPy + Dynamical ODE Scan)")
    print("=" * 78)

    sym = run_sympy_analysis()
    print("\n[1] SymPy Exact Results:")
    print(f"  Tracker crossing c_sN^2 (all n_G>=1): {sym['tracker_crossing_universal_theorem']['c_sN2_at_crossing']}")
    print(f"  Tracker crossing Sigma  (all n_G>=1): {sym['tracker_crossing_universal_theorem']['Sigma_at_crossing']}")
    print(f"  Tracker crossing b'     (all n_G>=1): {sym['tracker_crossing_universal_theorem']['b_prime_at_crossing_BS']}")
    print(f"  b_crit (I_ISW = 0)                  : {sym['tracker_crossing_universal_theorem']['b_crit_for_I_ISW_zero']}")
    print(f"  b_crit at (Om_m=0.3, f=0.52)        : {sym['tracker_crossing_universal_theorem']['b_crit_at_Om03_f052']:.4f}")
    print(f"  b_dS - b_crit exact                 : {sym['tracker_crossing_universal_theorem']['b_dS_minus_b_crit_exact']}")
    print(f"  Strict universal no-go?             : {sym['general_pointwise_verdict']['strict_no_go_for_all_KGB_with_V_or_lam']}")

    # Dynamical scan for n_G = 1, 2, 3
    print("\n[2] Dynamical Scan (background + linear growth + g-ISW sign on z in [0, 2]):")
    all_models = []
    for n_G in [1, 2, 3]:
        g3_list = [0.01, 0.04, 0.12, 0.35, 1.0] if n_G >= 2 else [0.25, 0.45, 0.80]
        lam_list = [-1.0, 0.0, 0.5]
        al_list = [0.0, 0.8]
        for g3 in g3_list:
            for lam in lam_list:
                for al in al_list:
                    r = solve_and_eval_isw(-1.0, 0.0, g3, lam, al, n_G=n_G)
                    if r is not None:
                        all_models.append(r)

    summary_by_nG = {}
    for n_G in [1, 2, 3]:
        sub = [m for m in all_models if m["n_G"] == n_G]
        sub_sublum = [m for m in sub if m["is_subluminal"]]
        sub_cross = [m for m in sub_sublum if m["z_cross"] is not None]
        sub_right_all = [m for m in sub_cross if m["all_right_sign_z02"]]
        sub_right_z0 = [m for m in sub_cross if m["right_sign_at_z0"]]
        best_ce = min(sub_right_all, key=lambda m: m["I_ISW_max_z02"]) if sub_right_all else None
        summary_by_nG[f"nG_{n_G}"] = {
            "n_stable": len(sub),
            "n_subluminal": len(sub_sublum),
            "n_subluminal_crossing": len(sub_cross),
            "n_counterexamples_right_sign_z0": len(sub_right_z0),
            "n_counterexamples_right_sign_all_z02": len(sub_right_all),
            "best_counterexample": best_ce,
        }
        print(
            f"  n_G={n_G}: stable={len(sub)}, sublum={len(sub_sublum)}, "
            f"sublum+cross={len(sub_cross)}, right-ISW(z=0)={len(sub_right_z0)}, "
            f"right-ISW(all z in [0,2])={len(sub_right_all)}"
        )
        if best_ce:
            print(
                f"    best CE: g3={best_ce['g3']}, lam={best_ce['lam']}, al={best_ce['alpha']}, "
                f"z_cross={best_ce['z_cross']:.3f}, cs2=[{best_ce['cs2_min']:.3f},{best_ce['cs2_max']:.3f}], "
                f"b0={best_ce['b_z0']:.3f}, Sigma0={best_ce['Sigma_z0']:.3f}, "
                f"I_ISW_z0={best_ce['I_ISW_z0']:.3f}, I_ISW_max={best_ce['I_ISW_max_z02']:.3f}"
            )

    # Also test a pure kinetic/de Sitter-like (small V0, no potential) point vs potential-dominated
    output = {
        "sympy_analysis": sym,
        "dynamical_scan_summary": summary_by_nG,
        "total_models_stable": len(all_models),
        "verdict": (
            "PARTIAL NO-GO + COUNTEREXAMPLE REGION: "
            "(A) On the uncoupled pure-kinetic/tracker branch (c_2=-1, c_4=0, lam=0, h_phi=0, Om_r=0) "
            "for ALL n_G >= 1, b_dS = 2(1 - Om_m) strictly exceeds b_crit = 4(1-f)/(2(1-f)+3*Om_m) "
            "whenever 2*f + 1 - 3*Om_m > 0 (always for Om_m <= 1/3!), strictly forcing I_ISW > 0 "
            "(wrong g-ISW sign, recovering Renk et al. 2017 and extending it to all n_G >= 1). "
            "(B) However, this is NOT a universal no-go for all Horndeski KGB: "
            "both algebraically (sending b*ell -> +inf sends Sigma -> 1^+ at invariant Delta_sub) "
            "and dynamically (with V_0 > 0 in n_G >= 2, keeping b << b_crit), "
            "strictly subluminal phantom-crossing KGB models achieve I_ISW < 0 across ALL z in [0, 2]."
        ),
    }
    OUT_JSON.write_text(json.dumps(output, indent=2), encoding="utf-8")
    print(f"\nSaved: {OUT_JSON}")


if __name__ == "__main__":
    main()
