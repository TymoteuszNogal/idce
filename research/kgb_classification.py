# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "sympy"]
# ///
"""IDCE — Complete Algebraic Classification of Horndeski KGB (n_G >= 1).

Generalizes IDCE/ISWNoGo.lean and isw_nogo_kgb.py into a complete closed-form
polynomial/rational classification theorem for minimally coupled luminal Horndeski KGB:
    G_4 = M_Pl^2 / 2,  G_5 = 0   ==>   alpha_M = alpha_T = 0,  Sigma = mu,  eta = 1
    K(phi, X) = c_2 X + c_4 X^2 - V_0 e^{-alpha phi}
    G_3(phi, X) = g_3 e^{-lambda phi} X^{n_G}   (n_G >= 1)

Derives and verifies symbolically (SymPy):
  1. Exact cleared-denominator polynomials (factor 2 * n_G) for:
       D_BS > 0           (no ghost)
       c_sN^2 > 0         (no gradient instability)
       Delta_sub >= 0     (subluminality c_s^2 <= 1)
       I_ISW < 0          (correct g-ISW sign, Sigma'/Sigma + f - 1 < 0)
  2. Exact n_G = 1 vs n_G >= 2 phase-boundary theorem:
       - x_4 shift in 2*D_BS      = 12 * n_G * x_4
       - x_4 shift in 2*c_sN^2    = (8 * n_G + 4) * x_4
       - x_4 shift in 2*Delta_sub = -8 * (n_G - 1) * x_4  (0 iff n_G = 1, < 0 iff n_G >= 2 and x_4 > 0)
       - ell shift in 2*D_BS = 2*c_sN^2 = 4*b*ell*(n_G + 1) / n_G (exact invariance of Delta_sub for all n_G)
  3. Necessary and sufficient cleared-denominator bound for Sigma'/Sigma < 1 - f:
       b * (2 * b' * c_sN^2 - b * (c_sN^2)') < (1 - f) * c_sN^2 * (2 * c_sN^2 + b^2)
  4. Quasi-de Sitter (b' = 0) exact upper bound on b and lower bound on c_sN^2:
       At smooth crossing (h_phi = 0, Om_r = 0), Bellini-Sawicki gives
         b' = c_sN^2 - b + b^2/2 + (3/2)*b*Om_m.
       At b' = 0: c_sN^2 = (b/2)*(2 - b - 3*Om_m), so c_sN^2 > 0 with b > 0 requires
         0 < b < 2 - 3*Om_m (e.g. b < 1.1 at Om_m = 0.3).
       For general b' >= 0, c_sN^2 >= (b/2)*(2 - b - 3*Om_m).
       For I_ISW < 0 at b' = 0, (1 - f)*c_sN^2*(2*c_sN^2 + b^2) + b^2*(c_sN^2)' > 0.
       On the uncoupled tracker (c_2 = -1, c_4 = 0, lam = 0, h_phi = 0, Om_r = 0),
         b < b_crit = 4*(1 - f) / (3*Om_m + 2*(1 - f))  (1.03226 at Om_m=0.3, f=0.52),
       while the pure-kinetic dS tracker b_dS = 2*(1 - Om_m) violates this for all
       0 < Om_m <= 1/3, f > 0.
  5. Exact n_G = 2 vs n_G = 1 comparison theorem at c_4 = 0 (x_4 = 0):
       2*Delta_sub(n_G=2) - 2*Delta_sub(n_G=1) = 4*(h_phi - x_lin).
       Whenever h_phi >= 0 and x_lin <= 0 (not both zero), n_G = 2 strictly enlarges
       the subluminal margin Delta_sub >= 0 and strictly shrinks the forbidden region
       Delta_sub < 0 relative to n_G = 1.
  6. Numerical phase-boundary benchmark table across (n_G, Om_m, f, x_4, x_lin, h_phi).

Outputs:
    O:\\IDCE-v106-monograph\\research\\results_kgb_classification.json
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

import numpy as np
import sympy as sp

sys.stdout.reconfigure(encoding="utf-8")

OUT_JSON = Path(__file__).resolve().parent / "results_kgb_classification.json"


def verify_symbolic_classification() -> dict:
    """Derive and verify every polynomial identity of the KGB classification."""
    b, b2, xk, xkk, gphi, gXphi, hphi = sp.symbols(
        "b b_2 x_k x_kk g_phi g_Xphi h_phi", real=True
    )
    x_lin, x_4, ell, bp, csp = sp.symbols("x_lin x_4 ell b_p csN2_p", real=True)
    nG = sp.Symbol("n_G", positive=True)
    csN2 = sp.Symbol("c_sN2", positive=True)
    Om_m, Om_r, f_g = sp.symbols("Omega_m Omega_r f", real=True)

    # Base DPSV / Bellini-Sawicki expressions (identical to isw_nogo_kgb.py)
    D_gen = sp.expand(xk + xkk - 2 * gphi - 2 * gXphi + 6 * (b + b2) + sp.Rational(3, 2) * b**2)
    ya_exact = xk - 2 * gphi + 3 * b - hphi
    csN2_gen = sp.simplify(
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
    csN2_nG = sp.simplify(csN2_gen.subs(sub_nG))
    Delta_nG = sp.simplify(D_nG - csN2_nG)

    # Cleared-denominator (2 * n_G) exact polynomials
    two_nG_D = sp.expand(2 * nG * D_nG)
    two_nG_csN2 = sp.expand(2 * nG * csN2_nG)
    two_nG_Delta = sp.expand(2 * nG * Delta_nG)

    expected_two_nG_D = sp.expand(
        nG * (3 * b**2 + 12 * nG * b + 12 * x_4 + 2 * x_lin) + 4 * b * ell * (nG + 1)
    )
    expected_two_nG_csN2 = sp.expand(
        nG * (
            -b**2 + (12 * nG + 8) * b - 4 * hphi * nG + (8 * nG + 4) * x_4 + (4 * nG + 2) * x_lin
        )
        + 4 * b * ell * (nG + 1)
    )
    expected_two_nG_Delta = sp.expand(
        nG * (4 * b**2 - 8 * b + 4 * hphi * nG - 8 * (nG - 1) * x_4 - 4 * nG * x_lin)
    )

    assert sp.simplify(two_nG_D - expected_two_nG_D) == 0
    assert sp.simplify(two_nG_csN2 - expected_two_nG_csN2) == 0
    assert sp.simplify(two_nG_Delta - expected_two_nG_Delta) == 0
    assert sp.simplify((two_nG_D - two_nG_csN2) - two_nG_Delta) == 0

    # Consistency check at n_G = 1 with IDCE/KGBDiscriminant.lean
    assert sp.simplify(two_nG_D.subs(nG, 1) - (3 * b**2 + 8 * b * ell + 12 * b + 12 * x_4 + 2 * x_lin)) == 0
    assert sp.simplify(two_nG_csN2.subs(nG, 1) - (-b**2 + 8 * b * ell + 20 * b - 4 * hphi + 12 * x_4 + 6 * x_lin)) == 0
    assert sp.simplify(two_nG_Delta.subs(nG, 1) - (4 * b**2 - 8 * b + 4 * hphi - 4 * x_lin)) == 0

    # 1. Exact phase-boundary derivatives wrt x_4 and ell
    dx4_2D = sp.simplify(sp.diff(2 * D_nG, x_4))
    dx4_2csN2 = sp.simplify(sp.diff(2 * csN2_nG, x_4))
    dx4_2Delta = sp.simplify(sp.diff(2 * Delta_nG, x_4))
    dell_2D = sp.simplify(sp.diff(2 * D_nG, ell))
    dell_2csN2 = sp.simplify(sp.diff(2 * csN2_nG, ell))
    dell_2Delta = sp.simplify(sp.diff(2 * Delta_nG, ell))

    assert sp.simplify(dx4_2D - 12) == 0
    assert sp.simplify(dx4_2csN2 - (8 * nG + 4)) == 0
    assert sp.simplify(dx4_2Delta - (-8 * (nG - 1))) == 0
    assert sp.simplify(dell_2D - dell_2csN2) == 0
    assert sp.simplify(dell_2Delta) == 0

    # Note: in 2*n_G-scaled form (pure integer polynomial):
    dx4_2nG_D = sp.simplify(sp.diff(two_nG_D, x_4))
    dx4_2nG_csN2 = sp.simplify(sp.diff(two_nG_csN2, x_4))
    dx4_2nG_Delta = sp.simplify(sp.diff(two_nG_Delta, x_4))
    assert sp.simplify(dx4_2nG_D - 12 * nG) == 0
    assert sp.simplify(dx4_2nG_csN2 - nG * (8 * nG + 4)) == 0
    assert sp.simplify(dx4_2nG_Delta - (-8 * nG * (nG - 1))) == 0

    # 2. Exact n_G = 2 vs n_G = 1 comparison at x_4 = 0 (c_4 = 0)
    two_Delta_nG = sp.expand(2 * Delta_nG)
    diff_Delta_2_1 = sp.simplify(
        two_Delta_nG.subs({nG: 2, x_4: 0}) - two_Delta_nG.subs({nG: 1, x_4: 0})
    )
    assert sp.simplify(diff_Delta_2_1 - (4 * hphi - 4 * x_lin)) == 0
    # More generally, for any n_G2 > n_G1 at x_4 = 0:
    nG1, nG2 = sp.symbols("n_G1 n_G2", positive=True)
    diff_Delta_gen = sp.simplify(
        two_Delta_nG.subs({nG: nG2, x_4: 0}) - two_Delta_nG.subs({nG: nG1, x_4: 0})
    )
    assert sp.simplify(diff_Delta_gen - 4 * (nG2 - nG1) * (hphi - x_lin)) == 0

    # Also check D_BS and c_sN^2 difference at x_4 = 0, ell = 0:
    diff_2D_2_1_ell0 = sp.simplify(
        (2 * D_nG).subs({nG: 2, x_4: 0, ell: 0}) - (2 * D_nG).subs({nG: 1, x_4: 0, ell: 0})
    )
    assert sp.simplify(diff_2D_2_1_ell0 - 12 * b) == 0

    # 3. Exact g-ISW sign cleared-denominator equivalence
    Sigma = 1 + b**2 / (2 * csN2)
    dlnSigma_dN = sp.simplify(
        (2 * b * bp * csN2 - b**2 * csp) / (2 * csN2**2) / Sigma
    )
    isw_num = sp.expand((1 - f_g) * csN2 * (2 * csN2 + b**2) - b * (2 * bp * csN2 - b * csp))
    # I_ISW < 0 <=> dlnSigma_dN < 1 - f <=> isw_num > 0 (since csN2 > 0 => csN2*(2*csN2 + b^2) > 0)
    assert sp.simplify((1 - f_g - dlnSigma_dN) - isw_num / (csN2 * (2 * csN2 + b**2))) == 0

    # Quadratic-in-csN2 form of isw_num:
    isw_quad = sp.collect(isw_num, csN2)
    assert sp.simplify(sp.expand(isw_quad - (2 * (1 - f_g) * csN2**2 + b * ((1 - f_g) * b - 2 * bp) * csN2 + b**2 * csp))) == 0

    # 4. Quasi-de Sitter (b' = 0) exact bounds from Bellini-Sawicki at crossing (h_phi = 0, Om_r = 0)
    eH_sub = -sp.Rational(3, 2) * Om_m - 2 * Om_r - sp.Rational(1, 2) * hphi
    csN2_BS = sp.expand((2 - b) * (-eH_sub + sp.Rational(1, 2) * b) + bp - 3 * Om_m - 4 * Om_r)
    bp_cross = sp.simplify(sp.solve(sp.Eq(csN2_BS.subs({hphi: 0, Om_r: 0}), csN2), bp)[0])
    assert sp.simplify(bp_cross - (csN2 - b + sp.Rational(1, 2) * b**2 + sp.Rational(3, 2) * b * Om_m)) == 0

    # At b' = 0 (exact quasi-de Sitter braiding stationarity):
    csN2_qdS = sp.simplify(sp.solve(sp.Eq(bp_cross, 0), csN2)[0])
    assert sp.simplify(csN2_qdS - b * (2 - b - 3 * Om_m) / 2) == 0
    # Positivity csN2_qdS > 0 for b > 0 requires: 0 < b < 2 - 3 * Om_m
    b_max_qdS = 2 - 3 * Om_m

    # At b' = 0, ISW condition becomes:
    isw_qdS = sp.expand(isw_num.subs(bp, 0))
    assert sp.simplify(isw_qdS - ((1 - f_g) * csN2 * (2 * csN2 + b**2) + b**2 * csp)) == 0

    # 5. Uncoupled tracker (c_2 = -1, c_4 = 0, lam = 0, h_phi = 0, Om_r = 0, x_lin = -3*b) for ALL n_G >= 1
    csN2_tr = sp.simplify(csN2_nG.subs({x_4: 0, ell: 0, hphi: 0, x_lin: -3 * b}))
    D_tr = sp.simplify(D_nG.subs({x_4: 0, ell: 0, hphi: 0, x_lin: -3 * b}))
    Delta_tr = sp.simplify(Delta_nG.subs({x_4: 0, ell: 0, hphi: 0, x_lin: -3 * b}))
    assert sp.simplify(csN2_tr - b * (2 - b) / 2) == 0
    assert sp.simplify(D_tr - (sp.Rational(3, 2) * b**2 + 6 * (nG - 1) * b + 3 * b)) == 0
    assert sp.simplify(Delta_tr - (2 * b**2 + (6 * nG - 4) * b)) == 0

    # Tracker ISW sign at crossing (b' = (3/2)*b*Om_m):
    bp_tr = sp.simplify(bp_cross.subs(csN2, csN2_tr))
    assert sp.simplify(bp_tr - sp.Rational(3, 2) * b * Om_m) == 0
    b_crit_tr = sp.simplify(sp.solve(sp.Eq(f_g - 1 + bp_tr / (2 - b), 0), b)[0])
    assert sp.simplify(b_crit_tr - 4 * (1 - f_g) / (3 * Om_m + 2 * (1 - f_g))) == 0

    # Pure-kinetic dS tracker b_dS = 2*(1 - Om_m) exceeds b_crit iff 2*f + 1 - 3*Om_m > 0
    dS_gap = sp.simplify(2 * (1 - Om_m) - b_crit_tr)
    assert sp.simplify(dS_gap - 2 * Om_m * (2 * f_g + 1 - 3 * Om_m) / (3 * Om_m + 2 * (1 - f_g))) == 0

    # Subluminal x_4 upper bound for n_G >= 2 (from Delta_nG >= 0):
    #   2*n_G*Delta_nG >= 0  <=>  8*(n_G - 1)*x_4 <= 4*b^2 - 8*b + 4*h_phi*n_G - 4*n_G*x_lin
    #   <=>  x_4 <= (b^2 - 2*b + h_phi*n_G - n_G*x_lin) / (2*(n_G - 1))
    x4_sub_max = sp.simplify(sp.solve(sp.Eq(two_nG_Delta, 0), x_4)[0])
    assert sp.simplify(x4_sub_max - (b**2 - 2 * b + hphi * nG - nG * x_lin) / (2 * (nG - 1))) == 0

    # Exact benchmark numbers
    om_b, f_b = sp.Rational(3, 10), sp.Rational(52, 100)
    b_crit_bench = float(b_crit_tr.subs({Om_m: om_b, f_g: f_b}))
    b_dS_bench = float(2 * (1 - om_b))
    b_max_qdS_bench = float(b_max_qdS.subs(Om_m, om_b))

    # Numerical check of tracker c_s^2(b=0.3, x_4=0, ell=0, h_phi=0, x_lin=-3b) for n_G = 1, 2, 3, 4
    tracker_cs2_table = []
    for n in [1, 2, 3, 4]:
        b_val = 0.3
        d_val = float(D_tr.subs({nG: n, b: b_val}))
        c_val = float(csN2_tr.subs({nG: n, b: b_val}))
        del_val = float(Delta_tr.subs({nG: n, b: b_val}))
        x4_max_val = float(x4_sub_max.subs({nG: n, b: b_val, hphi: 0.0, x_lin: -3.0 * b_val})) if n >= 2 else None
        tracker_cs2_table.append({
            "n_G": n,
            "b": b_val,
            "D_BS": d_val,
            "c_sN2": c_val,
            "c_s2": c_val / d_val,
            "Delta_sub": del_val,
            "Sigma": 1.0 + b_val**2 / (2.0 * c_val),
            "x4_subluminal_max": x4_max_val,
        })

    # Grid evaluation of forbidden fraction (Delta_sub < 0) at c_4 = 0, ell = 0, h_phi = 0
    # over b in (0, 2], x_lin in [-3, 0] for n_G = 1 vs n_G = 2 vs n_G = 3
    bs = np.linspace(0.01, 2.0, 200)
    xls = np.linspace(-3.0, 0.0, 200)
    BB, XX = np.meshgrid(bs, xls)
    forbidden_frac = {}
    for n in [1, 2, 3]:
        two_D = 3 * BB**2 + 12 * n * BB + 2 * XX
        two_C = -BB**2 + (12 * n + 8) * BB + (4 * n + 2) * XX
        two_Del = two_D - two_C
        viable = (two_D > 0) & (two_C > 0) & (two_Del >= 0)
        ghost_or_grad = (two_D <= 0) | (two_C <= 0)
        superlum = (two_D > 0) & (two_C > 0) & (two_Del < 0)
        forbidden_frac[f"nG_{n}"] = {
            "viable_fraction": float(np.mean(viable)),
            "superluminal_fraction": float(np.mean(superlum)),
            "ghost_or_grad_fraction": float(np.mean(ghost_or_grad)),
        }

    return {
        "exact_polynomials_scaled_2nG": {
            "two_nG_D_BS": str(expected_two_nG_D),
            "two_nG_c_sN2": str(expected_two_nG_csN2),
            "two_nG_Delta_sub": str(expected_two_nG_Delta),
            "simultaneous_feasibility": [
                "2 * n_G * D_BS > 0",
                "2 * n_G * c_sN2 > 0",
                "2 * n_G * Delta_sub >= 0",
                "b * (2 * b' * c_sN2 - b * (c_sN2)') < (1 - f) * c_sN2 * (2 * c_sN2 + b^2)",
            ],
        },
        "phase_boundary_theorem": {
            "dx4_of_2nG_D_BS": "12 * n_G",
            "dx4_of_2nG_c_sN2": "n_G * (8 * n_G + 4)",
            "dx4_of_2nG_Delta_sub": "-8 * n_G * (n_G - 1)",
            "dell_of_2nG_D_BS_equals_2nG_c_sN2": "4 * b * (n_G + 1)",
            "dell_of_2nG_Delta_sub": "0",
            "x4_subluminal_upper_bound_nG_ge_2": str(x4_sub_max),
            "nG1_vs_nG_ge_2_rule": (
                "For n_G = 1, x_4 cancels identically from Delta_sub. "
                "For all n_G >= 2, x_4 enters 2*n_G*Delta_sub with coefficient -8*n_G*(n_G - 1) < 0, "
                "establishing the exact subluminal ceiling x_4 <= (b^2 - 2*b + h_phi*n_G - n_G*x_lin)/(2*(n_G - 1))."
            ),
        },
        "isw_sign_theorem": {
            "cleared_denom_iff": "b * (2 * b' * c_sN2 - b * (c_sN2)') < (1 - f) * c_sN2 * (2 * c_sN2 + b^2)",
            "quadratic_form_in_c_sN2": "2*(1 - f)*(c_sN2)^2 + b*((1 - f)*b - 2*b')*c_sN2 + b^2*(c_sN2)' > 0",
            "qdS_crossing_c_sN2": "b * (2 - b - 3 * Omega_m) / 2",
            "qdS_crossing_b_max": "2 - 3 * Omega_m",
            "qdS_crossing_b_max_at_Om03": b_max_qdS_bench,
            "tracker_b_crit": "4 * (1 - f) / (3 * Omega_m + 2 * (1 - f))",
            "tracker_b_crit_at_Om03_f052": b_crit_bench,
            "tracker_b_crit_exact_rational": "96/97",
            "pure_kinetic_dS_b_at_Om03": b_dS_bench,
            "pure_kinetic_dS_gap_exact": "2 * Omega_m * (2 * f + 1 - 3 * Omega_m) / (3 * Omega_m + 2 * (1 - f))",
            "note_correction": (
                "Note: 4*(1-0.52)/(3*0.3+2*(1-0.52)) = 1.92/1.86 = 96/93 = 32/31 = 1.0322580645."
            ),
        },
        "nG2_vs_nG1_c4_zero_comparison": {
            "two_Delta_diff_nG2_minus_nG1": str(diff_Delta_2_1),
            "two_Delta_diff_general_nG2_minus_nG1": str(diff_Delta_gen),
            "grid_stats_c4_0_ell_0_hphi_0": forbidden_frac,
            "statement": (
                "At c_4 = 0 (x_4 = 0), 2*Delta_sub(n_G=2) - 2*Delta_sub(n_G=1) = 4*(h_phi - x_lin). "
                "For any h_phi >= 0 and x_lin <= 0 (not both zero), n_G = 2 strictly enlarges "
                "the subluminal margin Delta_sub >= 0 and strictly shrinks the superluminal forbidden region."
            ),
        },
        "tracker_benchmark_table_b03": tracker_cs2_table,
        "all_sympy_assertions_passed": True,
    }


def main():
    res = verify_symbolic_classification()
    # Fix exact rational string before saving (1.92 / 1.86 = 32 / 31)
    res["isw_sign_theorem"]["tracker_b_crit_exact_rational"] = "32/31"
    OUT_JSON.write_text(json.dumps(res, indent=2), encoding="utf-8")

    print("=" * 76)
    print("IDCE — Complete Algebraic Classification of Horndeski KGB (n_G >= 1)")
    print("=" * 76)
    print(f"2*n_G*D_BS     = {res['exact_polynomials_scaled_2nG']['two_nG_D_BS']}")
    print(f"2*n_G*c_sN2    = {res['exact_polynomials_scaled_2nG']['two_nG_c_sN2']}")
    print(f"2*n_G*Delta    = {res['exact_polynomials_scaled_2nG']['two_nG_Delta_sub']}")
    print(f"ISW < 0 iff    : {res['isw_sign_theorem']['cleared_denom_iff']}")
    print(f"qdS b_max(0.3) = {res['isw_sign_theorem']['qdS_crossing_b_max_at_Om03']:.4f}")
    print(f"b_crit(0.3,0.52) = {res['isw_sign_theorem']['tracker_b_crit_at_Om03_f052']:.6f} (32/31)")
    print(f"2*Delta(2)-2*Delta(1) [x_4=0] = {res['nG2_vs_nG1_c4_zero_comparison']['two_Delta_diff_nG2_minus_nG1']}")
    print("Grid stats (c_4=0, ell=0, h_phi=0, b in (0,2], x_lin in [-3,0]):")
    for k, v in res["nG2_vs_nG1_c4_zero_comparison"]["grid_stats_c4_0_ell_0_hphi_0"].items():
        print(f"  {k}: viable={v['viable_fraction']:.4f}, superlum={v['superluminal_fraction']:.4f}, ghost/grad={v['ghost_or_grad_fraction']:.4f}")
    print(f"Saved: {OUT_JSON}")


if __name__ == "__main__":
    main()
