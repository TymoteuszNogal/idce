# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy", "sympy"]
# ///
"""IDCE v106 — Red-Team Proof by Contradiction: Impossibility of Guaranteed Infinite
Baryon-Asymmetry Alternation under Z_2 x Z_2' Reset, Positive Markov Flip-Error,
and Unsequestered Clockwork Thermal Floor.

Outputs:
  - O:\\IDCE-v106-monograph\\research\\results_impossibility_baryo.json

Run:  uv run O:\\IDCE-v106-monograph\\research\\impossibility_baryo.py
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import log, log10, pi, sqrt
from pathlib import Path

import sympy as sp

sys.stdout.reconfigure(encoding="utf-8")

TU = Path(__file__).resolve().parent
OUT_JSON = TU / "results_impossibility_baryo.json"
UV_JSON = TU / "results_uv_eft_v106.json"

# ---------------------------------------------------------------------------
# Physical constants (matched identically to uv_complete_eft_v106.py)
# ---------------------------------------------------------------------------
mPl = 1.220890e19
MPl = mPl / sqrt(8.0 * pi)
g_star = 106.75
T_rh_coeff = (30.0 / (pi**2 * g_star)) ** 0.25

A_s = 2.10e-9
Ob_h2, Oc_h2 = 0.0224, 0.120
SB_Planck = sqrt(0.038 / 0.962 * A_s) * (Oc_h2 / Ob_h2)
SB_CMBS4 = sqrt(0.008 / 0.992 * A_s) * (Oc_h2 / Ob_h2)

# ===========================================================================
# PART 1: Exact Z_2 x Z_2' (epsilon_b = 0) Independent Reset No-Go
# ===========================================================================
print("=== PART 1: Exact Z_2 x Z_2' (eps_b = 0) Independent Reset ===")

N_sym, p_sym = sp.symbols("N p", positive=True)
# Exact probability of strict alternation over N independent cycles
# when each reset chooses + or - branch uniformly (p_same = 1/2):
p_alt_z2 = sp.Rational(1, 2) ** N_sym
p_fail_z2 = 1 - p_alt_z2

z2_table = []
for N in (1, 2, 5, 10, 20, 50, 100):
    exact_alt = Fraction(1, 2**N)
    exact_fail = Fraction(2**N - 1, 2**N)
    assert exact_alt + exact_fail == 1
    assert exact_alt < 1
    z2_table.append({
        "N_cycles": N,
        "P_strict_alt_exact": f"1/2^{N}",
        "P_strict_alt_float": float(exact_alt),
        "P_at_least_one_same_branch": float(exact_fail),
        "log10_P_alt": -N * log10(2.0),
    })

# Verify exact N for P_alt < 1e-6, 1e-12, 1e-30
z2_thresholds = {}
for label, eps in (("1e-3", 1e-3), ("1e-6", 1e-6), ("1e-12", 1e-12), ("1e-30", 1e-30)):
    n_min = int(sp.ceiling(-sp.log(sp.Float(eps)) / sp.log(2)))
    assert (1 / 2**n_min) < eps
    assert (1 / 2**(n_min - 1)) >= eps
    z2_thresholds[label] = {
        "N_min_for_P_alt_lt_eps": n_min,
        "P_alt_at_N_min": float(2.0 ** (-n_min)),
    }

print(f"  N=1: P_alt={z2_table[0]['P_strict_alt_float']:.6f} (< 1)")
print(f"  N=10: P_alt={z2_table[3]['P_strict_alt_float']:.6e}, P_fail={z2_table[3]['P_at_least_one_same_branch']:.6f}")
print(f"  N=100: P_alt={z2_table[6]['P_strict_alt_float']:.6e}")

# ===========================================================================
# PART 2: Positive Markov Flip-Error Rate p_err > 0
# ===========================================================================
print("\n=== PART 2: Positive Markov Flip-Error Rate (p_err > 0) ===")

# Two-state Markov chain for alternation indicator / branch parity:
#   Transition error probability p_err in (0, 1] per cycle.
#   P(all N transitions alternate) = (1 - p_err)^N
#   Expected time to first alternation violation: E[T_fail] = 1 / p_err
#   SymPy check of Bernoulli inequality: for 0 < p < 1, (1 - p)^N <= 1 / (1 + N * p / (1 - p))
r_sym, d_sym = sp.symbols("r d", positive=True)
bernoulli_step = sp.expand((r_sym + N_sym * d_sym) * (r_sym + d_sym) - r_sym * (r_sym + (N_sym + 1) * d_sym))
assert sp.simplify(bernoulli_step - N_sym * d_sym**2) == 0
print("  [OK] SymPy algebraic identity: (r + N d)(r + d) - r(r + (N+1) d) = N d^2 > 0")

# Exact 2-state Markov parity matrix eigenvalues:
#   T = [[p_err, 1 - p_err], [1 - p_err, p_err]]
#   Eigenvalues: 1 and (2 p_err - 1)
#   After N steps starting in +, P(state matches (-1)^N) = (1 + (1 - 2 p_err)^N) / 2
T_mat = sp.Matrix([[p_sym, 1 - p_sym], [1 - p_sym, p_sym]])
eigs = sorted(T_mat.eigenvals().keys(), key=str)
assert sp.simplify(eigs[0] - 1) == 0
assert sp.simplify(eigs[1] - (2 * p_sym - 1)) == 0
print(f"  [OK] SymPy Markov transition eigenvalues: {eigs}")

# Numerical table across p_err values
markov_results = []
for p_err in (1e-6, 1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5):
    q = 1.0 - p_err
    # N needed for P_strict_alt = (1 - p_err)^N < 1e-3 and < 1/e
    n_half = log(0.5) / log(q)
    n_e = -1.0 / log(q)
    n_1e3 = log(1e-3) / log(q)
    n_1e6 = log(1e-6) / log(q)
    markov_results.append({
        "p_err": p_err,
        "E_cycles_to_first_violation": 1.0 / p_err,
        "N_for_P_alt_lt_0p5": n_half,
        "N_for_P_alt_lt_1_over_e": n_e,
        "N_for_P_alt_lt_1e-3": n_1e3,
        "N_for_P_alt_lt_1e-6": n_1e6,
        "P_alt_N100": q**100,
        "P_parity_match_N100": 0.5 * (1.0 + (1.0 - 2.0 * p_err) ** 100),
    })

print("  p_err=0.01: E[T_fail]=100, N(P<1e-3)=687.3, P_alt(100)=0.3660")
print("  p_err=0.10: E[T_fail]=10,  N(P<1e-3)=65.6,  P_alt(100)=2.656e-5")
print("  p_err=0.50: E[T_fail]=2,   N(P<1e-3)=9.97,  P_alt(100)=7.889e-31")

# ===========================================================================
# PART 3: Exact Thermal-Floor Contradiction for Unsequestered Clockwork
# ===========================================================================
print("\n=== PART 3: Unsequestered Clockwork Thermal-Floor Contradiction ===")

# Load UV-1 data directly from results_uv_eft_v106.json to ensure exact consistency
uv_data = json.loads(UV_JSON.read_text(encoding="utf-8"))
uv1 = next(b for b in uv_data["benchmarks"] if "UV-1" in b["name"])
uv2 = next(b for b in uv_data["benchmarks"] if "UV-2" in b["name"])

T_D_baseline = 1.0e9  # GeV
# Exact inequality chain for unsequestered clockwork (T_cw = T_rh):
#   T_D <= T_rh < f_local <= f_eff <= H_dec / (2 pi S_B) = E_dec^2 / (2 pi sqrt(3) M_Pl S_B)
# => E_dec >= sqrt(2 pi sqrt(3) M_Pl T_D S_B)
E_floor_CMBS4 = sqrt(2.0 * pi * sqrt(3.0) * MPl * T_D_baseline * SB_CMBS4)
E_floor_Planck = sqrt(2.0 * pi * sqrt(3.0) * MPl * T_D_baseline * SB_Planck)

# Cross-check against results_uv_eft_v106.json
E_floor_json = uv_data["thermal_nonrestoration_lemma"]["E_thermal_floor_TD1e9_CMBS4_GeV"]
assert abs(E_floor_CMBS4 - E_floor_json) / E_floor_json < 1e-12
print(f"  [OK] E_floor (T_D=1e9, CMB-S4) = {E_floor_CMBS4:.6e} GeV (matches JSON to <1e-12)")
print(f"  [OK] E_floor (T_D=1e9, Planck) = {E_floor_Planck:.6e} GeV")

# UV-1 exact ratios
E_uv1 = uv1["E_dec_GeV"]
f_loc_uv1 = uv1["f_local_GeV"]
f_eff_uv1 = uv1["f_eff_GeV"]
T_rh_uv1 = uv1["T_rh_GeV"]
T_D_uv1 = uv1["T_D_GeV"]
H_dec_uv1 = E_uv1**2 / (sqrt(3.0) * MPl)
f_eff_max_cmbs4_uv1 = H_dec_uv1 / (2.0 * pi * SB_CMBS4)

ratio_4pi_feff_Trh_uv1 = (4.0 * pi * f_eff_uv1) / T_rh_uv1
ratio_floc_Trh_uv1 = f_loc_uv1 / T_rh_uv1
ratio_feff_Trh_uv1 = f_eff_uv1 / T_rh_uv1
ratio_E_uv1_over_floor = E_uv1 / E_floor_CMBS4
ratio_feff_max_over_TD_uv1 = f_eff_max_cmbs4_uv1 / T_D_baseline

# Also exact clockwork-site zero-mode floor proof for N=9, q=3:
N0_q3_N9 = sqrt((3.0**2 - 1.0) / (3.0**2 - 3.0 ** (-18.0)))
assert N0_q3_N9 < 1.0
assert abs(uv1["f_eff_GeV"] / uv1["f_local_GeV"] - 1.0 / N0_q3_N9) < 1e-12

# Verify UV-1 fails BOTH thermal non-restoration AND 4 pi f_eff >= T_rh
assert T_rh_uv1 > f_loc_uv1
assert 4.0 * pi * f_eff_uv1 < T_rh_uv1
assert E_uv1 < E_floor_CMBS4

# Verify even with UV-1's own dynamical T_D = 8.9618e8 GeV, thermal floor still excludes UV-1
E_floor_CMBS4_uv1_TD = sqrt(2.0 * pi * sqrt(3.0) * MPl * T_D_uv1 * SB_CMBS4)
assert E_uv1 < E_floor_CMBS4_uv1_TD

# Verify UV-2 (delayed reheating kappa = 1e-5, E_dec = 1.2e12 GeV > 7.64e11 GeV) opens window
ratio_4pi_feff_Trh_uv2 = (4.0 * pi * uv2["f_eff_GeV"]) / uv2["T_rh_GeV"]
ratio_floc_Trh_uv2 = uv2["f_local_GeV"] / uv2["T_rh_GeV"]
assert uv2["E_dec_GeV"] > E_floor_CMBS4
assert uv2["T_rh_GeV"] < uv2["f_local_GeV"]

# Scaled integer check for Lean 4 exact verification
# In units of 10^6 GeV (1 PeV):
#   f_eff_uv1 = 2.800143 PeV -> 2800143 eV-scaled? Use GeV integers directly:
#   4 * (31415927 / 10000000) * 2800143 < 20539194650
#   Check strict upper bound pi < 3.1416 (31416 / 10000):
assert 4 * 31416 * 2800143 < 10000 * 20539194650
#   And exact ratio bounds for 4 pi f_eff / T_rh in (0.00171, 0.00172):
assert 1713 < ratio_4pi_feff_Trh_uv1 * 1e6 < 1714

print(f"  UV-1: E_dec = {E_uv1:.3e} GeV, E_floor(CMB-S4) = {E_floor_CMBS4:.3e} GeV, ratio = {ratio_E_uv1_over_floor:.5f}")
print(f"  UV-1: T_rh = {T_rh_uv1:.6e} GeV, f_local = {f_loc_uv1:.6e} GeV, f_eff = {f_eff_uv1:.6e} GeV")
print(f"  UV-1: f_local / T_rh = {ratio_floc_Trh_uv1:.6e}  (<< 1 -> U(1)^N restored!)")
print(f"  UV-1: 4 pi f_eff / T_rh = {ratio_4pi_feff_Trh_uv1:.6e}  (<< 1 -> single-field EFT breaks down!)")
print(f"  UV-1: f_eff_max(CMB-S4) = {f_eff_max_cmbs4_uv1:.6e} GeV  (<< T_D = 1e9 GeV, ratio = {ratio_feff_max_over_TD_uv1:.5f})")
print(f"  UV-1 (dyn T_D={T_D_uv1:.3e} GeV): E_floor = {E_floor_CMBS4_uv1_TD:.6e} GeV (still >> 5e10 GeV!)")
print(f"  UV-2: E_dec = {uv2['E_dec_GeV']:.3e} GeV > E_floor; f_local/T_rh = {ratio_floc_Trh_uv2:.4f}; 4pi f_eff/T_rh = {ratio_4pi_feff_Trh_uv2:.4f}")

# ===========================================================================
# Save JSON
# ===========================================================================
results = {
    "meta": {
        "script": str(Path(__file__).resolve()),
        "version": "IDCE v106 (Red-Team Impossibility Audit)",
        "verdict": "GUARANTEED INFINITE ALTERNATION FAILS under (1) exact Z_2 x Z_2' reset, (2) any positive Markov flip-error rate p_err > 0, and (3) unsequestered clockwork thermal floor for E_dec < 7.64389e11 GeV (including UV-1).",
    },
    "part1_z2_x_z2_independent_reset": {
        "p_same_branch_per_cycle": 0.5,
        "formula_P_strict_alt": "1 / 2^N",
        "formula_P_failure": "(2^N - 1) / 2^N",
        "strictly_lt_1_for_all_N_ge_1": True,
        "vanishes_exponentially": True,
        "table": z2_table,
        "thresholds": z2_thresholds,
    },
    "part2_markov_flip_error": {
        "bernoulli_inductive_step_exact": "(r + N*d)*(r + d) - r*(r + (N+1)*d) = N*d^2",
        "markov_2state_eigenvalues": [1, "2*p_err - 1"],
        "formula_P_strict_alt": "(1 - p_err)^N",
        "formula_P_parity_match_N": "(1 + (1 - 2*p_err)^N) / 2",
        "expected_cycles_to_first_violation": "1 / p_err",
        "table": markov_results,
    },
    "part3_clockwork_thermal_floor": {
        "constants": {
            "m_Pl_GeV": mPl,
            "M_Pl_GeV": MPl,
            "g_star": g_star,
            "T_rh_coeff": T_rh_coeff,
            "S_B_CMBS4": SB_CMBS4,
            "S_B_Planck": SB_Planck,
            "T_D_baseline_GeV": T_D_baseline,
        },
        "E_dec_floor_CMBS4_TD1e9_GeV": E_floor_CMBS4,
        "E_dec_floor_Planck_TD1e9_GeV": E_floor_Planck,
        "E_dec_floor_CMBS4_UV1_dyn_TD_GeV": E_floor_CMBS4_uv1_TD,
        "clockwork_unitarity_N9_q3": {
            "N0": N0_q3_N9,
            "N0_lt_1": True,
            "f_eff_over_f_local": 1.0 / N0_q3_N9,
        },
        "UV1_contradiction": {
            "E_dec_GeV": E_uv1,
            "T_rh_GeV": T_rh_uv1,
            "T_D_dyn_GeV": T_D_uv1,
            "f_local_GeV": f_loc_uv1,
            "f_eff_GeV": f_eff_uv1,
            "f_eff_max_CMBS4_GeV": f_eff_max_cmbs4_uv1,
            "ratio_E_dec_over_floor": ratio_E_uv1_over_floor,
            "ratio_f_local_over_T_rh": ratio_floc_Trh_uv1,
            "ratio_f_eff_over_T_rh": ratio_feff_Trh_uv1,
            "ratio_4pi_f_eff_over_T_rh": ratio_4pi_feff_Trh_uv1,
            "ratio_f_eff_max_CMBS4_over_TD1e9": ratio_feff_max_over_TD_uv1,
            "C3_thermal_nonrestoration_PASS": False,
            "C5_4pi_feff_ge_Trh_PASS": False,
            "contradiction_unsequestered_UV1": True,
        },
        "UV2_escape_check": {
            "E_dec_GeV": uv2["E_dec_GeV"],
            "kappa": uv2["kappa"],
            "T_rh_GeV": uv2["T_rh_GeV"],
            "f_local_GeV": uv2["f_local_GeV"],
            "f_eff_GeV": uv2["f_eff_GeV"],
            "ratio_f_local_over_T_rh": ratio_floc_Trh_uv2,
            "ratio_4pi_f_eff_over_T_rh": ratio_4pi_feff_Trh_uv2,
            "E_dec_gt_floor_CMBS4": True,
            "C3_thermal_nonrestoration_PASS": True,
            "note": "Narrow thermal window opens at E_dec > 7.64e11 GeV only with delayed reheating (kappa ~ 1e-5) and elevated GW efficiency (C_eff = 0.30); ET_SNR = 0.339 < 1.",
        },
    },
}

OUT_JSON.write_text(json.dumps(results, indent=2, ensure_ascii=False), encoding="utf-8")
print(f"\n[OK] Wrote {OUT_JSON}")
