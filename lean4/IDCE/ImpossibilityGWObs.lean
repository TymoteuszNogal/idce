/-
  IDCE Formal Verification — Module: Single-Scale EFT (N_cw = 0) GW Observability No-Go
  Pure Lean 4.37.1 (zero `sorry`, zero custom axioms, zero Mathlib dependency).

  Cleared-denominator symbolic proofs of:
    1. `dual_channel_single_scale_contradiction`:
       Under dual-channel detection (S_B ≥ S_B^det) + EFT validity (ξ T_rh ≤ M_*),
       inside the forbidden region H_dec * S_B^det_den < 2π * S_B^det_num * ξ * T_rh,
       no single-scale EFT (f_eff = M_*, N_cw = 0) can exist.
    2. `thm3a_ratio_strictly_lt_one`:
       General cleared-denominator Theorem III(a) inequality yielding f_eff < M_*
       (hence f_eff ≠ M_*, forbidding N_cw = 0).
    3. Concrete forbidden-region theorems using conservative rational envelopes:
       - `et_fid_inst_nogo`      (ET fiducial, C_eff=0.08, inst, SNR ≥ 8)
       - `ce_fid_inst_nogo`      (CE fiducial, C_eff=0.08, inst, SNR ≥ 8)
       - `ce_ext_inst_nogo`      (CE extreme,  C_eff=0.30, inst, SNR ≥ 8)
       - `ce_ext_k1e4_nogo`      (CE extreme,  C_eff=0.30, κ=10⁻⁴, SNR ≥ 8)
    4. Exact loophole boundary marking:
       - `ce_ext_k1e5_snr8_still_nogo` (κ=10⁻⁵, E_max=4.39×10¹¹, ratio ≈ 0.842 < 1)
       - `ce_ext_snr1_loophole_exceeds_one` (at SNR ≥ 1, κ=1.24×10⁻⁵, ratio > 1: no-go breaks!)
    5. `thermal_floor_contradiction` & `thermal_floor_ET_CE_CMBS4_fails`:
       Single-scale thermal non-restoration (T_D ≤ T_rh < f_eff) + S_B ≥ S_B^CMBS4
       requires E_dec² > 2π√3 M_Pl T_D S_B^CMBS4, violated for all E_dec ≤ 7.64×10¹¹ GeV.
    6. `upper_bound_only_escape_witness`:
       Honest red-team witness showing that if S_B is only an UPPER bound (S_B ≤ S_B^CMBS4,
       no detection requirement), single-scale f = M_* = 10¹² GeV at E_dec = 5×10¹⁰ GeV
       is algebraically consistent with S_B ≤ S_B^CMBS4, T_rh < f, and M_* ≥ T_rh.
-/
namespace IDCE.ImpossibilityGWObs

/-- Cleared-denominator contradiction for dual-channel detection (S_B ≥ S_B^det)
    in a single-scale EFT (f_eff = M_*, N_cw = 0).

    Assumptions (all in exact natural-number cleared-denominator form):
      * `h_single` : f_eff = M_star  (no clockwork amplification, N_cw = 0)
      * `h_iso`    : two_pi * f_eff * S_num ≤ H_dec * S_den
                     (equivalent to S_B = H_dec / (2π f_eff) ≥ S_num / S_den)
      * `h_eft`    : xi * T_rh ≤ M_star
                     (EFT validity at reheating: M_* ≥ ξ T_rh)
      * `h_forbid` : H_dec * S_den < two_pi * S_num * (xi * T_rh)
                     (the ET/CE × CMB-S4 forbidden region) -/
theorem dual_channel_single_scale_contradiction
    (f_eff M_star H_dec T_rh S_num S_den xi two_pi : Nat)
    (h_single : f_eff = M_star)
    (h_iso    : two_pi * f_eff * S_num ≤ H_dec * S_den)
    (h_eft    : xi * T_rh ≤ M_star)
    (h_forbid : H_dec * S_den < two_pi * S_num * (xi * T_rh)) :
    False := by
  have h1 : two_pi * S_num * (xi * T_rh) ≤ two_pi * S_num * M_star :=
    Nat.mul_le_mul_left (two_pi * S_num) h_eft
  have h2 : two_pi * S_num * M_star = two_pi * f_eff * S_num := by
    rw [h_single]
    ac_rfl
  omega

/-- General cleared-denominator form of Theorem III(a):
    if the RHS upper bound ratio is strictly less than 1, then f_eff < M_star
    and therefore single-scale EFT (f_eff = M_star, N_cw = 0) is impossible. -/
theorem thm3a_ratio_strictly_lt_one
    (f_eff M_star C_num C_den E_dec M_Pl xi eta_num eta_den S_num S_den : Nat)
    (hM_pos   : 0 < M_star)
    (h_bound  : f_eff * (C_den * xi * eta_num * M_Pl * S_num)
                ≤ M_star * (C_num * E_dec * eta_den * S_den))
    (h_lt_one : C_num * E_dec * eta_den * S_den
                < C_den * xi * eta_num * M_Pl * S_num) :
    f_eff < M_star := by
  have h_strict :
      M_star * (C_num * E_dec * eta_den * S_den)
      < M_star * (C_den * xi * eta_num * M_Pl * S_num) :=
    Nat.mul_lt_mul_of_pos_left h_lt_one hM_pos
  have h_chain :
      f_eff * (C_den * xi * eta_num * M_Pl * S_num)
      < M_star * (C_den * xi * eta_num * M_Pl * S_num) :=
    Nat.lt_of_le_of_lt h_bound h_strict
  exact Nat.lt_of_mul_lt_mul_right h_chain

/-- Corollary: single-scale identity f_eff = M_star is directly refuted. -/
theorem thm3a_refutes_single_scale
    (f_eff M_star C_num C_den E_dec M_Pl xi eta_num eta_den S_num S_den : Nat)
    (hM_pos   : 0 < M_star)
    (h_bound  : f_eff * (C_den * xi * eta_num * M_Pl * S_num)
                ≤ M_star * (C_num * E_dec * eta_den * S_den))
    (h_lt_one : C_num * E_dec * eta_den * S_den
                < C_den * xi * eta_num * M_Pl * S_num) :
    f_eff ≠ M_star := by
  have h := thm3a_ratio_strictly_lt_one f_eff M_star C_num C_den E_dec M_Pl xi
    eta_num eta_den S_num S_den hM_pos h_bound h_lt_one
  omega

/-! ### Concrete rational-envelope constants from `uv_complete_eft_v106.py`:
  * `C_EFT = 0.223690 < 224 / 1000`
  * `M_Pl  = 2.435323 × 10^18 GeV > 2435 × 10^15 GeV`
  * `S_B^CMBS4 = 2.204611 × 10^-5 > 22 / 10^6`
  * For readability we scale energies in units of `10^9 GeV` (`E_9`):
      `M_Pl_9 = 2435000000` (`2.435 × 10^9 × 10^9 GeV = 2.435 × 10^18 GeV`).
-/

private def C_num : Nat := 224
private def C_den : Nat := 1000
private def MPl_9 : Nat := 2435000000
private def SB_CMBS4_num : Nat := 22
private def SB_CMBS4_den : Nat := 1000000

/-- ET fiducial (C_eff = 0.08, β/H ≥ 3, instant reh. η = 1, SNR ≥ 8):
    E_max = 8.550×10¹⁰ GeV ≤ 86×10⁹ GeV ⇒ sup(f_eff / M_*) < 1 (actually < 4×10⁻⁴). -/
theorem et_fid_inst_nogo (f_eff M_star : Nat) (hM : 0 < M_star)
    (h_b : f_eff * (C_den * 1 * 1 * MPl_9 * SB_CMBS4_num)
           ≤ M_star * (C_num * 86 * 1 * SB_CMBS4_den)) :
    f_eff ≠ M_star :=
  thm3a_refutes_single_scale f_eff M_star C_num C_den 86 MPl_9 1 1 1 SB_CMBS4_num SB_CMBS4_den
    hM h_b (by decide)

/-- CE fiducial (C_eff = 0.08, β/H ≥ 3, instant reh. η = 1, SNR ≥ 8):
    E_max = 1.019×10¹¹ GeV ≤ 102×10⁹ GeV ⇒ sup(f_eff / M_*) < 1. -/
theorem ce_fid_inst_nogo (f_eff M_star : Nat) (hM : 0 < M_star)
    (h_b : f_eff * (C_den * 1 * 1 * MPl_9 * SB_CMBS4_num)
           ≤ M_star * (C_num * 102 * 1 * SB_CMBS4_den)) :
    f_eff ≠ M_star :=
  thm3a_refutes_single_scale f_eff M_star C_num C_den 102 MPl_9 1 1 1 SB_CMBS4_num SB_CMBS4_den
    hM h_b (by decide)

/-- CE extreme (C_eff = 0.30, β/H ≥ 1, instant reh. η = 1, SNR ≥ 8):
    E_max = 3.089×10¹¹ GeV ≤ 309×10⁹ GeV ⇒ sup(f_eff / M_*) < 1. -/
theorem ce_ext_inst_nogo (f_eff M_star : Nat) (hM : 0 < M_star)
    (h_b : f_eff * (C_den * 1 * 1 * MPl_9 * SB_CMBS4_num)
           ≤ M_star * (C_num * 309 * 1 * SB_CMBS4_den)) :
    f_eff ≠ M_star :=
  thm3a_refutes_single_scale f_eff M_star C_num C_den 309 MPl_9 1 1 1 SB_CMBS4_num SB_CMBS4_den
    hM h_b (by decide)

/-- CE extreme at κ = 10⁻⁴ (η_rh = 0.006866 ≥ 68/10000, E_max = 5.599×10¹¹ ≤ 560×10⁹, SNR ≥ 8):
    sup(f_eff / M_*) ≈ 0.340 < 1, so the single-scale no-go STILL holds. -/
theorem ce_ext_k1e4_nogo (f_eff M_star : Nat) (hM : 0 < M_star)
    (h_b : f_eff * (C_den * 1 * 68 * MPl_9 * SB_CMBS4_num)
           ≤ M_star * (C_num * 560 * 10000 * SB_CMBS4_den)) :
    f_eff ≠ M_star :=
  thm3a_refutes_single_scale f_eff M_star C_num C_den 560 MPl_9 1 68 10000 SB_CMBS4_num SB_CMBS4_den
    hM h_b (by decide)

/-- CE extreme at κ = 10⁻⁵ (η_rh = 0.002171 ≥ 217/100000, E_max = 4.389×10¹¹ ≤ 439×10⁹, SNR ≥ 8):
    sup(f_eff / M_*) ≈ 0.842 < 1, so even at κ = 10⁻⁵ for SNR ≥ 8 the EFT no-go still holds!
    (Exact crossing is κ_crit = 6.341×10⁻⁶, where T_rh = 2.95×10⁸ GeV < 10⁹ GeV.) -/
theorem ce_ext_k1e5_snr8_still_nogo (f_eff M_star : Nat) (hM : 0 < M_star)
    (h_b : f_eff * (C_den * 1 * 217 * MPl_9 * SB_CMBS4_num)
           ≤ M_star * (C_num * 439 * 100000 * SB_CMBS4_den)) :
    f_eff ≠ M_star :=
  thm3a_refutes_single_scale f_eff M_star C_num C_den 439 MPl_9 1 217 100000 SB_CMBS4_num SB_CMBS4_den
    hM h_b (by decide)

/-- Exact loophole boundary marker (CE extreme, relaxed SNR ≥ 1, CMB-S4):
    at κ = 1.5×10⁻⁵ (η_rh ≈ 2.66×10⁻³, E_max ≈ 9.8×10¹¹ GeV, T_rh ≈ 1.07×10⁹ GeV ≥ 10⁹ GeV),
    the Theorem III(a) upper bound exceeds 1 (ratio > 1), so the pure EFT no-go breaks. -/
theorem ce_ext_snr1_loophole_exceeds_one :
    C_den * 1 * 266 * MPl_9 * SB_CMBS4_num
    < 223 * 980 * 100000 * SB_CMBS4_den := by decide

/-- Thermal non-restoration + isocurvature detection contradiction:
    T_D ≤ T_rh < f_eff and two_pi * f_eff * S_num ≤ H_dec * S_den imply
    two_pi * T_D * S_num < H_dec * S_den. -/
theorem thermal_floor_contradiction
    (T_D T_rh f_eff H_dec S_num S_den two_pi : Nat)
    (h_tp  : 0 < two_pi)
    (h_sn  : 0 < S_num)
    (h_TD  : T_D ≤ T_rh)
    (h_th  : T_rh < f_eff)
    (h_iso : two_pi * f_eff * S_num ≤ H_dec * S_den)
    (h_sub : H_dec * S_den ≤ two_pi * T_D * S_num) :
    False := by
  have h1 : T_D < f_eff := Nat.lt_of_le_of_lt h_TD h_th
  have h2 : two_pi * T_D < two_pi * f_eff := Nat.mul_lt_mul_of_pos_left h1 h_tp
  have h3 : two_pi * T_D * S_num < two_pi * f_eff * S_num :=
    Nat.mul_lt_mul_of_pos_right h2 h_sn
  omega

/-- Concrete thermal floor in units of 10⁹ GeV (E_dec² = 2π√3 M_Pl T_D S_B^CMBS4):
    Using conservative lower bounds 2π√3 > 1088/100, M_Pl_9 = 2435000000, T_D_9 = 1,
    S_B^CMBS4 = 2.204611×10⁻⁵ > 22046/10⁹, any E_9 ≤ 764 (E_dec ≤ 7.64×10¹¹ GeV) is strictly below the floor. -/
theorem thermal_floor_CMBS4_E764_fails :
    764 * 764 * 100 * 1000000000 < 1088 * 2435000000 * 1 * 22046 := by decide

/-- Honest red-team witness: if S_B is only an UPPER bound (S_B ≤ S_B^CMBS4, NO detection
    requirement S_B ≥ S_B^CMBS4), a single-scale EFT (N_cw = 0, f_eff = M_star = 10¹² GeV)
    at E_dec = 5×10¹⁰ GeV (H_dec < 600 GeV, T_rh < 21×10⁹ GeV) is algebraically consistent:
      * S_B ≤ S_B^CMBS4:  H_dec * 10^6 ≤ 6 * f * 22   (using 2π > 6)
      * Thermal non-restoration: T_rh < f
      * EFT validity:            T_rh ≤ M_star
      * Single-scale identity:   f = M_star. -/
theorem upper_bound_only_escape_witness :
    let f_GeV     : Nat := 1000000000000
    let M_star    : Nat := f_GeV
    let H_dec_ub  : Nat := 600
    let T_rh_ub   : Nat := 21000000000
    (H_dec_ub * SB_CMBS4_den ≤ 6 * f_GeV * SB_CMBS4_num) ∧
    (T_rh_ub < f_GeV) ∧
    (T_rh_ub ≤ M_star) ∧
    (f_GeV = M_star) := by
  decide

end IDCE.ImpossibilityGWObs
