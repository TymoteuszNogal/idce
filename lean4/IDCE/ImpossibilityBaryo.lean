/-
  IDCE Formal Verification — Red-Team Impossibility Module:
  Why Guaranteed Infinite Alternation of Baryon Asymmetry Fails

  Exact pure Lean 4.37.1 proofs (zero `sorry`, zero custom axioms, zero external deps):
    1. Exact Z_2 × Z_2' (ε_b = 0) independent reset:
       - Same-branch probability p_same = 1/2 per cycle ⇒ P_alt(N) = 1 / 2^N
       - Strictly < 1 for all N ≥ 1; failure probability (2^N - 1)/2^N strictly increases
       - Exponential vanishing: ∀ k, ∃ N, k < 2^N; no positive floor ε > 0 survives all N
    2. Any positive Markov flip-error rate p_err = d / (r + d) > 0 (d ≥ 1):
       - Exact Bernoulli induction: r^N * (r + N * d) ≤ (r + d)^N * r
       - Strict monotonicity of (1 - p_err)^N for r > 0
       - Archimedean decay: ∀ ε > 0, ∃ N, (1 - p_err)^N < ε
       - Proof by contradiction: indefinite alternation is impossible for any p_err > 0
    3. Unsequestered clockwork thermal-floor contradiction (T_cw = T_rh):
       - T_D ≤ T_rh < f_local ≤ f_eff ≤ E_dec² / C  ⇒  T_D * C < E_dec²
       - Exact UV-1 contradiction: E_dec = 5.0×10¹⁰ GeV < E_floor = 7.64389×10¹¹ GeV (CMB-S4)
       - Exact UV-1 EFT breakdown: 4π f_eff / T_rh ∈ (1.713×10⁻³, 1.714×10⁻³) ≪ 1
-/
namespace IDCE.ImpossibilityBaryo

/-! ## Part 1: Exact `Z_2 × Z_2'` (`ε_b = 0`) Independent Reset -/

/-- `2^N > 0` for all `N : Nat`. -/
theorem pow2_pos (N : Nat) : 0 < 2 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Strict exponential domination `N < 2^N` by induction on `N`. -/
theorem pow2_gt_self (N : Nat) : N < 2 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos n
    omega

/-- `2^N` is strictly increasing in `N`. -/
theorem pow2_lt_succ (N : Nat) : 2 ^ N < 2 ^ (N + 1) := by
  rw [Nat.pow_succ]
  have hp := pow2_pos N
  omega

/-- For every `N ≥ 1`, `1 / 2^N < 1` (cleared denominator: `1 < 2^N`). -/
theorem z2_alt_lt_one (N : Nat) (hN : 1 ≤ N) : 1 < 2 ^ N := by
  have h := pow2_gt_self N
  omega

/-- Guaranteed alternation over `N ≥ 1` independent `Z_2 × Z_2'` resets is impossible. -/
theorem z2_no_guaranteed_alt (N : Nat) (hN : 1 ≤ N) : ¬ (2 ^ N ≤ 1) := by
  have h := z2_alt_lt_one N hN
  omega

/-- Numerator of the failure probability `P_fail(N) = (2^N - 1) / 2^N`. -/
def z2FailNum (N : Nat) : Nat := 2 ^ N - 1

/-- Exact normalization: `P_alt(N) + P_fail(N) = 1` (cleared denominator `2^N`). -/
theorem z2_alt_plus_fail (N : Nat) : 1 + z2FailNum N = 2 ^ N := by
  unfold z2FailNum
  have hp := pow2_pos N
  omega

/-- For every `N ≥ 1`, failure probability is strictly positive. -/
theorem z2_fail_pos (N : Nat) (hN : 1 ≤ N) : 0 < z2FailNum N := by
  unfold z2FailNum
  have h := z2_alt_lt_one N hN
  omega

/-- Failure probability strictly increases with each cycle:
    `(2^N - 1) / 2^N < (2^(N+1) - 1) / 2^(N+1)` (cleared denominators). -/
theorem z2_fail_strict_increase (N : Nat) :
    z2FailNum N * 2 ^ (N + 1) < z2FailNum (N + 1) * 2 ^ N := by
  unfold z2FailNum
  have hp := pow2_pos N
  have hstep : 2 ^ (N + 1) = 2 ^ N * 2 := Nat.pow_succ 2 N
  rw [hstep]
  have hsub1 : (2 ^ N - 1) * (2 ^ N * 2) = 2 ^ N * (2 ^ N * 2 - 2) := by
    rw [Nat.mul_comm (2 ^ N) 2, ← Nat.mul_assoc, Nat.mul_sub_right_distrib,
        Nat.one_mul, Nat.mul_comm (2 ^ N) 2, Nat.mul_comm]
  have hsub2 : (2 ^ N * 2 - 1) * 2 ^ N = 2 ^ N * (2 ^ N * 2 - 1) := by
    rw [Nat.mul_comm]
  rw [hsub1, hsub2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hp

/-- Exponential vanishing: for every `k : Nat`, there exists `N` with `1/2^N < 1/k` (`k < 2^N`). -/
theorem z2_alt_vanishes (k : Nat) : ∃ N : Nat, k < 2 ^ N :=
  ⟨k, pow2_gt_self k⟩

/-- Proof by contradiction: under exact `Z_2 × Z_2'` independent reset,
    no positive lower bound `ε = eNum / eDen > 0` holds for all `N`. -/
theorem z2_no_positive_lower_bound :
    ¬ ∃ (eNum eDen : Nat), 0 < eNum ∧ 0 < eDen ∧ ∀ N : Nat, eNum * 2 ^ N ≤ eDen := by
  rintro ⟨eNum, eDen, heN, _heD, hbound⟩
  have hN := hbound eDen
  have hpow := pow2_gt_self eDen
  have hle : 2 ^ eDen ≤ eNum * 2 ^ eDen := Nat.le_mul_of_pos_left (2 ^ eDen) heN
  omega

/-! ## Part 2: Any Positive Markov Flip-Error Rate `p_err = d / (r + d) > 0` -/

/-- Exact Bernoulli inequality (cleared denominators) proven by induction on `N : Nat`:
    for retention numerator `r`, error numerator `d`, and denominator `r + d`,
    `r^N * (r + N * d) ≤ (r + d)^N * r`. -/
theorem bernoulli_cleared (r d N : Nat) :
    r ^ N * (r + N * d) ≤ (r + d) ^ N * r := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    have hpow_r : r ^ (n + 1) = r ^ n * r := Nat.pow_succ r n
    have hpow_q : (r + d) ^ (n + 1) = (r + d) ^ n * (r + d) := Nat.pow_succ (r + d) n
    rw [hpow_r, hpow_q]
    have hmul : r ^ n * (r + n * d) * (r + d) ≤ (r + d) ^ n * r * (r + d) :=
      Nat.mul_le_mul_right (r + d) ih
    have hrhs : (r + d) ^ n * r * (r + d) = (r + d) ^ n * (r + d) * r := by
      rw [Nat.mul_assoc, Nat.mul_comm r (r + d), ← Nat.mul_assoc]
    rw [hrhs] at hmul
    have hexpand :
        r ^ n * r * (r + (n + 1) * d) ≤ r ^ n * (r + n * d) * (r + d) := by
      rw [Nat.mul_assoc (r ^ n) r (r + (n + 1) * d)]
      rw [Nat.mul_assoc (r ^ n) (r + n * d) (r + d)]
      apply Nat.mul_le_mul_left
      have h1 : (r + n * d) * (r + d) = r * (r + (n + 1) * d) + n * d * d := by
        simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm]
      rw [h1]
      exact Nat.le_add_right _ _
    exact Nat.le_trans hexpand hmul

/-- Helper: `a^N > 0` whenever `a > 0`. -/
theorem nat_pow_pos {a : Nat} (ha : 0 < a) (N : Nat) : 0 < a ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

/-- Exact monotonicity: for `0 < r` and `0 < d`, `(r / (r + d))^N` strictly decreases at each step. -/
theorem markov_alt_strict_decrease {r d : Nat} (hr : 0 < r) (hd : 0 < d) (N : Nat) :
    r ^ (N + 1) * (r + d) ^ N < r ^ N * (r + d) ^ (N + 1) := by
  have hpr : 0 < r ^ N := nat_pow_pos hr N
  have hpq : 0 < (r + d) ^ N := nat_pow_pos (by omega) N
  rw [Nat.pow_succ r N, Nat.pow_succ (r + d) N]
  have h1 : r ^ N * r * (r + d) ^ N = (r ^ N * (r + d) ^ N) * r := by
    simp [Nat.mul_assoc, Nat.mul_comm]
  have h2 : r ^ N * ((r + d) ^ N * (r + d)) = (r ^ N * (r + d) ^ N) * (r + d) := by
    simp [Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hpr hpq)

/-- Exact normalization: `P_alt(N) + P_fail(N) = 1` (cleared denominator `(r + d)^N`). -/
theorem markov_alt_plus_fail (r d N : Nat) :
    r ^ N + ((r + d) ^ N - r ^ N) = (r + d) ^ N := by
  have hle : r ^ N ≤ (r + d) ^ N := Nat.pow_le_pow_left (Nat.le_add_right r d) N
  omega

/-- Strict power inequality for `r < r + d` and `N ≥ 1`. -/
theorem markov_pow_lt_pow {r d : Nat} (hd : 0 < d) (N : Nat) (hN : 1 ≤ N) :
    r ^ N < (r + d) ^ N := by
  have hstep : r ^ N * (r + N * d) ≤ (r + d) ^ N * r := bernoulli_cleared r d N
  by_cases hr : r = 0
  · subst hr
    have h0 : (0 : Nat) ^ N = 0 := by
      cases N with
      | zero => omega
      | succ n => simp [Nat.pow_succ]
    rw [h0]
    exact nat_pow_pos (by omega) N
  · have hrp : 0 < r := Nat.pos_of_ne_zero hr
    have hpr : 0 < r ^ N := nat_pow_pos hrp N
    have hNd : 0 < N * d := Nat.mul_pos (by omega) hd
    have hlt : r ^ N * r < r ^ N * (r + N * d) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hpr
    have hlt2 : r ^ N * r < (r + d) ^ N * r := Nat.lt_of_lt_of_le hlt hstep
    exact Nat.lt_of_mul_lt_mul_right hlt2

/-- For every `p_err > 0` (`d ≥ 1`) and `N ≥ 1`, failure probability is strictly positive. -/
theorem markov_fail_pos {r d : Nat} (hd : 0 < d) (N : Nat) (hN : 1 ≤ N) :
    0 < (r + d) ^ N - r ^ N := by
  have h := markov_pow_lt_pow (r := r) hd N hN
  omega

/-- Guaranteed alternation over `N ≥ 1` cycles is impossible for any `p_err > 0`. -/
theorem markov_no_guaranteed_alt {r d : Nat} (hd : 0 < d) (N : Nat) (hN : 1 ≤ N) :
    ¬ ((r + d) ^ N ≤ r ^ N) := by
  have h := markov_pow_lt_pow (r := r) hd N hN
  omega

/-- Archimedean decay theorem: for ANY positive flip-error rate `p_err = d / (r + d) > 0`
    and ANY positive threshold `ε = eNum / eDen > 0`, there exists `N` such that
    `(1 - p_err)^N < ε` (cleared denominator: `r^N * eDen < eNum * (r + d)^N`). -/
theorem markov_alt_lt_eps {r d eNum eDen : Nat}
    (hd : 0 < d) (heN : 0 < eNum) (_heD : 0 < eDen) :
    ∃ N : Nat, r ^ N * eDen < eNum * (r + d) ^ N := by
  by_cases hr : r = 0
  · refine ⟨1, ?_⟩
    subst hr
    simp [Nat.pow_one]
    exact Nat.mul_pos heN hd
  · have hrp : 0 < r := Nat.pos_of_ne_zero hr
    let N := eDen * r + 1
    refine ⟨N, ?_⟩
    have hbern : r ^ N * (r + N * d) ≤ (r + d) ^ N * r := bernoulli_cleared r d N
    have hpr : 0 < r ^ N := nat_pow_pos hrp N
    have hN_le_Nd : N ≤ N * d := Nat.le_mul_of_pos_right N hd
    have hstrict_lin : eDen * r < r + N * d := by omega
    have hlin_mul : r + N * d ≤ eNum * (r + N * d) := Nat.le_mul_of_pos_left _ heN
    have h1 : r ^ N * (eDen * r) < r ^ N * (eNum * (r + N * d)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hstrict_lin hlin_mul) hpr
    have h2 : r ^ N * (eNum * (r + N * d)) ≤ eNum * ((r + d) ^ N * r) := by
      have hrw : r ^ N * (eNum * (r + N * d)) = eNum * (r ^ N * (r + N * d)) := by
        simp [Nat.mul_assoc, Nat.mul_comm]
      rw [hrw]
      exact Nat.mul_le_mul_left eNum hbern
    have h3 : (r ^ N * eDen) * r < (eNum * (r + d) ^ N) * r := by
      have hl : (r ^ N * eDen) * r = r ^ N * (eDen * r) := by simp [Nat.mul_assoc]
      have hr_eq : (eNum * (r + d) ^ N) * r = eNum * ((r + d) ^ N * r) := by simp [Nat.mul_assoc]
      rw [hl, hr_eq]
      exact Nat.lt_of_lt_of_le h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3

/-- Proof by contradiction: for ANY positive flip-error rate `p_err = d / (r + d) > 0`,
    no positive lower bound `ε > 0` on strict alternation probability holds for all `N`. -/
theorem markov_no_positive_lower_bound {r d : Nat} (hd : 0 < d) :
    ¬ ∃ (eNum eDen : Nat), 0 < eNum ∧ 0 < eDen ∧
      ∀ N : Nat, eNum * (r + d) ^ N ≤ r ^ N * eDen := by
  rintro ⟨eNum, eDen, heN, heD, hall⟩
  obtain ⟨N, hlt⟩ := markov_alt_lt_eps (r := r) hd heN heD
  have hle := hall N
  omega

/-- Exact correspondence: `Z_2 × Z_2'` independent reset is the `r = 1, d = 1` (`p_err = 1/2`) case. -/
theorem z2_matches_markov (N : Nat) : 1 ^ N = 1 ∧ (1 + 1) ^ N = 2 ^ N := by
  constructor
  · simp
  · rfl

/-! ## Part 3: Unsequestered Clockwork Thermal-Floor Contradiction -/

/-- Exact cleared-denominator inequality chain for unsequestered clockwork (`T_cw = T_rh`):
      `T_D ≤ T_rh < f_local ≤ f_eff ≤ E_dec² / C`  with `C = 2π √3 M_Pl S_B > 0`
    implies `T_D * C < E_dec²`. -/
theorem clockwork_thermal_floor_ineq
    {TD Trh fLoc fEff C Edec2 : Nat}
    (h1 : TD ≤ Trh)
    (h2 : Trh < fLoc)
    (h3 : fLoc ≤ fEff)
    (h4 : fEff * C ≤ Edec2)
    (hC : 0 < C) :
    TD * C < Edec2 := by
  have hTD_lt_fEff : TD < fEff := by omega
  have hmul : TD * C < fEff * C := Nat.mul_lt_mul_of_pos_right hTD_lt_fEff hC
  exact Nat.lt_of_lt_of_le hmul h4

/-- Proof by contradiction: if `E_dec² ≤ T_D * C` (below the thermal floor),
    no choice of `f_local, f_eff, T_rh` satisfies the unsequestered clockwork constraints. -/
theorem clockwork_thermal_floor_contradiction
    {TD Trh fLoc fEff C Edec2 : Nat}
    (h1 : TD ≤ Trh)
    (h2 : Trh < fLoc)
    (h3 : fLoc ≤ fEff)
    (h4 : fEff * C ≤ Edec2)
    (hC : 0 < C)
    (hbelow : Edec2 ≤ TD * C) : False := by
  have hlt := clockwork_thermal_floor_ineq h1 h2 h3 h4 hC
  omega

/-- Exact UV-1 numerical contradiction against the CMB-S4 thermal floor (`7.64389×10¹¹ GeV`). -/
theorem uv1_E_dec_below_floor_CMBS4 :
    (50000000000 : Nat) < 764389244271 := by decide

/-- Exact squared comparison: `(5.0×10¹⁰)² < (7.64389244271×10¹¹)²`. -/
theorem uv1_E_dec_sq_below_floor_sq :
    (50000000000 : Nat) ^ 2 < 764389244271 ^ 2 := by decide

/-- Exact UV-1 numerical contradiction against the Planck thermal floor (`1.13716×10¹² GeV`). -/
theorem uv1_E_dec_below_floor_Planck :
    (50000000000 : Nat) < 1137161427222 := by decide

/-- Exact UV-1 failure of thermal non-restoration (`C3`): `f_local = 2.64×10⁶ GeV < T_rh = 2.0539×10¹⁰ GeV`. -/
theorem uv1_thermal_nonrest_fails :
    (2640000 : Nat) < 20539194650 := by decide

/-- Exact UV-1 failure of single-field EFT cutoff (`C5`): `4π f_eff < T_rh`
    (verified with the strict upper bound `π < 3.1416 = 31416 / 10000` and `f_eff = 2800143 GeV`). -/
theorem uv1_4pi_feff_below_Trh :
    4 * 31416 * (2800143 : Nat) < 10000 * 20539194650 := by decide

/-- Tight rational bracket on the exact UV-1 ratio: `4π f_eff / T_rh ∈ (1.713×10⁻³, 1.714×10⁻³)`
    (using `π ≈ 31415927 / 10^7`, `f_eff = 2800143 GeV`, `T_rh = 20539194650 GeV`). -/
theorem uv1_4pi_feff_ratio_bracket :
    1713 * 10 * (20539194650 : Nat) < 4 * 31415927 * 2800143 ∧
    4 * 31415927 * 2800143 < 1714 * 10 * (20539194650 : Nat) := by decide

/-- UV-2 escape check: `E_dec = 1.2×10¹² GeV` exceeds the CMB-S4 thermal floor
    and satisfies `T_rh < f_local` (via delayed reheating `κ = 10⁻⁵`). -/
theorem uv2_above_thermal_floor_and_nonrest :
    (764389244271 : Nat) < 1200000000000 ∧
    (1070265495 : Nat) < 2000000000 := by decide

end IDCE.ImpossibilityBaryo
