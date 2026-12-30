/-
  IDCE Formal Verification — Module 1: Loop Quantum Cosmology (LQC)
  Exact algebraic proofs of bounce vs phantom turnaround at ρ = ρ_c,
  and peak |H| at ρ = ρ_c / 2.
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.LQC

/-- Effective LQC Friedmann RHS scaled by 3/(8πG): f(ρ, ρ_c) = ρ * (ρ_c - ρ). -/
def friedmannScaled (ρ ρc : Int) : Int := ρ * (ρc - ρ)

/-- Effective LQC Raychaudhuri RHS scaled by ρ_c / (4πG):
    hdot(ρ, ρ_c, w) = ρ * (2ρ - ρ_c) * (w + 1). -/
def hdotScaled (ρ ρc w_plus_1 : Int) : Int := ρ * (2 * ρ - ρc) * w_plus_1

/-- Exact identity: ρ_c - 2ρ = -(2ρ - ρ_c). -/
theorem friedmann_derivative_factor (ρ ρc : Int) :
    ρc - 2 * ρ = -(2 * ρ - ρc) := by
  omega

/-- At the critical density ρ = ρ_c, H² = 0. -/
theorem hubble_zero_at_critical (ρc : Int) :
    friedmannScaled ρc ρc = 0 := by
  simp [friedmannScaled]

/-- At ρ = ρ_c, hdotScaled simplifies to ρ_c² * (w + 1). -/
theorem hdot_at_critical (ρc w_plus_1 : Int) :
    hdotScaled ρc ρc w_plus_1 = ρc * ρc * w_plus_1 := by
  unfold hdotScaled
  have h : 2 * ρc - ρc = ρc := by omega
  rw [h]

/-- Bounce theorem: for w > -1 (w_plus_1 > 0) and ρ_c > 0, Ḣ(ρ_c) > 0. -/
theorem bounce_at_critical (ρc w_plus_1 : Int) (hρ : 0 < ρc) (hw : 0 < w_plus_1) :
    0 < hdotScaled ρc ρc w_plus_1 := by
  rw [hdot_at_critical]
  exact Int.mul_pos (Int.mul_pos hρ hρ) hw

/-- Phantom turnaround theorem: for w < -1 (w_plus_1 < 0) and ρ_c > 0, Ḣ(ρ_c) < 0. -/
theorem phantom_turnaround_at_critical (ρc w_plus_1 : Int) (hρ : 0 < ρc) (hw : w_plus_1 < 0) :
    hdotScaled ρc ρc w_plus_1 < 0 := by
  rw [hdot_at_critical]
  exact Int.mul_neg_of_pos_of_neg (Int.mul_pos hρ hρ) hw

/-- Maximum of H² occurs at ρ = ρ_c / 2: completing the square gives
    4 * ρ * (ρ_c - ρ) = ρ_c² - (2ρ - ρ_c)². -/
theorem hubble_max_at_half_critical (ρ ρc : Int) :
    4 * friedmannScaled ρ ρc = ρc * ρc - (2 * ρ - ρc) * (2 * ρ - ρc) := by
  unfold friedmannScaled
  grind

/-- Consequence: at ρ = ρ_c/2 (written ρ_c = 2m), Ḣ = 0 identically. -/
theorem hdot_zero_at_half_critical (m w_plus_1 : Int) :
    hdotScaled m (2 * m) w_plus_1 = 0 := by
  unfold hdotScaled
  have h : 2 * m - 2 * m = 0 := by omega
  simp [h]

end IDCE.LQC
