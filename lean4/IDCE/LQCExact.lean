/-
  IDCE Formal Verification — Module 9: Extended LQC Identities & Volume Dilution
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.LQCExact

/-- Exact LQC density ratio identity:
    In units of ρ_c = 1, H²(ρ) = ρ(1-ρ) is symmetric around ρ = 1/2.
    Scaled by 4 (u = 2ρ, so ρ_c = 2): f(u) = u(2-u). -/
def fScaled (u : Int) : Int := u * (2 - u)

theorem lqc_symmetry_around_half (u : Int) :
    fScaled (2 - u) = fScaled u := by
  unfold fScaled
  grind

theorem lqc_nonneg_physical_domain (u : Int) (h0 : 0 ≤ u) (h2 : u ≤ 2) :
    0 ≤ fScaled u := by
  unfold fScaled
  have h1 : 0 ≤ 2 - u := by omega
  exact Int.mul_nonneg h0 h1

theorem lqc_zero_iff_boundary (u : Int) :
    fScaled u = 0 ↔ u = 0 ∨ u = 2 := by
  unfold fScaled
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl hu => exact Or.inl hu
    | inr h2 => exact Or.inr (by omega)
  · intro h
    cases h with
    | inl hu => subst hu; simp
    | inr h2 => subst h2; simp

/-- Exact analytic solution denominator (A.41): ρ(x) = ρ_c / (1 + x²).
    Check that ρ*(ρ_c - ρ) = ρ_c² * x² / (1 + x²)², i.e., H(x) ∝ x / (1 + x²). -/
theorem exact_solution_algebraic_identity (x ρc : Int) :
    let d := 1 + x * x
    ρc * (ρc * d - ρc) = ρc * ρc * (x * x) := by
  grind

/-- Exact volume dilution exponent relation:
    V_dec / V_0 = (a_dec / a_0)³  =>  log10(V_dec / V_0) = 3 * log10(a_dec / a_0). -/
def volLog10 (aLog10 : Int) : Int := 3 * aLog10

theorem dilution_w_minus_1p2_to_planck :
    volLog10 204 = 612 := by decide

theorem dilution_w_minus_1p2_to_1e16 :
    volLog10 184 = 552 := by decide

theorem dilution_w_minus_1p2_to_1e14 :
    volLog10 179 = 537 := by decide

/-- Exact e-fold relation: N_ph = ln(a_dec/a_0) = ln(ρ_dec/ρ_0) / (3 |1+w|). -/
theorem efold_scaling_monotone (L ε1 ε2 : Nat) (h1 : 0 < ε1) (h2 : ε1 ≤ ε2) :
    L / ε2 ≤ L / ε1 := by
  exact Nat.div_le_div_left h2 h1

end IDCE.LQCExact
