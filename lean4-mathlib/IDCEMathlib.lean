module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# IDCE Cyclic Obstruction Theorem (Continuous Real Analysis)

We prove the continuous real-analysis form of the IDCE cyclic obstruction theorem
using Mathlib's `HasDerivAt` and `antitoneOn_of_deriv_nonpos` on `ℝ`.

Given a differentiable state/free-energy functional `H : ℝ → ℝ` and a phase/order
parameter `φ : ℝ → ℝ` with dissipation relation
  `H' t = -c * (φ' t)^2`
and strict dissipation coefficient `c > 0`:
1. `H` is antitone (monotonically non-increasing) on `[0, T]` (and on all of `ℝ` when global).
2. For all `t₁ ≤ t₂`, `H t₂ ≤ H t₁`.
3. If the system returns to its initial value `H T = H 0` with `T > 0`, then:
   - `H` is constant on `[0, T]`: `∀ t ∈ Set.Icc 0 T, H t = H 0`
   - `H' t = 0` everywhere on `[0, T]`
   - `φ' t = 0` everywhere on `[0, T]`.
-/

namespace IDCEMathlib

public section

/-- Global monotonicity: if `H` has derivative `-c * (φ' t)^2` everywhere on `ℝ` with `c ≥ 0`,
then `H` is antitone on `ℝ` (`t₁ ≤ t₂ → H t₂ ≤ H t₁`). -/
theorem idce_antitone_of_dissipation
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hH : ∀ t : ℝ, HasDerivAt H (-c * (φ' t) ^ 2) t) :
    Antitone H := by
  have hdiff : Differentiable ℝ H := fun t => (hH t).differentiableAt
  apply antitone_of_deriv_nonpos hdiff
  intro t
  rw [(hH t).deriv]
  have hsq : 0 ≤ (φ' t) ^ 2 := sq_nonneg (φ' t)
  nlinarith

/-- Explicit pairwise decrease on `ℝ`. -/
theorem idce_energy_nonincreasing
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hH : ∀ t : ℝ, HasDerivAt H (-c * (φ' t) ^ 2) t)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    H t₂ ≤ H t₁ :=
  idce_antitone_of_dissipation hc hH ht

/-- Local monotonicity on `[0, T]`. -/
theorem idce_antitoneOn_Icc
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 ≤ c)
    (hH : ∀ t ∈ Set.Icc 0 T, HasDerivAt H (-c * (φ' t) ^ 2) t) :
    AntitoneOn H (Set.Icc 0 T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
  · exact (fun t ht => (hH t ht).continuousAt.continuousWithinAt)
  · exact (fun t ht => (hH t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  · intro t ht
    rw [(hH t (interior_subset ht)).deriv]
    have hsq : 0 ≤ (φ' t) ^ 2 := sq_nonneg (φ' t)
    nlinarith

/-- **IDCE Cyclic Obstruction Theorem (Continuous Real Analysis)**
If `H : ℝ → ℝ` satisfies `H' t = -c * (φ' t)^2` on `[0, T]` with `c > 0` and `T > 0`,
and completes a closed cycle `H T = H 0`, then:
1. `H` is constant on `[0, T]`,
2. `H' t = 0` for all `t ∈ [0, T]`, and
3. `φ' t = 0` for all `t ∈ [0, T]`. -/
theorem idce_cyclic_obstruction
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c)
    (hT : 0 < T)
    (hH : ∀ t ∈ Set.Icc 0 T, HasDerivAt H (-c * (φ' t) ^ 2) t)
    (hcycle : H T = H 0) :
    (∀ t ∈ Set.Icc 0 T, H t = H 0) ∧
    (∀ t ∈ Set.Icc 0 T, deriv H t = 0) ∧
    (∀ t ∈ Set.Icc 0 T, φ' t = 0) := by
  have hanti : AntitoneOn H (Set.Icc 0 T) := idce_antitoneOn_Icc hc.le hH
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hconst : ∀ t ∈ Set.Icc 0 T, H t = H 0 := by
    intro t ht
    have h1 : H t ≤ H 0 := hanti h0_mem ht ht.1
    have h2 : H T ≤ H t := hanti ht hT_mem ht.2
    linarith
  have hderiv_zero : ∀ t ∈ Set.Icc 0 T, deriv H t = 0 := by
    intro t ht
    have hderiv_within : HasDerivWithinAt H 0 (Set.Icc 0 T) t := by
      have hcongr : Set.EqOn H (fun _ => H 0) (Set.Icc 0 T) := hconst
      exact (hasDerivWithinAt_const t (Set.Icc 0 T) (H 0)).congr hcongr (hconst t ht)
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t :=
      uniqueDiffOn_Icc hT t ht
    have h_eq : derivWithin H (Set.Icc 0 T) t = 0 := hderiv_within.derivWithin huniq
    have h_at : HasDerivWithinAt H (deriv H t) (Set.Icc 0 T) t := by
      rw [(hH t ht).deriv]
      exact (hH t ht).hasDerivWithinAt
    rw [← h_at.derivWithin huniq, h_eq]
  have hphi_zero : ∀ t ∈ Set.Icc 0 T, φ' t = 0 := by
    intro t ht
    have hd : deriv H t = -c * (φ' t) ^ 2 := (hH t ht).deriv
    have h0 : -c * (φ' t) ^ 2 = 0 := by linarith [hderiv_zero t ht]
    have hsq : (φ' t) ^ 2 = 0 := by
      have : c * (φ' t) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with hc0 | hsq0
      · linarith
      · exact hsq0
    exact sq_eq_zero_iff.mp hsq
  exact ⟨hconst, hderiv_zero, hphi_zero⟩

/-- Corollary: no non-trivial cycle exists if `φ' t₀ ≠ 0` at any `t₀ ∈ [0, T]`. -/
theorem idce_no_nontrivial_cycle
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c)
    (hT : 0 < T)
    (hH : ∀ t ∈ Set.Icc 0 T, HasDerivAt H (-c * (φ' t) ^ 2) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hnonzero : φ' t₀ ≠ 0) :
    H T < H 0 := by
  have hanti : AntitoneOn H (Set.Icc 0 T) := idce_antitoneOn_Icc hc.le hH
  have hle : H T ≤ H 0 := hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  refine lt_of_le_of_ne hle ?_
  intro hcycle
  have hzero := (idce_cyclic_obstruction hc hT hH hcycle).2.2 t₀ ht₀
  exact hnonzero hzero

#print axioms idce_antitone_of_dissipation
#print axioms idce_energy_nonincreasing
#print axioms idce_antitoneOn_Icc
#print axioms idce_cyclic_obstruction
#print axioms idce_no_nontrivial_cycle

end

end IDCEMathlib
