import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# IDCE Red-Team Impossibility Theorems (Continuous Real Analysis on `ℝ`)

Formal continuous real-analysis no-go proofs in Mathlib `v4.37.1` on `ℝ`,
with zero `sorry` and only the standard axioms `[propext, Classical.choice, Quot.sound]`:

1. `strict_dissipation_forbids_period`: If `H : ℝ → ℝ` satisfies
   `HasDerivAt H (-c * (φ' t)^2) t` on `[0, T]` with `c > 0`, `T > 0`, and
   `∃ t₀ ∈ [0, T], φ' t₀ ≠ 0`, then `H T ≠ H 0`.
2. `strict_growth_forbids_negative_isw`: If `g : ℝ → ℝ` satisfies
   `HasDerivAt g (d a) a` with `d a > 0` on `[a₁, a₂]` (`a₁ < a₂`), then
   `g a₁ < g a₂` and `¬ (∀ a ∈ [a₁, a₂], deriv g a ≤ 0)`.
3. `alternation_prob_vanishes`: For any `p ∈ (0, 1]` and any `ε > 0`,
   there exists `N : ℕ` such that `(1 - p)^N < ε`.
4. `exact_z2_alternation_vanishes`: Corollary for `p = 1/2`:
   `∀ ε > 0, ∃ N : ℕ, (1/2 : ℝ)^N < ε`.
-/

namespace IDCEMathlibImpossibility

/-- **1. Strict Dissipation Forbids Nontrivial Period**
If `H : ℝ → ℝ` satisfies `H' t = -c * (φ' t)^2` on `[0, T]` with `c > 0` and `T > 0`,
and the trajectory is nontrivial (`∃ t₀ ∈ [0, T], φ' t₀ ≠ 0`), then `H T ≠ H 0`. -/
theorem strict_dissipation_forbids_period
    {H : ℝ → ℝ} {φ' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c)
    (hT : 0 < T)
    (hH : ∀ t ∈ Set.Icc 0 T, HasDerivAt H (-c * (φ' t) ^ 2) t)
    (hnontriv : ∃ t₀ ∈ Set.Icc 0 T, φ' t₀ ≠ 0) :
    H T ≠ H 0 := by
  intro hcycle
  have hanti : AntitoneOn H (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun t ht => (hH t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hH t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hH t (interior_subset ht)).deriv]
      have hsq : 0 ≤ (φ' t) ^ 2 := sq_nonneg (φ' t)
      nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
  have hconst : ∀ t ∈ Set.Icc 0 T, H t = H 0 := by
    intro t ht
    have h1 : H t ≤ H 0 := hanti h0_mem ht ht.1
    have h2 : H T ≤ H t := hanti ht hT_mem ht.2
    linarith
  obtain ⟨t₀, ht₀, hφ₀⟩ := hnontriv
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 T) t₀ :=
    uniqueDiffOn_Icc hT t₀ ht₀
  have h_zero : HasDerivWithinAt H 0 (Set.Icc 0 T) t₀ :=
    (hasDerivWithinAt_const t₀ (Set.Icc 0 T) (H 0)).congr hconst (hconst t₀ ht₀)
  have h_dissip : HasDerivWithinAt H (-c * (φ' t₀) ^ 2) (Set.Icc 0 T) t₀ :=
    (hH t₀ ht₀).hasDerivWithinAt
  have heq : -c * (φ' t₀) ^ 2 = 0 := by
    have h1 : derivWithin H (Set.Icc 0 T) t₀ = 0 := h_zero.derivWithin huniq
    have h2 : derivWithin H (Set.Icc 0 T) t₀ = -c * (φ' t₀) ^ 2 := h_dissip.derivWithin huniq
    linarith
  have hsq_pos : 0 < (φ' t₀) ^ 2 := sq_pos_of_ne_zero hφ₀
  nlinarith

/-- **2. Strict Growth Forbids Negative ISW**
If `g : ℝ → ℝ` (representing `Σ(a)·D(a)/a`) satisfies `HasDerivAt g (d a) a`
with `d a > 0` for all `a ∈ [a₁, a₂]` (`a₁ < a₂`), then `g a₁ < g a₂` and
`¬ (∀ a ∈ [a₁, a₂], deriv g a ≤ 0)`. -/
theorem strict_growth_forbids_negative_isw
    {g d : ℝ → ℝ} {a₁ a₂ : ℝ}
    (ha : a₁ < a₂)
    (hg : ∀ a ∈ Set.Icc a₁ a₂, HasDerivAt g (d a) a)
    (hd : ∀ a ∈ Set.Icc a₁ a₂, 0 < d a) :
    g a₁ < g a₂ ∧ ¬ (∀ a ∈ Set.Icc a₁ a₂, deriv g a ≤ 0) := by
  have ha₁_mem : a₁ ∈ Set.Icc a₁ a₂ := ⟨le_rfl, ha.le⟩
  have ha₂_mem : a₂ ∈ Set.Icc a₁ a₂ := ⟨ha.le, le_rfl⟩
  have hmono : StrictMonoOn g (Set.Icc a₁ a₂) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a₁ a₂)
    · exact fun a ha' => (hg a ha').continuousAt.continuousWithinAt
    · intro a ha'
      rw [(hg a (interior_subset ha')).deriv]
      exact hd a (interior_subset ha')
  refine ⟨hmono ha₁_mem ha₂_mem ha, ?_⟩
  intro hle
  have h1 : deriv g a₁ ≤ 0 := hle a₁ ha₁_mem
  rw [(hg a₁ ha₁_mem).deriv] at h1
  linarith [hd a₁ ha₁_mem]

/-- **3. Guaranteed Infinite Parity Alternation Vanishes Under Any Positive Reset Error**
For any `p ∈ (0, 1]` and any `ε > 0`, there exists `N : ℕ` such that `(1 - p)^N < ε`. -/
theorem alternation_prob_vanishes
    {p ε : ℝ}
    (hp : p ∈ Set.Ioc 0 1)
    (hε : 0 < ε) :
    ∃ N : ℕ, (1 - p) ^ N < ε := by
  apply exists_pow_lt_of_lt_one hε
  linarith [hp.1]

/-- **4. Exact Z₂ Alternation Probability Vanishes (`p = 1/2`)**
For any `ε > 0`, there exists `N : ℕ` such that `(1/2 : ℝ)^N < ε`. -/
theorem exact_z2_alternation_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := by
  intro ε hε
  have hp : (1 / 2 : ℝ) ∈ Set.Ioc 0 1 := by
    constructor <;> norm_num
  obtain ⟨N, hN⟩ := alternation_prob_vanishes hp hε
  refine ⟨N, ?_⟩
  have heq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rwa [heq] at hN

#print axioms strict_dissipation_forbids_period
#print axioms strict_growth_forbids_negative_isw
#print axioms alternation_prob_vanishes
#print axioms exact_z2_alternation_vanishes

end IDCEMathlibImpossibility
