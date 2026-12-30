/-
  IDCE Formal Verification — Module 18: Cyclic Return-Map No-Go & Bridge B Obstruction
  Exact symbolic/order-theoretic proofs (Approach D) of:
    1. Discrete FLRW NEC-Lyapunov obstruction: along any finite expanding trajectory
       satisfying NEC (1 + w ≥ 0) at every step, energy density ρ is monotonically
       non-increasing (ρ_final ≤ ρ_0). Consequently, any cyclic return with ρ_DE < ρ_dec
       MUST contain a strictly phantom (NEC-violating) step (1 + w < 0).
    2. Canonical Hubble-Lyapunov obstruction (LaSalle no-go): for ΔH = -c * p² with c > 0,
       any closed return cycle (H_final = H_0) forces p = 0 at every step (static dS only).
    3. Kobayashi (2016) / LMR exponent & integral-bound obstruction:
       for mild phantom w = -1 - ε with 0 < ε < 2/3, the integrand exponent (1 - 3ε/2) > 0,
       and any trajectory whose integral sum strictly exceeds a nonsingularity bound B
       cannot satisfy the nonsingularity inequality everywhere.
    4. Decoupled Bridge B autonomous return-map obstruction:
       - Exact ℤ₂ symmetry σ ↦ -σ of the full Bridge B polynomial potential Vbridge
       - Exact vanishing of the restoring force on the hyperplane σ = 0 (∂V/∂σ|_{σ=0} = 0)
       - Strict positivity of the transverse mass squared ∂²V/∂σ²|_{σ=0} = 2(g² u² - κ_s u c) > 0
         at the anti-aligned late-eon vacuum (u * c < 0, g² ≥ 0, κ_s > 0)
       - Restoring sign property Δσ * ∂V/∂σ(Δσ) > 0 for every nonzero perturbation Δσ
       - Deterministic sign-flip of r_eff(σ) = r_0 - κ_s σ² above threshold r_0 < κ_s σ²
       - Exact conditional period-2 involution u ↦ -u (given external reset)
  Zero `sorry`, zero custom axioms, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.CyclicNoGo

/-- One discrete FLRW continuity step: ρ_next - ρ = -factor * one_plus_w,
    where `factor` represents `3 * H * Δt * ρ ≥ 0` and `one_plus_w` represents `1 + w`. -/
def necStep (ρ ρ_next factor one_plus_w : Int) : Prop :=
  ρ_next - ρ = -(factor * one_plus_w)

/-- If NEC holds (`0 ≤ one_plus_w`) and `0 ≤ factor`, a single expanding step is non-increasing. -/
theorem nec_step_nonincreasing (ρ ρ_next factor one_plus_w : Int)
    (hf : 0 ≤ factor) (hw : 0 ≤ one_plus_w)
    (hstep : necStep ρ ρ_next factor one_plus_w) :
    ρ_next ≤ ρ := by
  unfold necStep at hstep
  have hprod : 0 ≤ factor * one_plus_w := Int.mul_nonneg hf hw
  omega

/-- Final energy density after a finite list of `(factor, one_plus_w)` FLRW steps. -/
def evolveRho : Int → List (Int × Int) → Int
  | ρ, [] => ρ
  | ρ, (f, w1) :: rest => evolveRho (ρ - f * w1) rest

/-- Lyapunov monotonicity: if every step has `0 ≤ factor` and satisfies NEC (`0 ≤ 1 + w`),
    then `evolveRho ρ steps ≤ ρ` for ANY finite trajectory length. -/
theorem nec_chain_monotone (ρ : Int) (steps : List (Int × Int))
    (hnec : ∀ s ∈ steps, 0 ≤ s.1 ∧ 0 ≤ s.2) :
    evolveRho ρ steps ≤ ρ := by
  induction steps generalizing ρ with
  | nil =>
    simp only [evolveRho]
    omega
  | cons hd tl ih =>
    simp only [evolveRho]
    have hhd := hnec hd (by simp)
    have hprod : 0 ≤ hd.1 * hd.2 := Int.mul_nonneg hhd.1 hhd.2
    have htl : ∀ s ∈ tl, 0 ≤ s.1 ∧ 0 ≤ s.2 := fun s hs => hnec s (by simp [hs])
    have hrec : evolveRho (ρ - hd.1 * hd.2) tl ≤ ρ - hd.1 * hd.2 := ih (ρ - hd.1 * hd.2) htl
    omega

/-- Exact Cyclic Return-Map NEC Obstruction (contrapositive of `nec_chain_monotone`):
    For ANY finite expanding trajectory (`∀ s ∈ steps, 0 ≤ s.1`) linking a late-time DE
    density `ρ_DE` to a higher reset density `ρ_dec` (`ρ_DE < ρ_dec`), there MUST exist
    at least one strictly NEC-violating (phantom) step with `0 < factor` and `1 + w < 0`. -/
theorem cyclic_return_violates_nec (ρ_DE ρ_dec : Int) (steps : List (Int × Int))
    (hgap : ρ_DE < ρ_dec)
    (hret : evolveRho ρ_DE steps = ρ_dec)
    (hexp : ∀ s ∈ steps, 0 ≤ s.1) :
    ∃ s ∈ steps, 0 < s.1 ∧ s.2 < 0 := by
  induction steps generalizing ρ_DE with
  | nil =>
    simp only [evolveRho] at hret
    omega
  | cons hd tl ih =>
    simp only [evolveRho] at hret
    have hhd_exp : 0 ≤ hd.1 := hexp hd (by simp)
    have htl_exp : ∀ s ∈ tl, 0 ≤ s.1 := fun s hs => hexp s (by simp [hs])
    by_cases hbad : 0 < hd.1 ∧ hd.2 < 0
    · exact ⟨hd, by simp, hbad.1, hbad.2⟩
    · have hprod_nn : 0 ≤ hd.1 * hd.2 := by
        by_cases hpos : 0 < hd.1
        · have hw_nn : 0 ≤ hd.2 := by omega
          exact Int.mul_nonneg hhd_exp hw_nn
        · have hz : hd.1 = 0 := by omega
          rw [hz]
          simp
      have hgap' : ρ_DE - hd.1 * hd.2 < ρ_dec := by omega
      have ⟨s, hs_mem, hs_pos, hs_neg⟩ := ih (ρ_DE - hd.1 * hd.2) hgap' hret htl_exp
      exact ⟨s, by simp [hs_mem], hs_pos, hs_neg⟩

/-- Final Hubble parameter for a canonical single-field trajectory where each step
    has ΔH = -c * p² (`p` = φ̇, `c > 0`). -/
def evolveCanonicalH (c : Int) : Int → List Int → Int
  | H, [] => H
  | H, p :: rest => evolveCanonicalH c (H - c * (p * p)) rest

/-- Helper: every integer square is non-negative (pure Lean 4 core). -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : x < 0 := by omega
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hneg hneg)

/-- Canonical Hubble parameter is always non-increasing along any finite trajectory. -/
theorem canonical_H_monotone (c H : Int) (hc : 0 < c) (ps : List Int) :
    evolveCanonicalH c H ps ≤ H := by
  induction ps generalizing H with
  | nil =>
    simp only [evolveCanonicalH]
    omega
  | cons p tl ih =>
    simp only [evolveCanonicalH]
    have hp2 : 0 ≤ p * p := int_sq_nonneg p
    have hcp2 : 0 ≤ c * (p * p) := Int.mul_nonneg (Int.le_of_lt hc) hp2
    have hrec : evolveCanonicalH c (H - c * (p * p)) tl ≤ H - c * (p * p) := ih (H - c * (p * p))
    omega

/-- Exact LaSalle / Lyapunov Obstruction for canonical single-field FLRW:
    If a finite trajectory closes (`evolveCanonicalH c H ps = H`) with `c > 0`,
    then every velocity step MUST vanish (`p = 0`) — no non-trivial cyclic orbit exists. -/
theorem canonical_cycle_forces_static (c H : Int) (hc : 0 < c) (ps : List Int)
    (hcyc : evolveCanonicalH c H ps = H) :
    ∀ p ∈ ps, p = 0 := by
  induction ps generalizing H with
  | nil =>
    intro p hp
    simp at hp
  | cons p0 tl ih =>
    simp only [evolveCanonicalH] at hcyc
    have hp02 : 0 ≤ p0 * p0 := int_sq_nonneg p0
    have hcp02 : 0 ≤ c * (p0 * p0) := Int.mul_nonneg (Int.le_of_lt hc) hp02
    have htl_le : evolveCanonicalH c (H - c * (p0 * p0)) tl ≤ H - c * (p0 * p0) :=
      canonical_H_monotone c (H - c * (p0 * p0)) hc tl
    have hcp02_zero : c * (p0 * p0) = 0 := by omega
    have hp02_zero : p0 * p0 = 0 := by
      rcases Int.mul_eq_zero.mp hcp02_zero with hcz | hpz
      · omega
      · exact hpz
    have hp0_zero : p0 = 0 := by
      rcases Int.mul_eq_zero.mp hp02_zero with h | h <;> exact h
    have htl_eq : evolveCanonicalH c H tl = H := by
      rw [hcp02_zero] at hcyc
      simpa using hcyc
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact hp0_zero
    · have htl_eq' : evolveCanonicalH c (H - c * (p0 * p0)) tl = H - c * (p0 * p0) := by
        rw [hcp02_zero]; simpa using htl_eq
      exact ih (H - c * (p0 * p0)) htl_eq' p hmem

/-- Kobayashi (2016) integral-bound contradiction:
    If nonsingularity implies `integral ≤ bound`, then any return trajectory with
    `bound < integral` necessarily violates nonsingularity (hits `F_S ≤ 0`, `D_BS ≤ 0`, or `Θ = 0`). -/
theorem kobayashi_bound_obstruction (integral bound : Int) (nonsingular : Prop)
    (h_kob : nonsingular → integral ≤ bound)
    (h_exceed : bound < integral) :
    ¬ nonsingular := by
  intro hns
  have hle := h_kob hns
  omega

/-- For any mild phantom equation of state `w = -1 - ε` with `0 < ε < 2/3`
    (represented with scale `S > 0` as `0 < eps_s ∧ 3 * eps_s < 2 * S`),
    the Kobayashi integrand exponent `2 * S - 3 * eps_s` is strictly positive,
    driving exponential divergence as the number of e-folds grows. -/
theorem kobayashi_exponent_pos_mild_phantom (S eps_s : Int)
    (h_upper : 3 * eps_s < 2 * S) :
    0 < 2 * S - 3 * eps_s := by
  omega

/-! ## Part 2: Decoupled Bridge B Autonomous Return-Map Obstruction -/

/-- Complete polynomial core of the Bridge B potential (c = cos θ, σ = Starobinsky inflaton). -/
def Vbridge (Λ0 lam g2 r0 κs c u σ : Int) : Int :=
  Λ0 * (1 - c * c)
  + lam * (u * u - 1) * (u * u - 1)
  + g2 * σ * σ * u * u
  + (r0 - κs * σ * σ) * u * c

/-- Formal first derivative ∂Vbridge / ∂σ = 2 σ (g² u² - κ_s u c). -/
def dV_dsigma (g2 κs c u σ : Int) : Int :=
  2 * σ * (g2 * u * u - κs * u * c)

/-- Formal second derivative ∂²Vbridge / ∂σ²|_{σ=0} = 2 (g² u² - κ_s u c). -/
def d2V_dsigma2_zero (g2 κs c u : Int) : Int :=
  2 * (g2 * u * u - κs * u * c)

/-- Exact ℤ₂ reflection symmetry σ ↦ -σ of the full Bridge B potential. -/
theorem Vbridge_sigma_even (Λ0 lam g2 r0 κs c u σ : Int) :
    Vbridge Λ0 lam g2 r0 κs c u (-σ) = Vbridge Λ0 lam g2 r0 κs c u σ := by
  unfold Vbridge
  grind

/-- Exact Invariant Hyperplane Theorem: ∂Vbridge / ∂σ vanishes identically at σ = 0
    for ALL parameter values (Λ0, λ, g², r0, κ_s) and ALL (cos θ, u). -/
theorem dV_dsigma_zero_at_sigma_zero (g2 κs c u : Int) :
    dV_dsigma g2 κs c u 0 = 0 := by
  unfold dV_dsigma
  simp

/-- Strict Transverse Stability Theorem: at any anti-aligned late-eon state (`u * c < 0`)
    with `g² ≥ 0` and `κ_s > 0`, the transverse mass squared `∂²V/∂σ²|_{σ=0}` is strictly
    positive — blocking autonomous classical escape from σ = 0 to the inflationary plateau. -/
theorem transverse_mass_sq_pos_at_late_vacuum (g2 κs c u : Int)
    (hg2 : 0 ≤ g2) (hκs : 0 < κs) (hanti : u * c < 0) :
    0 < d2V_dsigma2_zero g2 κs c u := by
  unfold d2V_dsigma2_zero
  have hgu : 0 ≤ g2 * u * u := by
    have hu2 : 0 ≤ u * u := int_sq_nonneg u
    have h1 : g2 * u * u = g2 * (u * u) := by grind
    rw [h1]
    exact Int.mul_nonneg hg2 hu2
  have hκuc : κs * u * c < 0 := by
    have h1 : κs * u * c = κs * (u * c) := by grind
    rw [h1]
    exact Int.mul_neg_of_pos_of_neg hκs hanti
  omega

/-- Restoring-force theorem: for ANY nonzero perturbation `σ ≠ 0` away from the invariant
    hyperplane at an anti-aligned late-eon vacuum (`u * c < 0`, `g² ≥ 0`, `κ_s > 0`),
    the product `σ * ∂V/∂σ > 0`, so the classical force `-∂V/∂σ` always pulls σ back to 0. -/
theorem restoring_force_pulls_back_to_zero (g2 κs c u σ : Int)
    (hg2 : 0 ≤ g2) (hκs : 0 < κs) (hanti : u * c < 0) (hσ : σ ≠ 0) :
    0 < σ * dV_dsigma g2 κs c u σ := by
  unfold dV_dsigma
  have hm2 : 0 < d2V_dsigma2_zero g2 κs c u :=
    transverse_mass_sq_pos_at_late_vacuum g2 κs c u hg2 hκs hanti
  have hσ2 : 0 < σ * σ := by
    by_cases hpos : 0 < σ
    · exact Int.mul_pos hpos hpos
    · have hneg : σ < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg hneg hneg
  have hrew : σ * (2 * σ * (g2 * u * u - κs * u * c)) =
      (σ * σ) * d2V_dsigma2_zero g2 κs c u := by
    unfold d2V_dsigma2_zero
    grind
  rw [hrew]
  exact Int.mul_pos hσ2 hm2

/-- Deterministic Sign-Flip Theorem: whenever `r0 > 0` and `κ_s * σ² > r0`
    (i.e. above the portal threshold after an external reset), `r_eff` strictly flips sign. -/
theorem bridge_b_reset_branch_flip (r0 κs σ2 : Int)
    (hr0 : 0 < r0) (habove : r0 < κs * σ2) :
    (0 < r0 - κs * 0) ∧ (r0 - κs * σ2 < 0) := by
  constructor <;> omega

/-- Conditional period-2 return map `u ↦ -u` (given an external/stochastic reset):
    exact involution with no fixed points away from `u = 0`. -/
def condFlip (u : Int) : Int := -u

theorem conditional_return_map_period_two (u : Int) (hu : u ≠ 0) :
    condFlip (condFlip u) = u ∧ condFlip u ≠ u := by
  unfold condFlip
  constructor <;> omega

end IDCE.CyclicNoGo
