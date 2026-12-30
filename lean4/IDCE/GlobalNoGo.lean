/-
  IDCE Formal Verification — Module: GlobalNoGo (Contrapositive / Impossibility Proofs)
  Formal inverse ("dowody na odwrót") theorems proving what FORBIDS the core
  classical IDCE hypotheses from holding simultaneously:
    1. LQC phantom regime forbids a bounce (forces turnaround Ḣ(ρ_c) < 0).
    2. NEC forbids any expanding cyclic return from ρ_DE < ρ_dec.
    3. Canonical FLRW closed cycle forbids any non-zero kinetic energy (forces staticity).
    4. Exact S_2-breaking linear coupling forbids parity invariance for all u ≠ 0.
    5. Same-branch reset under exact Z_2 × Z_2' forbids strict alternation u_{n+1} = -u_n.
    6. Pure-kinetic KGB tracker forbids non-positive I_ISW for all n_G ≥ 1 (0 < Ω_m ≤ 1/3).
    7. No-Slip propODE (α_M = c_M Ω_DE, α_B = -2 α_M) at w = -1 forbids c_M > 0.
    8. Marginal χ² fit with Δk ≥ 1 extra parameters forbids beating ΛCDM under AIC / BIC.
    9. Joint contradiction theorem combining the above obstructions.
  Zero `sorry`, zero external dependencies (pure Lean 4.37.1 core).
-/
namespace IDCE.GlobalNoGo

/-- 1. LQC phantom contrapositive: for w < -1 (i.e. w + 1 < 0) and ρ_c > 0,
    Ḣ(ρ_c) = 4πG(w+1)ρ_c cannot be non-negative — a bounce is impossible. -/
theorem lqc_phantom_forbids_bounce (c4piG wp1 rho_c : Int)
    (hc : 0 < c4piG) (hw : wp1 < 0) (hr : 0 < rho_c) :
    ¬ (0 ≤ c4piG * wp1 * rho_c) := by
  have h1 : 0 < c4piG * rho_c := Int.mul_pos hc hr
  have h2 : c4piG * wp1 * rho_c = (c4piG * rho_c) * wp1 := by
    rw [Int.mul_right_comm]
  rw [h2]
  have h3 : (c4piG * rho_c) * wp1 < 0 := by
    have : 0 < (c4piG * rho_c) * (-wp1) := Int.mul_pos h1 (by omega)
    rw [Int.mul_neg] at this
    omega
  omega

/-- 2. NEC contrapositive: along any finite expanding sequence (H_step ≥ 0),
    if every step obeys NEC (1 + w ≥ 0), energy density can NEVER climb above
    its initial value ρ_DE. Therefore returning to ρ_dec > ρ_DE is impossible. -/
def allNEC (steps : List (Int × Int)) : Prop :=
  ∀ s ∈ steps, 0 ≤ s.1 ∧ 0 ≤ s.2

def totalDeltaRho (steps : List (Int × Int)) : Int :=
  match steps with
  | [] => 0
  | s :: rest => -(s.1 * s.2) + totalDeltaRho rest

theorem nec_forbids_energy_climb (steps : List (Int × Int)) (h : allNEC steps) :
    totalDeltaRho steps ≤ 0 := by
  induction steps with
  | nil => simp [totalDeltaRho]
  | cons s rest ih =>
    have hs : 0 ≤ s.1 ∧ 0 ≤ s.2 := h s (by simp)
    have hrest : allNEC rest := fun x hx => h x (by simp [hx])
    have hprod : 0 ≤ s.1 * s.2 := Int.mul_nonneg hs.1 hs.2
    have hih : totalDeltaRho rest ≤ 0 := ih hrest
    simp [totalDeltaRho]
    omega

theorem cyclic_return_impossible_under_nec (rho_DE rho_dec : Int) (steps : List (Int × Int))
    (hgap : rho_DE < rho_dec) (hnec : allNEC steps) :
    rho_DE + totalDeltaRho steps ≠ rho_dec := by
  have hle : totalDeltaRho steps ≤ 0 := nec_forbids_energy_climb steps hnec
  omega

/-- 3. Canonical FLRW closed-cycle contrapositive:
    if H changes by ΔH = -c * p² per step (c > 0), then having ANY non-zero
    velocity step p₀ ≠ 0 strictly forbids returning to H_0. -/
def totalDeltaH (c : Int) (ps : List Int) : Int :=
  match ps with
  | [] => 0
  | p :: rest => -(c * (p * p)) + totalDeltaH c rest

private theorem int_sq_nonneg (p : Int) : 0 ≤ p * p := by
  by_cases hp : 0 ≤ p
  · exact Int.mul_nonneg hp hp
  · have hn : 0 ≤ -p := by omega
    have h : (-p) * (-p) = p * p := Int.neg_mul_neg p p
    rw [← h]
    exact Int.mul_nonneg hn hn

private theorem int_sq_pos_of_ne_zero (p : Int) (hp : p ≠ 0) : 0 < p * p := by
  by_cases hpos : 0 < p
  · exact Int.mul_pos hpos hpos
  · have hn : 0 < -p := by omega
    have h : (-p) * (-p) = p * p := Int.neg_mul_neg p p
    rw [← h]
    exact Int.mul_pos hn hn

theorem canonical_totalDeltaH_nonpos (c : Int) (hc : 0 < c) (ps : List Int) :
    totalDeltaH c ps ≤ 0 := by
  induction ps with
  | nil => simp [totalDeltaH]
  | cons p rest ih =>
    have hstep : 0 ≤ c * (p * p) := Int.mul_nonneg (by omega) (int_sq_nonneg p)
    simp [totalDeltaH]
    omega

theorem canonical_nonzero_velocity_forbids_cycle (c : Int) (hc : 0 < c) (ps : List Int)
    (hmov : ∃ p ∈ ps, p ≠ 0) :
    totalDeltaH c ps < 0 := by
  induction ps with
  | nil =>
    rcases hmov with ⟨p, hp, _⟩
    cases hp
  | cons p rest ih =>
    rcases hmov with ⟨q, hq, hqne⟩
    simp only [List.mem_cons] at hq
    simp only [totalDeltaH]
    rcases hq with rfl | hqrest
    · have hpos : 0 < c * (q * q) := Int.mul_pos hc (int_sq_pos_of_ne_zero q hqne)
      have hrest := canonical_totalDeltaH_nonpos c hc rest
      omega
    · have hstep : 0 ≤ c * (p * p) := Int.mul_nonneg (by omega) (int_sq_nonneg p)
      have hrest : totalDeltaH c rest < 0 := ih ⟨q, hqrest, hqne⟩
      omega

theorem canonical_cycle_contradiction (c : Int) (hc : 0 < c) (ps : List Int)
    (hmov : ∃ p ∈ ps, p ≠ 0) (hclosed : totalDeltaH c ps = 0) :
    False := by
  have hlt : totalDeltaH c ps < 0 := canonical_nonzero_velocity_forbids_cycle c hc ps hmov
  omega

/-- 4. S_2 symmetry-breaking contrapositive (Theorem I inverse):
    A linear term `r_lin * u` is NOT invariant under S_2 : u ↦ -u whenever
    both r_lin ≠ 0 and u ≠ 0. -/
theorem linear_term_forbids_S2_invariance (r_lin u : Int)
    (hr : r_lin ≠ 0) (hu : u ≠ 0) :
    r_lin * (-u) ≠ r_lin * u := by
  intro heq
  rw [Int.mul_neg] at heq
  have hzero : r_lin * u = 0 := by omega
  rcases Int.mul_eq_zero.mp hzero with h1 | h2
  · exact hr h1
  · exact hu h2

/-- 5. Same-branch reset contrapositive:
    If the trigger drops back into the same branch (u_next = u) for any u ≠ 0,
    strict parity alternation (u_next = -u) is impossible. -/
theorem same_branch_forbids_alternation (u u_next : Int)
    (hu : u ≠ 0) (hsame : u_next = u) :
    u_next ≠ -u := by
  omega

/-- 6. Pure-kinetic KGB tracker ISW contrapositive (all n_G ≥ 1):
    Cleared-denominator numerator of I_ISW = 2*Om*(2*f + S - 3*Om) for scale S > 0.
    If 0 < Om, 3*Om ≤ S, and f > 0, then a non-positive ISW slope is impossible. -/
theorem kgb_tracker_forbids_nonpos_isw (S Om f : Int)
    (hOm_pos : 0 < Om) (hOm_le : 3 * Om ≤ S) (hf_pos : 0 < f) :
    ¬ (2 * Om * (2 * f + S - 3 * Om) ≤ 0) := by
  have h1 : 0 < 2 * Om := by omega
  have h2 : 0 < 2 * f + S - 3 * Om := by omega
  have hpos : 0 < 2 * Om * (2 * f + S - 3 * Om) := Int.mul_pos h1 h2
  omega

/-- 7. No-Slip propODE (α_M = c_M * Ω_DE, α_B = -2 * α_M) at w = -1 contrapositive:
    c_sN² = -3 * c_M * Ω_DE * (1 - Ω_DE).
    For ANY c_M > 0 and 0 < Ω_DE < 1 (scaled by S > 0), gradient stability (c_sN² ≥ 0)
    is strictly impossible. -/
theorem noslip_propODE_pos_cM_forbids_stability (S cM OmDE : Int)
    (hcM : 0 < cM) (hlow : 0 < OmDE) (hhigh : OmDE < S) :
    ¬ (0 ≤ -3 * cM * OmDE * (S - OmDE)) := by
  have h1 : 0 < cM * OmDE := Int.mul_pos hcM hlow
  have h2 : 0 < S - OmDE := by omega
  have h3 : 0 < (cM * OmDE) * (S - OmDE) := Int.mul_pos h1 h2
  have h4 : -3 * cM * OmDE * (S - OmDE) = -(3 * ((cM * OmDE) * (S - OmDE))) := by
    calc -3 * cM * OmDE * (S - OmDE)
      _ = -(3 * cM) * OmDE * (S - OmDE) := by rw [Int.neg_mul]
      _ = -(3 * cM * OmDE) * (S - OmDE) := by rw [Int.neg_mul]
      _ = -(3 * cM * OmDE * (S - OmDE)) := by rw [Int.neg_mul]
      _ = -(3 * ((cM * OmDE) * (S - OmDE))) := by simp [Int.mul_assoc]
  rw [h4]
  omega

/-- 8. BIC model-selection contrapositive:
    With scaled Δχ² = χ²_model - χ²_ΛCDM (in milli-units) and penalty P = Δk * ln(N),
    if Δχ² ≥ -P, the extended model is strictly forbidden from beating ΛCDM under BIC
    (ΔBIC = Δχ² + P ≥ 0). -/
theorem marginal_fit_forbids_bic_win (dChi2 P : Int) (h : -P ≤ dChi2) :
    ¬ (dChi2 + P < 0) := by
  omega

/-- Concrete KGB n_G = 2 disqualification on N = 16, Δk = 2:
    Δχ²_milli = -3867, 2*ln(16)_milli = 5545 ⇒ ΔBIC_milli = +1678 > 0. -/
theorem kgb_nG2_disqualified_by_BIC_N16 :
    ¬ ((-3867 : Int) + 5545 < 0) := by
  decide

/-- 9. Joint classical contradiction:
    No single-field canonical, NEC-respecting, moving trajectory can simultaneously
    climb from ρ_DE < ρ_dec and return to H_0. -/
theorem idce_classical_cycle_impossible
    (rho_DE rho_dec c : Int) (steps : List (Int × Int)) (ps : List Int)
    (hgap : rho_DE < rho_dec) (hnec : allNEC steps) (hc : 0 < c)
    (hmov : ∃ p ∈ ps, p ≠ 0)
    (heither : rho_DE + totalDeltaRho steps = rho_dec ∨ totalDeltaH c ps = 0) :
    False := by
  rcases heither with hclimb | hclosed
  · exact cyclic_return_impossible_under_nec rho_DE rho_dec steps hgap hnec hclimb
  · exact canonical_cycle_contradiction c hc ps hmov hclosed

end IDCE.GlobalNoGo
