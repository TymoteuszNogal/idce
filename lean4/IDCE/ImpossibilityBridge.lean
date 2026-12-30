/-
  IDCE Formal Verification — Module: ImpossibilityBridge
  Red-Team / Proof-by-Contradiction formalization of the bridge obstruction
  for single-field Horndeski EFT with G_4 = M_Pl²/2, G_5 = 0 (F_T = G_T = M_Pl²):

    1. Discrete Kobayashi (2016) / LMR (2016) chain inequality (by induction):
       If every healthy step obeys ξ_{k+1} - ξ_k > a_k * F_{T,k} (since F_S > 0),
       then ξ_n - ξ_0 ≥ ∑ a_k * F_{T,k}, and strictly `>` for any non-empty chain.
    2. Eternal/periodic contradiction:
       With a_k > 0 and F_{T,k} > 0, no non-empty healthy chain can close (ξ_n = ξ_0).
    3. Exact finite-interval mild-phantom contradiction at canonical reset (α_B_top ≥ 0):
       Cleared-denominator proof that for 0 < ε < 2/3 (p = S - 3ε/2 > 0) and
       1 + α_B_top ≥ 1 (α_B_top ≥ 0), whenever (3ε/2) * r^p > 1, we have
       ξ_top - ξ_bot < I (Kobayashi violation!).
    4. Exact necessary braiding bound:
       Any healthy finite mild-phantom climb obeying ξ_top ≥ I_lead MUST have
       α_B(t_top) < -3ε/2 < 0 (cannot smoothly return to canonical inflation α_B = 0).
    5. Exact Loophole 5 witness:
       When α_B(t_top) < -3ε/2 while remaining on the Θ > 0 branch (1 + α_B_top > 0),
       the leading-order finite-interval inequality ξ_top > I_lead IS satisfiable!
    6. Canonical subclass (G_3 = 0) NEC obstruction:
       With Ḣ = -X / M_Pl² ≤ 0, climbing from H_DE < H_dec is strictly impossible.
    7. Hawking-Moss upward tunneling action B_HM = C * (1/V_DE - 1/V_dec):
       Strictly positive for 0 < V_DE < V_dec, and strictly increasing with V_dec.
    8. Conditional joint theorem combining the obstructions cleanly.

  Zero `sorry`, zero custom axioms, zero external dependencies (pure Lean 4.37.1 core).
-/
namespace IDCE.ImpossibilityBridge

/-! ## 1. Discrete Kobayashi (2016) / LMR (2016) Inequality by Induction -/

/-- Each step is `(a_k, F_{T,k})` where `a_k > 0` is scale factor and `F_{T,k} > 0` is
    the tensor kinetic coefficient (`M_Pl²` for `G_4 = M_Pl²/2, G_5 = 0`). -/
def kobayashiIntegral (steps : List (Int × Int)) : Int :=
  match steps with
  | [] => 0
  | s :: rest => s.1 * s.2 + kobayashiIntegral rest

/-- Predicate: every step along the trajectory has strictly positive `a_k` and `F_{T,k}`. -/
def allHealthyTensor (steps : List (Int × Int)) : Prop :=
  ∀ s ∈ steps, 0 < s.1 ∧ 0 < s.2

/-- Predicate: discrete Kobayashi step inequality `ξ_{k+1} - ξ_k > a_k * F_{T,k}`
    (follows from `dξ/dt = a (F_S + F_T)` with `F_S > 0` and no `Θ = 0` crossing). -/
def satisfiesKobayashiChain : Int → Int → List (Int × Int) → Prop
  | xi_start, xi_end, [] => xi_end = xi_start
  | xi_start, xi_end, s :: rest =>
      ∃ xi_mid : Int, xi_mid - xi_start > s.1 * s.2 ∧ satisfiesKobayashiChain xi_mid xi_end rest

/-- Inductive Kobayashi lower bound: for any healthy chain (possibly empty),
    `xi_end - xi_start ≥ kobayashiIntegral steps`. -/
theorem kobayashi_chain_bound (xi_start xi_end : Int) (steps : List (Int × Int))
    (hchain : satisfiesKobayashiChain xi_start xi_end steps) :
    xi_end - xi_start ≥ kobayashiIntegral steps := by
  induction steps generalizing xi_start with
  | nil =>
    simp only [satisfiesKobayashiChain, kobayashiIntegral] at *
    omega
  | cons s rest ih =>
    rcases hchain with ⟨xi_mid, hstep, hrest⟩
    have htail : xi_end - xi_mid ≥ kobayashiIntegral rest := ih xi_mid hrest
    simp only [kobayashiIntegral]
    omega

/-- Strict Kobayashi inequality for ANY non-empty chain:
    `xi_end - xi_start > kobayashiIntegral steps`. -/
theorem kobayashi_chain_strict (xi_start xi_end : Int) (s : Int × Int) (rest : List (Int × Int))
    (hchain : satisfiesKobayashiChain xi_start xi_end (s :: rest)) :
    xi_end - xi_start > kobayashiIntegral (s :: rest) := by
  rcases hchain with ⟨xi_mid, hstep, hrest⟩
  have htail : xi_end - xi_mid ≥ kobayashiIntegral rest :=
    kobayashi_chain_bound xi_mid xi_end rest hrest
  simp only [kobayashiIntegral]
  omega

/-- Positivity of the tensor integral for any non-empty healthy trajectory. -/
theorem kobayashi_integral_pos (s : Int × Int) (rest : List (Int × Int))
    (h : allHealthyTensor (s :: rest)) :
    0 < kobayashiIntegral (s :: rest) := by
  have hsum_nonneg : ∀ (xs : List (Int × Int)), allHealthyTensor xs → 0 ≤ kobayashiIntegral xs := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [kobayashiIntegral]
    | cons x tl ih =>
      intro hx
      have hhead : 0 < x.1 ∧ 0 < x.2 := hx x (by simp)
      have htl : allHealthyTensor tl := fun y hy => hx y (by simp [hy])
      have hprod : 0 < x.1 * x.2 := Int.mul_pos hhead.1 hhead.2
      have hrec : 0 ≤ kobayashiIntegral tl := ih htl
      simp only [kobayashiIntegral]
      omega
  have hs : 0 < s.1 ∧ 0 < s.2 := h s (by simp)
  have hrest : allHealthyTensor rest := fun y hy => h y (by simp [hy])
  have hprod : 0 < s.1 * s.2 := Int.mul_pos hs.1 hs.2
  have htail : 0 ≤ kobayashiIntegral rest := hsum_nonneg rest hrest
  simp only [kobayashiIntegral]
  omega

/-- Exact periodic/eternal Kobayashi contradiction:
    No non-empty smooth healthy chain without `Θ = 0` crossing can have `xi_end = xi_start`. -/
theorem kobayashi_periodic_contradiction (xi_0 : Int) (s : Int × Int) (rest : List (Int × Int))
    (hhealthy : allHealthyTensor (s :: rest))
    (hchain : satisfiesKobayashiChain xi_0 xi_0 (s :: rest)) :
    False := by
  have hstrict : xi_0 - xi_0 > kobayashiIntegral (s :: rest) :=
    kobayashi_chain_strict xi_0 xi_0 s rest hchain
  have hpos : 0 < kobayashiIntegral (s :: rest) :=
    kobayashi_integral_pos s rest hhealthy
  omega

/-! ## 2. Exact Finite-Interval Mild-Phantom Climb Obstruction & Braiding Bound -/

/-- Cleared-denominator representation of the finite-interval Kobayashi comparison
    for constant phantom equation of state `w = -1 - ε` (`0 < ε < 2/3`).
    Multiply by positive scale `D > 0` so all fractions are integers:
      - `D_p = 2 * D - 3 * e > 0` represents `2 * (1 - 3ε/2)`
      - `two_D_plus_a = 2 * D + 2 * aB_top > 0` represents `2 * (1 + α_B(t_top))`
      - `R > 1` represents `(a_f / a_0)^{1 - 3ε/2}`
    Leading boundary term: `ξ_top = R / (1 + α_B_top)`.
    Exact integral:        `I = (R - 1) / (1 - 3ε/2)`.
    The finite-interval violation `ξ_top < I` at canonical reset (`aB_top = 0`) is equivalent to:
      `2 * D < 3 * e * R` (i.e. `(3ε/2) * r^p > 1`). -/
theorem finite_climb_alpha_B_zero_violates (D e R : Int)
    (hR : 2 * D < 3 * e * R) :
    R * (2 * D - 3 * e) < (R - 1) * (2 * D) := by
  have h1 : R * (2 * D - 3 * e) = R * (2 * D) - 3 * e * R := by
    calc R * (2 * D - 3 * e)
      _ = R * (2 * D) - R * (3 * e) := by rw [Int.mul_sub]
      _ = R * (2 * D) - 3 * e * R := by
          have : R * (3 * e) = 3 * e * R := Int.mul_comm R (3 * e)
          rw [this]
  have h2 : (R - 1) * (2 * D) = R * (2 * D) - 2 * D := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, h2]
  omega

/-- General non-negative braiding contradiction:
    For ANY `α_B(t_top) ≥ 0` (`aB ≥ 0`), `1 + α_B(t_top) ≥ 1`, so `ξ_top(α_B)` is even
    smaller than `ξ_top(0)`, hence STILL strictly violates Kobayashi `ξ_top < I`. -/
theorem finite_climb_nonneg_alpha_B_violates (D e R aB : Int)
    (haB : 0 ≤ aB) (hR_pos : 0 < R) (hR : 2 * D < 3 * e * R) :
    R * (2 * D - 3 * e) < (R - 1) * (2 * D + 2 * aB) := by
  have hbase : R * (2 * D - 3 * e) < (R - 1) * (2 * D) :=
    finite_climb_alpha_B_zero_violates D e R hR
  have hR_ge_1 : 0 ≤ R - 1 := by omega
  have hmono : (R - 1) * (2 * D) ≤ (R - 1) * (2 * D + 2 * aB) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hR_ge_1
  omega

/-- Exact necessary braiding bound (Loophole L5 condition):
    In the leading regime (`ξ_top_lead ≥ I_lead`, cleared denominator:
    `R * (2D - 3e) ≥ R * (2D + 2*aB)` with `R > 0`), the braiding parameter at the
    high-energy reset MUST satisfy `2 * aB ≤ -3 * e`, i.e., `α_B(t_top) ≤ -3ε/2 < 0`. -/
theorem kobayashi_necessary_braiding_bound (D e R aB : Int)
    (hR_pos : 0 < R)
    (h_sat : R * (2 * D - 3 * e) ≥ R * (2 * D + 2 * aB)) :
    2 * aB ≤ -3 * e := by
  have hle : R * (2 * D + 2 * aB) ≤ R * (2 * D - 3 * e) := h_sat
  have hcancel : 2 * D + 2 * aB ≤ 2 * D - 3 * e :=
    Int.le_of_mul_le_mul_left hle hR_pos
  omega

/-- Strict version of the necessary braiding bound:
    `ξ_top_lead > I_lead` forces `2 * aB < -3 * e` (strictly negative `α_B(t_top) < -3ε/2`). -/
theorem kobayashi_necessary_braiding_bound_strict (D e R aB : Int)
    (he : 0 < e) (hR_pos : 0 < R)
    (h_sat : R * (2 * D - 3 * e) > R * (2 * D + 2 * aB)) :
    2 * aB < -3 * e ∧ aB < 0 := by
  have hcancel : 2 * D + 2 * aB < 2 * D - 3 * e :=
    Int.lt_of_mul_lt_mul_left h_sat (Int.le_of_lt hR_pos)
  constructor <;> omega

/-- Loophole L5 constructive witness:
    There EXISTS a finite-interval mild-phantom configuration with `Θ > 0` (`D + aB > 0`)
    and `α_B(t_top) < -3ε/2` (`2*aB < -3*e`) that genuinely satisfies the leading-order
    finite-interval Kobayashi inequality `R * (2D - 3e) > R * (2D + 2*aB)`. -/
theorem loophole_L5_witness :
    ∃ (D e R aB : Int),
      0 < D ∧ 0 < e ∧ 3 * e < 2 * D ∧ 0 < D + aB ∧ 0 < R ∧
      2 * aB < -3 * e ∧
      R * (2 * D - 3 * e) > R * (2 * D + 2 * aB) := by
  -- Example: ε = 1/5 (D = 10, e = 2, p = 7/10), α_B_top = -1/2 (aB = -5 < -3/10)
  refine ⟨10, 2, 100, -5, ?_⟩
  omega

/-! ## 3. Canonical Subclass (G_3 = 0) NEC Obstruction -/

/-- For canonical single-field Horndeski (`G_3 = 0, G_4 = M_Pl²/2, G_5 = 0`),
    every expanding step satisfies `ΔH = -c * X` with `c > 0` and `X ≥ 0`. -/
def canonicalClimbH (c : Int) : Int → List Int → Int
  | H, [] => H
  | H, x :: rest => canonicalClimbH c (H - c * x) rest

theorem canonical_g3_zero_H_nonincreasing (c H : Int) (hc : 0 < c) (xs : List Int)
    (hX : ∀ x ∈ xs, 0 ≤ x) :
    canonicalClimbH c H xs ≤ H := by
  induction xs generalizing H with
  | nil =>
    simp only [canonicalClimbH]
    omega
  | cons x rest ih =>
    simp only [canonicalClimbH]
    have hx : 0 ≤ x := hX x (by simp)
    have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => hX y (by simp [hy])
    have hcx : 0 ≤ c * x := Int.mul_nonneg (Int.le_of_lt hc) hx
    have hrec : canonicalClimbH c (H - c * x) rest ≤ H - c * x := ih (H - c * x) hrest
    omega

/-- Strict impossibility of canonical (`G_3 = 0`) climb from `H_DE < H_dec`. -/
theorem canonical_g3_zero_forbids_climb (c H_DE H_dec : Int) (hc : 0 < c)
    (xs : List Int) (hX : ∀ x ∈ xs, 0 ≤ x) (hgap : H_DE < H_dec) :
    canonicalClimbH c H_DE xs ≠ H_dec := by
  have hle : canonicalClimbH c H_DE xs ≤ H_DE :=
    canonical_g3_zero_H_nonincreasing c H_DE hc xs hX
  omega

/-! ## 4. Hawking-Moss Upward Tunneling Action B_HM -/

/-- Cleared-denominator numerator of `B_HM = C * (1/V_DE - 1/V_dec) = C * (V_dec - V_DE) / (V_DE * V_dec)`,
    where `C = 24 π² M_Pl⁴ > 0`. -/
def hmNumerator (C V_DE V_dec : Int) : Int :=
  C * (V_dec - V_DE)

/-- `B_HM > 0` whenever `0 < V_DE < V_dec` and `C > 0` (exponential suppression, nonzero rate). -/
theorem hawking_moss_action_pos (C V_DE V_dec : Int)
    (hC : 0 < C) (hgap : V_DE < V_dec) :
    0 < hmNumerator C V_DE V_dec := by
  unfold hmNumerator
  exact Int.mul_pos hC (by omega)

/-- Strict monotonicity of `B_HM` with respect to `V_dec` (cleared-denominator cross-multiplication):
    For `0 < V_DE < V_1 < V_2`, `1/V_DE - 1/V_1 < 1/V_DE - 1/V_2`
    is equivalent to `(V_1 - V_DE) * V_2 < (V_2 - V_DE) * V_1`. -/
theorem hawking_moss_monotone_in_Vdec (V_DE V_1 V_2 : Int)
    (hDE : 0 < V_DE) (h12 : V_1 < V_2) :
    (V_1 - V_DE) * V_2 < (V_2 - V_DE) * V_1 := by
  have h1 : (V_1 - V_DE) * V_2 = V_1 * V_2 - V_DE * V_2 := by
    rw [Int.sub_mul]
  have h2 : (V_2 - V_DE) * V_1 = V_2 * V_1 - V_DE * V_1 := by
    rw [Int.sub_mul]
  have hcomm : V_2 * V_1 = V_1 * V_2 := Int.mul_comm V_2 V_1
  rw [h1, h2, hcomm]
  have hlt : V_DE * V_1 < V_DE * V_2 := Int.mul_lt_mul_of_pos_left h12 hDE
  omega

/-! ## 5. Conditional Joint Impossibility Theorem -/

/-- Exact conditional verdict:
    A smooth, ghost-free, `Θ`-nonzero, single-field Horndeski bridge with `G_4 = M_Pl²/2, G_5 = 0`
    is strictly IMPOSSIBLE if it either:
      (a) closes periodically over a non-empty healthy chain (Kobayashi/LMR 2016),
      (b) lies in the canonical subclass `G_3 = 0` with `H_DE < H_dec` (NEC), OR
      (c) performs a finite mild-phantom climb (`0 < ε < 2/3`) ending at `α_B(t_top) ≥ 0`. -/
theorem conditional_bridge_impossibility
    (xi_0 c H_DE H_dec D e R aB : Int)
    (s : Int × Int) (rest : List (Int × Int)) (xs : List Int)
    (hhealthy : allHealthyTensor (s :: rest))
    (hc : 0 < c) (hX : ∀ x ∈ xs, 0 ≤ x) (hgap : H_DE < H_dec)
    (haB : 0 ≤ aB) (hR_pos : 0 < R) (hR : 2 * D < 3 * e * R)
    (hcase :
      satisfiesKobayashiChain xi_0 xi_0 (s :: rest) ∨
      canonicalClimbH c H_DE xs = H_dec ∨
      R * (2 * D - 3 * e) ≥ (R - 1) * (2 * D + 2 * aB)) :
    False := by
  rcases hcase with hcyc | hcanon | hfin
  · exact kobayashi_periodic_contradiction xi_0 s rest hhealthy hcyc
  · exact canonical_g3_zero_forbids_climb c H_DE H_dec hc xs hX hgap hcanon
  · have hviol := finite_climb_nonneg_alpha_B_violates D e R aB haB hR_pos hR
    omega

end IDCE.ImpossibilityBridge
