/-
  IDCE Formal Verification — Module: KGBClassification
  Complete algebraic classification of minimally coupled luminal Horndeski KGB:
    G_4 = M_Pl² / 2,  G_5 = 0  (α_M = α_T = 0, Σ = μ, η = 1)
    K(φ, X) = c_2 X + c_4 X² - V_0 e^{-α φ}
    G_3(φ, X) = g_3 e^{-λ φ} X^{n_G}  (n_G ≥ 1)

  Pure Lean 4.37.1 core (zero `sorry`, zero custom axioms, zero external dependencies).
  Proves:
    1. Exact cleared-denominator (2 * n_G) polynomials for D_BS, c_sN², and Δ_sub,
       matching IDCE/KGBDiscriminant.lean at n_G = 1.
    2. Exact n_G = 1 vs n_G ≥ 2 phase-boundary theorem:
         - x_4 shifts 2*n_G*D_BS by +12*n_G*d,
         - x_4 shifts 2*n_G*c_sN² by +n_G*(8*n_G + 4)*d,
         - x_4 shifts 2*n_G*Δ_sub by -8*n_G*(n_G - 1)*d (zero iff n_G = 1, < 0 iff n_G ≥ 2, d > 0),
         - ℓ shifts 2*n_G*D_BS and 2*n_G*c_sN² identically, leaving Δ_sub invariant for all n_G,
         - exact subluminal ceiling on x_4 for all n_G ≥ 2.
    3. Necessary and sufficient cleared-denominator inequality for Σ'/Σ < 1 - f (I_ISW < 0),
       together with its quadratic-in-c_sN² normal form.
    4. Exact quasi-de Sitter (b' = 0) upper bound b < 2 - 3*Ω_m (1.1 at Ω_m = 0.3),
       general b' ≥ 0 lower bound on c_sN², and uncoupled tracker critical bound
       b_crit = 4(1 - f) / (3Ω_m + 2(1 - f)) (= 32/31 at Ω_m = 3/10, f = 52/100).
    5. Exact n_G = 2 vs n_G = 1 comparison theorem at c_4 = 0 (x_4 = 0):
       2*Δ_sub(n_G=2) - 2*Δ_sub(n_G=1) = 4*(h_φ - x_lin), strictly shrinking the
       superluminal forbidden region Δ_sub < 0 whenever x_lin < h_φ.
-/
namespace IDCE.KGBClassification

/-! ### 1. Exact Cleared-Denominator Polynomials (Factor `2 * n_G`) -/

/-- `2 * n_G * D_BS` for KGB with `G_3 = g_3 e^{-λ φ} X^{n_G}`. -/
def twoNG_DBS (nG b ℓ x_4 x_lin : Int) : Int :=
  nG * (3 * b * b + 12 * nG * b + 12 * x_4 + 2 * x_lin) + 4 * b * ℓ * (nG + 1)

/-- `2 * n_G * c_{sN}² = 2 * n_G * D_BS * c_s²` for the same model. -/
def twoNG_csN2 (nG b ℓ x_4 x_lin h_phi : Int) : Int :=
  nG * (-(b * b) + (12 * nG + 8) * b - 4 * h_phi * nG + (8 * nG + 4) * x_4 + (4 * nG + 2) * x_lin)
    + 4 * b * ℓ * (nG + 1)

/-- `2 * n_G * Δ_sub = 2 * n_G * (D_BS - c_{sN}²)`. -/
def twoNG_Delta (nG b x_4 x_lin h_phi : Int) : Int :=
  nG * (4 * b * b - 8 * b + 4 * h_phi * nG - 8 * (nG - 1) * x_4 - 4 * nG * x_lin)

/-- Exact subtraction identity: `2*n_G*D_BS - 2*n_G*c_sN² = 2*n_G*Δ_sub`. -/
theorem twoNG_Delta_eq_sub (nG b ℓ x_4 x_lin h_phi : Int) :
    twoNG_DBS nG b ℓ x_4 x_lin - twoNG_csN2 nG b ℓ x_4 x_lin h_phi
    = twoNG_Delta nG b x_4 x_lin h_phi := by
  unfold twoNG_DBS twoNG_csN2 twoNG_Delta
  grind

/-- Exact agreement at `n_G = 1` with `IDCE.KGB` (`KGBDiscriminant.lean`). -/
theorem twoNG_matches_nG1 (b ℓ x_4 x_lin h_phi : Int) :
    twoNG_DBS 1 b ℓ x_4 x_lin = 3 * b * b + 8 * b * ℓ + 12 * b + 12 * x_4 + 2 * x_lin ∧
    twoNG_csN2 1 b ℓ x_4 x_lin h_phi
      = -(b * b) + 8 * b * ℓ + 20 * b - 4 * h_phi + 12 * x_4 + 6 * x_lin ∧
    twoNG_Delta 1 b x_4 x_lin h_phi = 4 * b * b - 8 * b + 4 * h_phi - 4 * x_lin := by
  unfold twoNG_DBS twoNG_csN2 twoNG_Delta
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Simultaneous no-ghost (`D_BS > 0`) and subluminal gradient stability
    (`0 < c_s² ≤ 1`) are equivalent to the exact cleared-denominator system. -/
theorem simultaneous_stability_iff (nG b ℓ x_4 x_lin h_phi : Int) :
    (0 < twoNG_DBS nG b ℓ x_4 x_lin ∧
     0 < twoNG_csN2 nG b ℓ x_4 x_lin h_phi ∧
     twoNG_csN2 nG b ℓ x_4 x_lin h_phi ≤ twoNG_DBS nG b ℓ x_4 x_lin)
    ↔
    (0 < twoNG_DBS nG b ℓ x_4 x_lin ∧
     0 < twoNG_csN2 nG b ℓ x_4 x_lin h_phi ∧
     0 ≤ twoNG_Delta nG b x_4 x_lin h_phi) := by
  rw [← twoNG_Delta_eq_sub nG b ℓ x_4 x_lin h_phi]
  omega

/-! ### 2. Exact `n_G = 1` vs `n_G ≥ 2` Phase-Boundary Theorem -/

/-- Exact `x_4` shift of `2 * n_G * D_BS`. -/
theorem x4_shift_DBS (nG b ℓ x_4 x_lin d : Int) :
    twoNG_DBS nG b ℓ (x_4 + d) x_lin - twoNG_DBS nG b ℓ x_4 x_lin = 12 * nG * d := by
  unfold twoNG_DBS
  grind

/-- Exact `x_4` shift of `2 * n_G * c_{sN}²`. -/
theorem x4_shift_csN2 (nG b ℓ x_4 x_lin h_phi d : Int) :
    twoNG_csN2 nG b ℓ (x_4 + d) x_lin h_phi - twoNG_csN2 nG b ℓ x_4 x_lin h_phi
    = nG * (8 * nG + 4) * d := by
  unfold twoNG_csN2
  grind

/-- Exact `x_4` shift of `2 * n_G * Δ_sub`. -/
theorem x4_shift_Delta (nG b x_4 x_lin h_phi d : Int) :
    twoNG_Delta nG b (x_4 + d) x_lin h_phi - twoNG_Delta nG b x_4 x_lin h_phi
    = -(8 * nG * (nG - 1) * d) := by
  unfold twoNG_Delta
  grind

/-- Phase-boundary dichotomy: for any `n_G ≥ 1` and nonzero `x_4` shift `d ≠ 0`,
    `Δ_sub` is invariant under `x_4 ↦ x_4 + d` IF AND ONLY IF `n_G = 1`. -/
theorem delta_x4_invariant_iff_nG1 (nG b x_4 x_lin h_phi d : Int)
    (hnG : 1 ≤ nG) (hd : d ≠ 0) :
    twoNG_Delta nG b (x_4 + d) x_lin h_phi = twoNG_Delta nG b x_4 x_lin h_phi ↔ nG = 1 := by
  have hshift := x4_shift_Delta nG b x_4 x_lin h_phi d
  constructor
  · intro heq
    have hzero : 8 * nG * (nG - 1) * d = 0 := by omega
    have hpos : 0 < 8 * nG := by omega
    have h8 : 8 * nG * (nG - 1) = 0 := by
      rcases Int.mul_eq_zero.mp hzero with h1 | h2
      · exact h1
      · exact absurd h2 hd
    rcases Int.mul_eq_zero.mp h8 with h1 | h2
    · omega
    · omega
  · intro h1
    subst h1
    omega

/-- For all `n_G ≥ 2`, increasing `x_4` by any `d > 0` strictly decreases `Δ_sub`,
    pushing `c_s²` upward toward the luminal boundary `c_s² = 1`. -/
theorem delta_x4_strictly_decreases_nG_ge_2 (nG b x_4 x_lin h_phi d : Int)
    (hnG : 2 ≤ nG) (hd : 0 < d) :
    twoNG_Delta nG b (x_4 + d) x_lin h_phi < twoNG_Delta nG b x_4 x_lin h_phi := by
  have hshift := x4_shift_Delta nG b x_4 x_lin h_phi d
  have hpos : 0 < 8 * nG * (nG - 1) * d :=
    Int.mul_pos (Int.mul_pos (by omega) (by omega)) hd
  omega

/-- Shifting `ℓ` shifts `2*n_G*D_BS` and `2*n_G*c_sN²` by the identical term
    `4 * b * (n_G + 1) * d`, leaving `Δ_sub` identically invariant for ALL `n_G`. -/
theorem ell_shift_identical_and_Delta_invariant (nG b ℓ x_4 x_lin h_phi d : Int) :
    twoNG_DBS nG b (ℓ + d) x_4 x_lin - twoNG_DBS nG b ℓ x_4 x_lin
      = 4 * b * (nG + 1) * d ∧
    twoNG_csN2 nG b (ℓ + d) x_4 x_lin h_phi - twoNG_csN2 nG b ℓ x_4 x_lin h_phi
      = 4 * b * (nG + 1) * d ∧
    twoNG_Delta nG b x_4 x_lin h_phi
      = twoNG_DBS nG b (ℓ + d) x_4 x_lin - twoNG_csN2 nG b (ℓ + d) x_4 x_lin h_phi := by
  refine ⟨?_, ?_, ?_⟩
  · unfold twoNG_DBS; grind
  · unfold twoNG_csN2; grind
  · exact (twoNG_Delta_eq_sub nG b (ℓ + d) x_4 x_lin h_phi).symm

/-- Exact cleared-denominator subluminal ceiling on `x_4` for all `n_G ≥ 1`:
    `0 ≤ 2*n_G*Δ_sub ↔ 2*(n_G - 1)*x_4 ≤ b² - 2*b + h_φ*n_G - n_G*x_lin`. -/
theorem x4_subluminal_ceiling_iff (nG b x_4 x_lin h_phi : Int) (hnG : 1 ≤ nG) :
    0 ≤ twoNG_Delta nG b x_4 x_lin h_phi
    ↔ 2 * (nG - 1) * x_4 ≤ b * b - 2 * b + h_phi * nG - nG * x_lin := by
  unfold twoNG_Delta
  have hfac :
      4 * b * b - 8 * b + 4 * h_phi * nG - 8 * (nG - 1) * x_4 - 4 * nG * x_lin
      = 4 * (b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4) := by
    grind
  rw [hfac]
  constructor
  · intro h
    have h4n : 0 < nG * 4 := Int.mul_pos (by omega) (by omega)
    have hinner : 0 ≤ b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4 := by
      by_cases hge : 0 ≤ b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4
      · exact hge
      · have hlt : b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4 < 0 := by omega
        have hprod :
            nG * (4 * (b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4)) < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) (Int.mul_neg_of_pos_of_neg (by omega) hlt)
        omega
    omega
  · intro h
    have hinner : 0 ≤ b * b - 2 * b + h_phi * nG - nG * x_lin - 2 * (nG - 1) * x_4 := by omega
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) hinner)

/-! ### 3. Necessary & Sufficient Cleared-Denominator g-ISW Bound (`Σ'/Σ < 1 - f`) -/

/-- Cleared-denominator numerator of `(1 - f) - Σ'/Σ` (with `Σ = 1 + b² / (2 c_sN²)`):
    positive iff `I_ISW = Σ'/Σ + f - 1 < 0` (correct LCDM-like g-ISW sign).
    Parameter `S > 0` scales `f` as `f / S` if using integer rationals (set `S = 1` directly). -/
def iswNum (S f b b_p csN2 csN2_p : Int) : Int :=
  (S - f) * csN2 * (2 * csN2 + b * b) - b * (2 * b_p * csN2 - b * csN2_p)

/-- Positivity of the cleared denominator `c_sN² * (2 c_sN² + b²)` whenever `c_sN² > 0`. -/
theorem isw_denom_pos (b csN2 : Int) (hcs : 0 < csN2) :
    0 < csN2 * (2 * csN2 + b * b) := by
  have hb2 : 0 ≤ b * b := by
    by_cases h : 0 ≤ b
    · exact Int.mul_nonneg h h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  exact Int.mul_pos hcs (by omega)

/-- Exact necessary and sufficient condition for the correct g-ISW sign (`Σ'/Σ < 1 - f`):
    `iswNum > 0 ↔ b*(2*b'*c_sN² - b*(c_sN²)') < (1 - f)*c_sN²*(2*c_sN² + b²)`. -/
theorem isw_good_sign_iff (S f b b_p csN2 csN2_p : Int) :
    0 < iswNum S f b b_p csN2 csN2_p
    ↔ b * (2 * b_p * csN2 - b * csN2_p) < (S - f) * csN2 * (2 * csN2 + b * b) := by
  unfold iswNum
  omega

/-- Exact quadratic-in-`c_sN²` normal form of `iswNum`. -/
theorem iswNum_quadratic_in_csN2 (S f b b_p csN2 csN2_p : Int) :
    iswNum S f b b_p csN2 csN2_p
    = 2 * (S - f) * csN2 * csN2 + b * ((S - f) * b - 2 * b_p) * csN2 + b * b * csN2_p := by
  unfold iswNum
  grind

/-! ### 4. Quasi-de Sitter (`b' = 0`) Exact Upper Bound on `b` & Lower Bound on `c_sN²` -/

/-- From Bellini–Sawicki at smooth crossing (`h_φ = 0, Ω_r = 0`), scaled by `S > 0`:
      `2*S * b' = 2*S*c_sN² - b*(2*S - b - 3*Om)`.
    Setting `b' = 0` yields `2*S*c_sN² = b*(2*S - b - 3*Om)`. -/
def twoS_csN2_qdS (S Om b : Int) : Int :=
  b * (2 * S - b - 3 * Om)

/-- At `b' = 0` and `b > 0`, gradient stability (`c_sN² > 0`) strictly requires
    the exact upper bound `b < 2 - 3*Ω_m` (cleared: `b < 2*S - 3*Om`). -/
theorem qdS_csN2_pos_iff_b_upper_bound (S Om b : Int) (hb : 0 < b) :
    0 < twoS_csN2_qdS S Om b ↔ b < 2 * S - 3 * Om := by
  unfold twoS_csN2_qdS
  constructor
  · intro h
    by_cases hlt : b < 2 * S - 3 * Om
    · exact hlt
    · have hle : 2 * S - b - 3 * Om ≤ 0 := by omega
      have hprod : b * (2 * S - b - 3 * Om) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
  · intro h
    exact Int.mul_pos hb (by omega)

/-- Exact benchmark: at `Ω_m = 3/10` (`S = 10, Om = 3`), `b_max = 11/10 = 1.1`. -/
theorem qdS_b_max_benchmark : (2 * 10 - 3 * 3 : Int) = 11 := by decide

/-- For any crossing point with non-decreasing braiding (`b' ≥ 0`),
    Bellini–Sawicki gives the exact lower bound `2*S*c_sN² ≥ b*(2*S - b - 3*Om)`. -/
theorem bs_bp_nonneg_iff_csN2_lower_bound (S Om b csN2 : Int) :
    0 ≤ 2 * S * csN2 - b * (2 * S - b - 3 * Om)
    ↔ twoS_csN2_qdS S Om b ≤ 2 * S * csN2 := by
  unfold twoS_csN2_qdS
  omega

/-- At exact braiding stationarity `b' = 0`, the correct g-ISW sign condition reduces to
    `0 < (S - f)*c_sN²*(2*c_sN² + b²) + b²*(c_sN²)'`. -/
theorem isw_qdS_good_sign_iff (S f b csN2 csN2_p : Int) :
    0 < iswNum S f b 0 csN2 csN2_p
    ↔ 0 < (S - f) * csN2 * (2 * csN2 + b * b) + b * b * csN2_p := by
  unfold iswNum
  grind

/-- Uncoupled tracker critical braiding bound (for ALL `n_G ≥ 1`):
    `3*Om*b < 2*(S - f)*(2*S - b)  ↔  b*(3*Om + 2*(S - f)) < 4*S*(S - f)`. -/
theorem tracker_isw_good_sign_iff_b_crit (S Om f b : Int) :
    3 * Om * b < 2 * (S - f) * (2 * S - b)
    ↔ b * (3 * Om + 2 * (S - f)) < 4 * S * (S - f) := by
  have h1 : 2 * (S - f) * (2 * S - b) = 4 * S * (S - f) - 2 * b * (S - f) := by grind
  have h2 : b * (3 * Om + 2 * (S - f)) = 3 * Om * b + 2 * b * (S - f) := by grind
  omega

/-- Exact rational benchmark at `Ω_m = 3/10, f = 52/100` (`S = 100`):
    `b_crit = 4*100*48 / (3*30 + 2*48) = 19200 / 186 = 32 / 31 ≈ 1.032258`. -/
theorem tracker_b_crit_exact_32_31 :
    (4 * 100 * (100 - 52) : Int) = 19200 ∧
    (3 * 30 + 2 * (100 - 52) : Int) = 186 ∧
    (19200 * 31 : Int) = 32 * (186 * 100) := by
  decide

/-! ### 5. Exact `n_G = 2` vs `n_G = 1` Comparison Theorem at `c_4 = 0` (`x_4 = 0`) -/

/-- `2 * Δ_sub` at `c_4 = 0` (`x_4 = 0`), after dividing out `n_G > 0`. -/
def twoDelta_c4_zero (nG b x_lin h_phi : Int) : Int :=
  4 * b * b - 8 * b + 4 * h_phi * nG - 4 * nG * x_lin

/-- Exact general difference at `c_4 = 0`:
    `2*Δ_sub(n_G2) - 2*Δ_sub(n_G1) = 4*(n_G2 - n_G1)*(h_φ - x_lin)`. -/
theorem twoDelta_c4_zero_diff (nG1 nG2 b x_lin h_phi : Int) :
    twoDelta_c4_zero nG2 b x_lin h_phi - twoDelta_c4_zero nG1 b x_lin h_phi
    = 4 * (nG2 - nG1) * (h_phi - x_lin) := by
  unfold twoDelta_c4_zero
  grind

/-- Exact `n_G = 2` vs `n_G = 1` margin gain at `c_4 = 0`. -/
theorem nG2_minus_nG1_c4_zero (b x_lin h_phi : Int) :
    twoDelta_c4_zero 2 b x_lin h_phi - twoDelta_c4_zero 1 b x_lin h_phi
    = 4 * (h_phi - x_lin) := by
  rw [twoDelta_c4_zero_diff]
  grind

/-- Strictly shrinks the forbidden superluminal region (`Δ_sub < 0`) at `c_4 = 0`:
    whenever `x_lin < h_φ` (in particular, at crossing `h_φ = 0` with `c_2 < 0`, so `x_lin < 0`),
    `n_G = 2` has a STRICTLY larger subluminal margin `2*Δ_sub` than `n_G = 1`. -/
theorem nG2_strictly_shrinks_forbidden_c4_zero (b x_lin h_phi : Int)
    (hlt : x_lin < h_phi) :
    twoDelta_c4_zero 1 b x_lin h_phi < twoDelta_c4_zero 2 b x_lin h_phi := by
  have hdiff := nG2_minus_nG1_c4_zero b x_lin h_phi
  omega

/-- Monotonicity corollary: any `(b, x_lin, h_φ)` subluminal at `n_G = 1` with `c_4 = 0`
    and `x_lin ≤ h_φ` remains strictly (or weakly) subluminal for ALL `n_G ≥ 2`. -/
theorem subluminal_preserved_all_nG_ge_2 (nG b x_lin h_phi : Int)
    (hnG : 2 ≤ nG) (hle : x_lin ≤ h_phi)
    (hsub1 : 0 ≤ twoDelta_c4_zero 1 b x_lin h_phi) :
    0 ≤ twoDelta_c4_zero nG b x_lin h_phi := by
  have hdiff := twoDelta_c4_zero_diff 1 nG b x_lin h_phi
  have hnn : 0 ≤ 4 * (nG - 1) * (h_phi - x_lin) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  omega

end IDCE.KGBClassification
