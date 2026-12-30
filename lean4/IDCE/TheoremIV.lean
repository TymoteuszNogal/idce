/-
  IDCE Formal Verification — Module 7: Theorem IV (Corrected PF/FW Scope)
  Exact integer-scaled (×10^6) verification of the corrected Theorem IV
  inequalities from `results_thm4_pf.json`:
    * S_FW(κ) < S_1 = π²/8 ≈ 1.233701 for all studied κ ∈ {0.15..0.95}
    * S_FW(κ) < S_OU(κ) for κ ≤ 0.70
    * S_FW(κ) > S_OU(κ) for κ ∈ {0.85, 0.95}  (counterexample to naive global claim!)
    * S_OU(0.50) = S_1 identically
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.TheoremIV

/-- Exact scaled S_1 = (π²/8) * 10^6 = 1233701 (rounded to nearest integer). -/
def S1_u : Int := 1233701

/-- Exact linear OU action S_OU(κ) = π² κ (1 - κ) / 2 = 4 * κ * (1 - κ) * S_1.
    Computed with κ scaled by 100 (κ_p ∈ {15, 25, 40, 50, 55, 70, 85, 95}). -/
def SOU_scaled (kp : Int) : Int :=
  (4 * kp * (100 - kp) * S1_u) / 10000

/-- Verified S_FW(κ) * 10^6 values from discrete Freidlin–Wentzell instanton solver. -/
def SFW_data : List (Int × Int) :=
  [(15, 298688), (25, 492563), (40, 762314), (55, 920368),
   (70, 927076), (85, 841454), (95, 751475)]

/-- At κ = 0.50, S_OU(0.50) = S_1 identically (no strict inequality!). -/
theorem SOU_equals_S1_at_half : SOU_scaled 50 = S1_u := by decide

/-- For every studied κ ∈ {0.15, 0.25, 0.40, 0.55, 0.70, 0.85, 0.95}, S_FW(κ) < S_1. -/
theorem SFW_lt_S1_all_studied :
    SFW_data.all (fun p => p.2 < S1_u) = true := by decide

/-- For κ ≤ 0.70 in the studied grid, S_FW(κ) < S_OU(κ). -/
theorem SFW_lt_SOU_for_kappa_le_70 :
    (SFW_data.filter (fun p => p.1 ≤ 70)).all (fun p => p.2 < SOU_scaled p.1) = true := by
  decide

/-- Counterexample proving S_FW < S_OU is FALSE for κ ≥ 0.85:
    at κ = 0.85: 841454 > 629187; at κ = 0.95: 751475 > 234403. -/
theorem SFW_gt_SOU_at_85_and_95 :
    841454 > SOU_scaled 85 ∧ 751475 > SOU_scaled 95 := by decide

/-- Exact symmetry of the linear OU action: S_OU(κ) = S_OU(1 - κ). -/
theorem SOU_symmetric (kp : Int) :
    SOU_scaled (100 - kp) = SOU_scaled kp := by
  unfold SOU_scaled
  have h : (100 - kp) * (100 - (100 - kp)) = kp * (100 - kp) := by grind
  rw [show 4 * (100 - kp) * (100 - (100 - kp)) = 4 * kp * (100 - kp) by grind]

/-- Exact maximum of S_OU at κ = 0.50: for all integer κ_p, S_OU(κ_p) ≤ S_1. -/
theorem SOU_le_S1 (kp : Int) :
    4 * kp * (100 - kp) ≤ 10000 := by
  have hsq : 0 ≤ (2 * kp - 100) * (2 * kp - 100) := by
    by_cases h : 0 ≤ 2 * kp - 100
    · exact Int.mul_nonneg h h
    · have hn : 2 * kp - 100 ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn
  grind

end IDCE.TheoremIV
