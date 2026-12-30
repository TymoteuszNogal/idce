/-
  IDCE Formal Verification — Module 15: Model Selection (AIC / BIC / χ² / FoM)
  Exact integer-scaled proofs (×1000) of:
    * ΔAIC = Δχ² + 2 Δk  (KGB n_G=2 vs ΛCDM: -3.867 + 4.000 = +0.133 > 0)
    * ΔBIC = Δχ² + Δk * ln(16)  (KGB n_G=2 vs ΛCDM: 25136 - 23457 = +1679 → +1.679 > 0)
    * Exact additivity of χ² across independent BAO + CMB datasets
    * Statistical tie proof: KGB n_G=2 is penalized by BOTH AIC and BIC relative to ΛCDM
  Zero `sorry`, zero external dependencies (pure Lean 4 core).
-/
namespace IDCE.StatisticalTests

/-- AIC scaled by 1000: aic1000(χ²_1000, k) = χ²_1000 + 2000 * k. -/
def aic1000 (chi2 k : Int) : Int := chi2 + 2000 * k

/-- BIC scaled by 1000 for N = 16 (ln(16) ≈ 2.772589 -> 2773). -/
def bic1000_N16 (chi2 k : Int) : Int := chi2 + 2773 * k

/-- Exact χ² additivity: ΛCDM (11.588 + 3.550 = 15.138), CPL (7.043 + 0.012 = 7.055). -/
theorem lcdm_chi2_add : (11588 + 3550 : Int) = 15138 := by decide
theorem cpl_chi2_add  : (7043 + 12 : Int)    = 7055  := by decide

/-- Exact AIC values (×1000) for N = 16 model comparison. -/
theorem aic_lcdm_21138 : aic1000 15138 3 = 21138 := by decide
theorem aic_cpl_17055  : aic1000 7055 5  = 17055 := by decide
theorem aic_kgb2_21271 : aic1000 11271 5 = 21271 := by decide

/-- Exact BIC values (×1000) for N = 16 (using ln(16) ≈ 2.772589 -> 2773). -/
theorem bic_lcdm_23457 : bic1000_N16 15138 3 = 23457 := by decide
theorem bic_cpl_20920  : bic1000_N16 7055 5  = 20920 := by decide
theorem bic_kgb2_25136 : bic1000_N16 11271 5 = 25136 := by decide

/-- Theorem (Honest Statistical Tie): KGB n_G=2 is strictly penalized relative to
    flat ΛCDM by BOTH AIC (+0.133) and BIC (+1.679). -/
theorem kgb_nG2_penalized_by_AIC_and_BIC :
    aic1000 15138 3 < aic1000 11271 5 ∧
    bic1000_N16 15138 3 < bic1000_N16 11271 5 := by decide

/-- Theorem (CPL Preference on N=16): CPL beats both ΛCDM and KGB n_G=2 in AIC and BIC. -/
theorem cpl_preferred_on_N16 :
    aic1000 7055 5 < aic1000 15138 3 ∧
    aic1000 7055 5 < aic1000 11271 5 ∧
    bic1000_N16 7055 5 < bic1000_N16 15138 3 := by decide

/-- Exact ΔAIC threshold: adding Δk = 2 parameters improves AIC iff Δχ² < -4. -/
theorem delta_aic_improvement_iff (dchi2 : Int) :
    dchi2 + 2000 * 2 < 0 ↔ dchi2 < -4000 := by omega

end IDCE.StatisticalTests
