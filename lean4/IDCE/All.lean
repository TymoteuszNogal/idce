/-
  IDCE Formal Verification — Root Module (`IDCE.All`)
  Imports ALL 16 core modules and verifies ZERO `sorryAx` and ZERO custom axioms
  via `#print axioms`.
-/
import IDCE.LQC
import IDCE.LQCExact
import IDCE.BigRipBDE
import IDCE.Sphalerons
import IDCE.ParityTheorem
import IDCE.Clockwork
import IDCE.ClockworkSpectrum
import IDCE.KGBDiscriminant
import IDCE.KGBnG2
import IDCE.TheoremIII
import IDCE.TheoremIV
import IDCE.TheoremV
import IDCE.BridgeB
import IDCE.StatisticalTests
import IDCE.DiscreteDyn
import IDCE.Extras

#print axioms IDCE.LQC.bounce_at_critical
#print axioms IDCE.LQC.phantom_turnaround_at_critical
#print axioms IDCE.LQC.hubble_max_at_half_critical
#print axioms IDCE.LQCExact.lqc_symmetry_around_half
#print axioms IDCE.LQCExact.lqc_nonneg_physical_domain
#print axioms IDCE.LQCExact.lqc_zero_iff_boundary
#print axioms IDCE.LQCExact.dilution_w_minus_1p2_to_planck
#print axioms IDCE.BigRipBDE.hawking_prefactor_5120
#print axioms IDCE.BigRipBDE.jeans_adiabatic_law
#print axioms IDCE.BigRipBDE.inverse_mass_grows
#print axioms IDCE.Sphalerons.harvey_turner_above_EW_SM
#print axioms IDCE.Sphalerons.harvey_turner_below_EW_SM
#print axioms IDCE.Sphalerons.charge_neutrality_above_EW_exact
#print axioms IDCE.Sphalerons.sm_charge_sum_13
#print axioms IDCE.ParityTheorem.u_cos_S2_invariant
#print axioms IDCE.ParityTheorem.dynamical_bridge_S2_invariant
#print axioms IDCE.ParityTheorem.alternating_iff_opposite_parity
#print axioms IDCE.ParityTheorem.global_charge_zero_even_eons
#print axioms IDCE.Clockwork.zero_mode_left_boundary
#print axioms IDCE.Clockwork.zero_mode_interior
#print axioms IDCE.Clockwork.zero_mode_right_boundary
#print axioms IDCE.Clockwork.clockwork_q3_N9_hierarchy
#print axioms IDCE.ClockworkSpectrum.bondEnergy_eq_zero_iff
#print axioms IDCE.ClockworkSpectrum.chainEnergy_nonneg
#print axioms IDCE.ClockworkSpectrum.q3_hierarchy_table
#print axioms IDCE.KGB.cancellation_c4_lambda_nG1
#print axioms IDCE.KGB.pirinen_exact_crossing_20_799_and_47_19
#print axioms IDCE.KGB.pirinen_floor_one_tenth
#print axioms IDCE.KGBnG2.cross_strictly_subluminal_all_nG
#print axioms IDCE.KGBnG2.c4_cancels_iff_nG1
#print axioms IDCE.TheoremIII.thm3b_eta_rh_cancels
#print axioms IDCE.TheoremIII.clockwork_N9_covers_19683
#print axioms IDCE.TheoremIII.clockwork_pow_mono
#print axioms IDCE.TheoremIII.uv1_score_7_of_9
#print axioms IDCE.TheoremIV.SOU_equals_S1_at_half
#print axioms IDCE.TheoremIV.SFW_lt_S1_all_studied
#print axioms IDCE.TheoremIV.SFW_lt_SOU_for_kappa_le_70
#print axioms IDCE.TheoremIV.SFW_gt_SOU_at_85_and_95
#print axioms IDCE.TheoremIV.SOU_le_S1
#print axioms IDCE.TheoremV.bps_tension_equivalence
#print axioms IDCE.TheoremV.bm3_dneff_ok
#print axioms IDCE.TheoremV.only_bm1_same_trigger
#print axioms IDCE.BridgeB.Vbridge_S2_invariant
#print axioms IDCE.BridgeB.ten_eon_strict_alternation
#print axioms IDCE.BridgeB.ten_eon_zero_net_branch
#print axioms IDCE.StatisticalTests.kgb_nG2_penalized_by_AIC_and_BIC
#print axioms IDCE.StatisticalTests.cpl_preferred_on_N16
#print axioms IDCE.StatisticalTests.delta_aic_improvement_iff
#print axioms IDCE.DiscreteDyn.spectral_gap_strictly_inside_unit_disk
#print axioms IDCE.DiscreteDyn.full_circle_preserves_parity
#print axioms IDCE.DiscreteDyn.altPower_even_pos
#print axioms IDCE.Extras.bde_A_equals_4
#print axioms IDCE.Extras.starobinsky_Ne50
#print axioms IDCE.Extras.hankel_index_w_minus_1p2
#print axioms IDCE.Extras.lattice_bps_kink_exact
