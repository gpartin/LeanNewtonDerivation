/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import LeanNewtonDerivation
open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["LeanNewtonDerivation",
    "LeanNewtonDerivation.Phase", "LeanNewtonDerivation.Release",
    "LeanNewtonDerivation.Gradient", "LeanNewtonDerivation.Adjacent",
    "LeanNewtonDerivation.ObserverBridge", "LeanNewtonDerivation.OccupiedBackground",
    "LeanNewtonDerivation.OccupiedBalance", "LeanNewtonDerivation.MaterialCurrent",
    "LeanNewtonDerivation.Continuity", "LeanNewtonDerivation.CenterAcceleration",
    "LeanNewtonDerivation.NewtonComparison",
    "LeanNewtonDerivation.NewtonObstruction",
    "LeanNewtonDerivation.NativeResponseWitness",
    "LeanNewtonDerivation.CenteredBalance",
    "LeanNewtonDerivation.ActionCenterBridge",
    "LeanNewtonDerivation.SourceResponseObstruction",
    "LeanNewtonDerivation.PacketResponse"]
    ++ ["LeanNewtonDerivation.BackgroundCriterion",
      "LeanNewtonDerivation.ActionBound", "LeanNewtonDerivation.TemporalBound",
      "LeanNewtonDerivation.IndependentNewtonianTarget"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"LeanNewtonDerivation_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "LeanNewtonDerivation_ENVIRONMENT_AUDIT_PASS"

#print axioms LeanNewton.measured_slope
#print axioms LeanNewton.preparation_slope
#print axioms LeanNewton.contrast
#print axioms LeanNewton.radial_limit
#print axioms LeanNewton.far_release
#print axioms LeanNewton.diagonal_gradient
#print axioms LeanNewton.adjacent_clock
#print axioms LeanNewton.transfer
#print axioms LeanNewton.occupiedState_background
#print axioms LeanNewton.occupiedState_nonstationary
#print axioms LeanNewton.occupiedState_gradient_formula
#print axioms LeanNewton.pointHistories_occupied
#print axioms LeanNewton.pointHistories_nonstationary
#print axioms LeanNewton.occupiedChiGradient_formula
#print axioms LeanNewton.occupiedChiGradient_positive
#print axioms LeanNewton.balanceTerm_decomposition
#print axioms LeanNewton.threshold_with_occupied_background
#print axioms LeanNewton.occupied_background_alone_does_not_close_threshold
#print axioms LeanNewton.nativeBondCurrent_reverse
#print axioms LeanNewton.nativeBondCurrent_zero_of_real_multiple
#print axioms LeanNewton.nativeBondCurrent_zero_of_equal_area
#print axioms LeanNewton.current_double_sum_zero
#print axioms LeanNewton.total_charge_conserved
#print axioms LeanNewton.first_moment_increment
#print axioms LeanNewton.first_moment_increment_zero_of_zero_current
#print axioms LeanNewton.first_moment_decreases_iff_negative_current_moment
#print axioms LeanNewton.centered_phase_balance_of_spatial_force
#print axioms LeanNewton.two_site_phase_twist_native_moment
#print axioms LeanNewton.two_site_phase_twist_native_moment_inward
#print axioms LeanNewton.two_site_phase_twist_not_stationary
#print axioms LeanNewton.two_site_phase_twist_v40_5_acceleration_nonzero
#print axioms LeanNewton.two_site_turning_step_returns_candidate
#print axioms LeanNewton.two_site_turning_current_moment_persists
#print axioms LeanNewton.two_site_phase_moment_formula
#print axioms LeanNewton.two_site_phase_moment_inward_of_positive_imag
#print axioms LeanNewton.two_site_scalar_area_false
#print axioms LeanNewton.two_site_scalar_area_true
#print axioms LeanNewton.two_site_scalar_moment_formula
#print axioms LeanNewton.two_site_scalar_moment_inward_of_positive_imag
#print axioms LeanNewton.two_site_scalar_acceleration_support
#print axioms LeanNewton.two_site_scalar_update_coefficient_recurrence
#print axioms LeanNewton.centered_scalar_norm_bounds
#print axioms LeanNewton.two_site_scalar_action_acceleration_bound
#print axioms LeanNewton.two_site_scalar_temporal_norm_bound
#print axioms LeanNewton.center_of_charge_acceleration_eq_current_variation
#print axioms LeanNewton.center_of_charge_acceleration_eq_current_variation_of_conserved_charge
#print axioms LeanNewton.positive_response_inverse_square
#print axioms LeanNewton.center_acceleration_inverse_square_of_clock_response
#print axioms LeanNewton.center_acceleration_of_native_current_response
#print axioms LeanNewton.centered_center_acceleration_zero_of_zero_current
#print axioms LeanNewton.kinematic_hypotheses_do_not_force_newton_response
#print axioms LeanNewton.two_site_action_update_inward_current_witness
#print axioms LeanNewton.two_site_action_update_current_moment_variation_zero
#print axioms LeanNewton.action_phase_charge_first_moment_increment
#print axioms LeanNewton.action_centered_center_acceleration_eq_outward_moment_variation
#print axioms LeanNewton.two_site_clock_sector_does_not_determine_action_moment
#print axioms LeanNewton.two_site_phase_action_response_clock_slope_limit
#print axioms LeanNewton.two_site_scalar_positive_overlap_not_unconditional
#print axioms LeanNewton.two_site_scalar_overlap_change_bound
#print axioms LeanNewton.two_site_scalar_positive_overlap_of_margin
#print axioms LeanNewton.two_site_scalar_positive_overlap_on_finite_history
#print axioms LeanNewton.two_site_scalar_positive_overlap_of_uniform_margin
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_step_positive
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_step_inward
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_two_step_positive
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_two_step_inward
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_three_step_positive
#print axioms LeanNewton.two_site_scalar_explicit_zero_velocity_three_step_inward
#print axioms LeanNewton.two_site_phase_family_not_closed_one_step
#print axioms LeanNewton.two_site_phase_twist_chi_imaginary_response_differs

#print axioms LeanNewton.native_point_readout_to_independent_kernel
#print axioms LeanNewton.native_clock_contrast_to_independent_kernel
#print axioms LeanNewton.independent_clock_short_baseline_limit
#print axioms LeanNewton.unit_axis_native_independent_witness
