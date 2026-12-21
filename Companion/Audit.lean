/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import Companion.LinkTurn
import Companion.Cumulative
import Companion.NoReturn
import Companion.MirrorWindow
import Companion.WeakHistory
import Companion.SignedWindow
import Companion.ClockBias
import Companion.Persistent
import Companion.ClockLoss
import Companion.RadiusMotion
import Companion.FifthField
import Companion.Through5
import Companion.Batch4A
import Companion.BandBias
import Companion.JointRelease
import Companion.CycleField
import Companion.CycleControl
import Companion.PeakRelease
import Companion.SevenJoint
import Companion.DriftInvariant
import Companion.CollectiveWitness
import Companion.CollectiveShell
import Companion.SevenReplay
import Companion.PeakBudget
import Companion.BatchTrace
open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["Companion.Motion", "Companion.Scale",
    "Companion.Current", "Companion.Watch", "Companion.Persistence", "Companion.Sign",
    "Companion.WeakScale", "Companion.WeakFlow", "Companion.WeakCharge",
    "Companion.WeakWindow", "Companion.WeakTest", "Companion.WeakLimit",
    "Companion.Envelope", "Companion.Calibration", "Companion.Shell",
    "Companion.Image", "Companion.Source", "Companion.Positive", "Companion.Symmetry",
    "Companion.GreenBudget", "Companion.Total", "Companion.Differential",
    "Companion.SplitRate", "Companion.Wing", "Companion.Rates",
    "Companion.Constants", "Companion.RotorRate", "Companion.Witness",
    "Companion.AreaRate", "Companion.Price", "Companion.Even", "Companion.Weights",
    "Companion.Direction", "Companion.Reversal",
    "Companion.NetLinks", "Companion.NetShell", "Companion.NetBound",
    "Companion.FirstRate", "Companion.Cumulative", "Companion.Overshoot", "Companion.LinkTurn",
    "Companion.Highest", "Companion.TopField", "Companion.HighStep",
    "Companion.TopLink", "Companion.NoReturn",
    "Companion.MirrorWindow", "Companion.WeakHistory",
    "Companion.Fourth", "Companion.FourthTable",
    "Companion.FoldSupport", "Companion.FoldGeometry", "Companion.FoldInputs", "Companion.FoldBoxes",
    "Companion.FoldTotals", "Companion.FoldRoles", "Companion.FoldSecond",
    "Companion.BiasFloor", "Companion.FirstMean", "Companion.RateSupport",
    "Companion.NativeSum", "Companion.RadiusTwo",
    "Companion.SourceJet", "Companion.AdvanceJet", "Companion.ThirdFormula", "Companion.JetSeeds",
    "Companion.RemoveBath", "Companion.JetShells",
    "Companion.SignedIntervals", "Companion.OddLinear", "Companion.SignedInputs",
    "Companion.SignedBasis", "Companion.SignedLap", "Companion.SignedWell",
    "Companion.SignedAdvance", "Companion.SignedSeeds", "Companion.SignedClock",
    "Companion.SignedDomain", "Companion.SignedStencil", "Companion.SignedCoefficient",
    "Companion.SignedSum", "Companion.SignedTransfer", "Companion.SignedCache",
    "Companion.SignedWindow", "Companion.ClockBias",
    "Companion.FiniteJet", "Companion.KernelReplay", "Companion.KernelPush",
    "Companion.KernelColumns", "Companion.KernelCentral", "Companion.KernelOuter",
    "Companion.KernelBatch0", "Companion.KernelBatch1", "Companion.KernelBatch2",
    "Companion.KernelBatch3", "Companion.KernelClosure", "Companion.Balance",
    "Companion.LaterBias", "Companion.Persistent",
    "Companion.LongWindow", "Companion.UniformWindow", "Companion.PrefixRate",
    "Companion.ClockStencil", "Companion.ClockLoss",
    "Companion.RadiusAlgebra", "Companion.RadiusExterior", "Companion.RadiusSeeds",
    "Companion.RadiusLayers", "Companion.RadiusFlux", "Companion.RadiusSum",
    "Companion.RadiusCache", "Companion.RadiusMargin", "Companion.RadiusMotion",
    "Companion.FifthReplay", "Companion.FifthHome", "Companion.FifthField",
    "Companion.BatchGeometry", "Companion.BatchSites", "Companion.BatchSitesNext", "Companion.BatchRules",
    "Companion.BatchDriver", "Companion.BatchCommon", "Companion.BatchDot", "Companion.BatchRows",
    "Companion.BatchWeights", "Companion.BatchSpeed", "Companion.BatchExtend", "Companion.BatchSlices",
    "Companion.BatchJoin", "Companion.BatchChunks",
    "Companion.BatchMirror", "Companion.BatchTrace", "Companion.Batch3A", "Companion.Batch3B",
    "Companion.Batch3C", "Companion.Batch3D", "Companion.Batch3E", "Companion.Batch3F",
    "Companion.Batch3G", "Companion.Through5", "Companion.BatchWeights4", "Companion.Batch4A",
    "ProofParts.Chunk4From12To24", "ProofParts.Chunk4From24To36",
    "ProofParts.Chunk4From36To48", "ProofParts.Chunk4From48To60",
    "ProofParts.Chunk4From60To72", "ProofParts.Chunk4From72To84",
    "ProofParts.Chunk4From84To96", "ProofParts.Chunk4From96To108",
    "ProofParts.Chunk4From108To120", "ProofParts.Chunk4From120To132",
    "ProofParts.Chunk4From132To144", "ProofParts.Chunk4From144To156",
    "ProofParts.Chunk4From156To168", "ProofParts.Chunk4From168To180",
    "ProofParts.Chunk4From180To192", "ProofParts.Chunk4From192To204",
    "ProofParts.Chunk4From204To216", "ProofParts.Chunk4From216To228",
    "ProofParts.Chunk4From228To240", "ProofParts.Chunk4From240To252",
    "ProofParts.Chunk4From252To264", "ProofParts.Chunk4From264To276",
    "ProofParts.Chunk4From276To288", "ProofParts.Chunk4From288To300",
    "ProofParts.Chunk4From300To312", "ProofParts.Chunk4From312To313",
    "ProofParts.Through6", "Companion.BandBias", "Companion.Concentration",
    "Companion.FiniteFall", "Companion.PairBudget", "Companion.JointRelease",
    "Companion.CycleLaw", "Companion.FirstCycle", "Companion.CycleRelease",
    "Companion.CycleCapacity", "Companion.CycleField", "Companion.CycleControl",
    "Companion.PeakOrder", "Companion.PeakBudget", "Companion.ClimbCheck",
    "Companion.ClimbA", "Companion.ClimbB", "Companion.ClimbC", "Companion.ClimbD", "Companion.ClimbE",
    "Companion.ClimbRows", "Companion.PeakRelease",
    "Companion.SevenBound", "Companion.SevenReplay", "Companion.SevenJoint",
    "Companion.DriftLaw", "Companion.DriftCone", "Companion.DriftRelease", "Companion.DriftInvariant",
    "Companion.PacketKinetic", "Companion.PacketEnvelope", "Companion.PacketForce",
    "Companion.PacketMotion", "Companion.PacketGradient", "Companion.PacketRelease",
    "Companion.PacketLeading", "Companion.PacketClock",
    "Companion.CoupledTangent", "Companion.MaterialCurrent",
    "Companion.FarKernel", "Companion.FarJets", "Companion.FarRate", "Companion.FarMotion",
    "Companion.CollectiveLink", "Companion.CollectiveNative", "Companion.CollectiveMatch",
    "Companion.CollectiveLimit", "Companion.CollectiveSky", "Companion.CollectiveReading",
    "Companion.CollectiveRecovery", "Companion.CollectiveJoint", "Companion.CollectiveResponse",
    "Companion.CollectiveDirect", "Companion.CollectiveGrowth", "Companion.CollectiveWitness",
    "Companion.CollectiveShell"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"NewtonCompanion_AUDITED_MODULE {moduleName}"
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
  logInfo "NewtonCompanion_ENVIRONMENT_AUDIT_PASS"

#print axioms LeanNewton.Motion.release
#print axioms LeanNewton.Motion.measured
#print axioms LeanNewton.Motion.motion_limit
#print axioms LeanNewton.Motion.amplitude_test
#print axioms LeanNewton.Motion.normalized_limit
#print axioms LeanNewton.Motion.phase_test
#print axioms LeanNewton.Motion.control_inputs
#print axioms LeanNewton.After.same_step
#print axioms LeanNewton.After.drift_limit
#print axioms LeanNewton.After.alive
#print axioms LeanNewton.After.control
#print axioms LeanNewton.After.persistence
#print axioms LeanNewton.After.contrast
#print axioms LeanNewton.After.balance
#print axioms LeanNewton.After.negative_outer
#print axioms LeanNewton.Weak.advance_cut
#print axioms LeanNewton.Weak.at_three
#print axioms LeanNewton.Weak.deposit_eq
#print axioms LeanNewton.Weak.leakage_limit
#print axioms LeanNewton.Weak.positive_pair
#print axioms LeanNewton.Weak.acceleration
#print axioms LeanNewton.Weak.weak_release
#print axioms LeanNewton.Weak.leading_test
#print axioms LeanNewton.Weak.calibrated_bounds
#print axioms LeanNewton.Weak.zero_image
#print axioms LeanNewton.Weak.shell_source
#print axioms LeanNewton.Weak.localized
#print axioms LeanNewton.Weak.unforced_zero
#print axioms LeanNewton.Weak.reference_zero
#print axioms LeanNewton.Weak.source_limit
#print axioms LeanNewton.Weak.signed_test
#print axioms LeanNewton.Weak.budget
#print axioms LeanNewton.Weak.sum_bound
#print axioms LeanNewton.Weak.actual
#print axioms LeanNewton.Weak.amplitude_rate
#print axioms LeanNewton.Weak.constants
#print axioms LeanNewton.Weak.price
#print axioms LeanNewton.Weak.negative_derivative
#print axioms LeanNewton.Weak.tilt_negative
#print axioms LeanNewton.Weak.reversal
#print axioms LeanNewton.Weak.pair_bound
#print axioms LeanNewton.Weak.centered
#print axioms LeanNewton.Weak.net_bound
#print axioms LeanNewton.Weak.first_flux_rate
#print axioms LeanNewton.Weak.first_bound
#print axioms LeanNewton.Weak.cumulative
#print axioms LeanNewton.Weak.unforced_stationary
#print axioms LeanNewton.Weak.overshoot_rate
#print axioms LeanNewton.Weak.overshoot_flow
#print axioms LeanNewton.Weak.overshoot
#print axioms LeanNewton.Weak.link_rate
#print axioms LeanNewton.Weak.link_turn
#print axioms LeanNewton.Weak.Drift.Top.roots
#print axioms LeanNewton.Weak.Drift.Leading.current
#print axioms LeanNewton.Weak.Drift.next_top
#print axioms LeanNewton.Weak.Drift.Peak.drift
#print axioms LeanNewton.Weak.Drift.accumulate
#print axioms LeanNewton.Weak.Drift.finite_returns
#print axioms LeanNewton.Weak.Drift.no_repeat
#print axioms LeanNewton.Weak.Drift.single_release
#print axioms LeanNewton.Weak.Drift.full_current
#print axioms LeanNewton.Weak.Drift.window
#print axioms LeanNewton.Weak.Drift.window_bound
#print axioms LeanNewton.Weak.Drift.side
#print axioms LeanNewton.Weak.Drift.return_cost
#print axioms LeanNewton.Weak.Drift.live_state
#print axioms LeanNewton.Weak.Drift.factor_current
#print axioms LeanNewton.Weak.Drift.factor_center
#print axioms LeanNewton.Weak.Drift.sum_continuous
#print axioms LeanNewton.Weak.Drift.normalized
#print axioms LeanNewton.Weak.Drift.same_window
#print axioms LeanNewton.Weak.Drift.fourth_test
#print axioms LeanNewton.Weak.Drift.layer_derivative
#print axioms LeanNewton.Weak.Drift.sum_derivative
#print axioms LeanNewton.Weak.Drift.comparison_limit
#print axioms LeanNewton.Weak.Drift.fourth_inward
#print axioms LeanNewton.Weak.Drift.Certificate.checked
#print axioms LeanNewton.Weak.Drift.Certificate.columns
#print axioms LeanNewton.Weak.Drift.Certificate.initial_bound
#print axioms LeanNewton.Weak.Drift.Certificate.later_floor
#print axioms LeanNewton.Weak.Drift.Certificate.score_of_bounds
#print axioms LeanNewton.Weak.Drift.Certificate.reading
#print axioms LeanNewton.Weak.Drift.Certificate.second_bound
#print axioms LeanNewton.Weak.Drift.Certificate.signed_floor
#print axioms LeanNewton.Weak.Drift.Certificate.bias_slope
#print axioms LeanNewton.Weak.Drift.Certificate.first_mean
#print axioms LeanNewton.Weak.Drift.Certificate.native_sum
#print axioms LeanNewton.Weak.Drift.Certificate.checked_sites
#print axioms LeanNewton.Weak.Drift.Certificate.reading_of_last
#print axioms LeanNewton.Weak.Drift.Certificate.third_formula
#print axioms LeanNewton.Weak.Drift.Certificate.first_seed
#print axioms LeanNewton.Weak.Drift.Certificate.second_seed
#print axioms LeanNewton.Weak.Drift.Certificate.away
#print axioms LeanNewton.Weak.Drift.Certificate.remove_bath
#print axioms LeanNewton.Weak.Drift.Certificate.extra2_off
#print axioms LeanNewton.Weak.Drift.Certificate.extra3_off
#print axioms LeanNewton.Weak.Drift.Certificate.third_edge
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.R.ok.mul
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.atoms
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.exact_bath
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.advance_ok
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.fields
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.pair_sum
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.estimate
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.third_bound
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.transfer
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.window
#print axioms LeanNewton.Weak.Drift.Certificate.detector_field
#print axioms LeanNewton.Weak.Drift.Certificate.detector_limit
#print axioms LeanNewton.Weak.Drift.Certificate.detector_ratio
#print axioms LeanNewton.Weak.Drift.Certificate.measured_bias
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.checked_push
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.rows_checked
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.kernel_checked
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.both_bounds
#print axioms LeanNewton.Weak.Drift.finite_balance
#print axioms LeanNewton.Weak.Drift.no_balance
#print axioms LeanNewton.Weak.Drift.reversal_cost
#print axioms LeanNewton.Weak.Drift.clock_extension
#print axioms LeanNewton.Weak.Drift.fourth_bias
#print axioms LeanNewton.Weak.Drift.same_probe
#print axioms LeanNewton.Weak.Drift.weight_cont
#print axioms LeanNewton.Weak.Drift.score_identity
#print axioms LeanNewton.Weak.Drift.score_test
#print axioms LeanNewton.Weak.Drift.fixed_release_iff
#print axioms LeanNewton.Weak.Drift.start_band
#print axioms LeanNewton.Weak.Drift.prefix_limit
#print axioms LeanNewton.Weak.Drift.prefix_sign
#print axioms LeanNewton.Weak.Drift.stencil_exact
#print axioms LeanNewton.Weak.Drift.window_signs
#print axioms LeanNewton.Weak.Drift.adverse_bound
#print axioms LeanNewton.Weak.Drift.loss_required
#print axioms LeanNewton.Weak.Drift.fixed_probe_barrier
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.off_state
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.bath_outside
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.misses_source
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.valid_layers
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.valid_fields
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.enclose_rate
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.pieces_eq
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.enclose_net
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.netTable_eq
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.score_from_check
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.endpoint
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.propagate
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.bias_through
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.fifth_home
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.home_bound
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.live_fifth_area
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.packed
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.cell_step
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.finish_rows
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.checks3
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.bias_layer5
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.checks4
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.bias_layer6
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.robust_through
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.robust_six
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.pass_mirror
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.skip_group
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.dot_no_push
#print axioms LeanNewton.Weak.Drift.local_factor
#print axioms LeanNewton.Weak.Drift.confined_window
#print axioms LeanNewton.Weak.Drift.timed_factor
#print axioms LeanNewton.Weak.Drift.finite_inverse_square
#print axioms LeanNewton.Weak.Drift.track_split
#print axioms LeanNewton.Weak.Drift.mean_split
#print axioms LeanNewton.Weak.Drift.mean_error
#print axioms LeanNewton.Weak.Drift.all_time_test
#print axioms LeanNewton.Weak.Drift.late_reversal_cost
#print axioms LeanNewton.Weak.Drift.reversal_episode
#print axioms LeanNewton.Weak.Drift.first_transfer
#print axioms LeanNewton.Weak.Drift.joint_through
#print axioms LeanNewton.Weak.Drift.common_six
#print axioms LeanNewton.Weak.Drift.persistent_release
#print axioms LeanNewton.Weak.Drift.Cycles.record
#print axioms LeanNewton.Weak.Drift.Cycles.ordered
#print axioms LeanNewton.Weak.Drift.Cycles.criterion
#print axioms LeanNewton.Weak.Drift.Cycles.live_step
#print axioms LeanNewton.Weak.Drift.Cycles.first_repayment
#print axioms LeanNewton.Weak.Drift.Cycles.next_turn
#print axioms LeanNewton.Weak.Drift.Cycles.failure
#print axioms LeanNewton.Weak.Drift.Cycles.cycle_release
#print axioms LeanNewton.Weak.Drift.Cycles.pair_capacity
#print axioms LeanNewton.Weak.Drift.Cycles.alternatives
#print axioms LeanNewton.Weak.Drift.Cycles.confined_gains_vanish
#print axioms LeanNewton.Weak.Drift.Cycles.continuation_bound
#print axioms LeanNewton.Weak.Drift.Cycles.protected_advances
#print axioms LeanNewton.Weak.Drift.Cycles.signs_do_not_suffice
#print axioms LeanNewton.Weak.Drift.Cycles.uncovered_iff
#print axioms LeanNewton.Weak.Drift.Cycles.actual_failure
#print axioms LeanNewton.Weak.Drift.Cycles.compare_weak
#print axioms LeanNewton.Weak.Drift.Cycles.slope_refutation
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.fifth_climbs
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.positive_increment
#print axioms LeanNewton.Weak.Drift.Cycles.fifth_inward
#print axioms LeanNewton.Weak.Drift.Cycles.earliest
#print axioms LeanNewton.Weak.Drift.Cycles.narrowed_release
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.adverse_cost
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.margin
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.two_step
#print axioms LeanNewton.Weak.Drift.Cycles.clear_seven
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.paid_direct
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.paid_mirror
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.paid_real
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.paid_finish
#print axioms LeanNewton.Weak.Drift.Certificate.Cert.Finite.real_inputs
#print axioms LeanNewton.Weak.Drift.Cycles.joint_seventh
#print axioms LeanNewton.Weak.Drift.Secular.rate_iff
#print axioms LeanNewton.Weak.Drift.Secular.invariant
#print axioms LeanNewton.Weak.Drift.Secular.motion_rule
#print axioms LeanNewton.Weak.Drift.Secular.acceleration_rule
#print axioms LeanNewton.Weak.Drift.Secular.cone
#print axioms LeanNewton.Weak.Drift.Secular.quadratic
#print axioms LeanNewton.Weak.Drift.Secular.acceleration_cost
#print axioms LeanNewton.Weak.Drift.Secular.nonnegative_obstruction
#print axioms LeanNewton.Weak.Drift.Secular.escape_required
#print axioms LeanNewton.Weak.Drift.Secular.confined_zero
#print axioms LeanNewton.Weak.Drift.Secular.arbitrarily_slow
#print axioms LeanNewton.Weak.Drift.Secular.from_fields
#print axioms LeanNewton.Weak.Drift.Secular.field_rule
#print axioms LeanNewton.Weak.Drift.Secular.phase_gain
#print axioms LeanNewton.Weak.Drift.Secular.advancing_turns
#print axioms LeanNewton.Packet.kinetic_zero
#print axioms LeanNewton.Packet.live_inside
#print axioms LeanNewton.Packet.contracted
#print axioms LeanNewton.Packet.demod
#print axioms LeanNewton.Packet.envelope
#print axioms LeanNewton.Packet.current_law
#print axioms LeanNewton.Packet.measured_load
#print axioms LeanNewton.Packet.gap_slope
#print axioms LeanNewton.Packet.gradient_limit
#print axioms LeanNewton.Packet.step
#print axioms LeanNewton.Packet.window
#print axioms LeanNewton.Packet.launch_zero
#print axioms LeanNewton.Packet.return_drive
#print axioms LeanNewton.Packet.reversal_dominance
#print axioms LeanNewton.Packet.signal_inverse_square
#print axioms LeanNewton.Packet.leading_obstruction
#print axioms LeanNewton.Packet.clock_control
#print axioms LeanNewton.Packet.measured_rebound
#print axioms LeanNewton.Packet.joint_rebound
#print axioms LeanNewton.Packet.centered_tangent
#print axioms LeanNewton.Packet.area_first_variation
#print axioms LeanNewton.Packet.substrate_response
#print axioms LeanNewton.Packet.split_charge
#print axioms LeanNewton.Packet.charge_after_release
#print axioms LeanNewton.Packet.aligned_control
#print axioms LeanNewton.Packet.compact_release
#print axioms LeanNewton.Packet.at_rest
#print axioms LeanNewton.Packet.initial_excess
#print axioms LeanNewton.Packet.released_at_rest
#print axioms LeanNewton.Packet.positive_conserved
#print axioms LeanNewton.Far.shiftedGap
#print axioms LeanNewton.Far.mirrorJets
#print axioms LeanNewton.Far.farRate
#print axioms LeanNewton.Far.farSum
#print axioms LeanNewton.Far.displacement_limit
#print axioms LeanNewton.Far.window_limit
#print axioms LeanNewton.Far.no_common_positive
#print axioms LeanNewton.Far.rebound_limit
#print axioms LeanNewton.Far.amplitude_ratio
#print axioms LeanNewton.Far.unequal_rebound
#print axioms LeanNewton.Collective.collectiveLaw
#print axioms LeanNewton.Collective.inverseSquare
#print axioms LeanNewton.Collective.nativeMatch
#print axioms LeanNewton.Collective.signalSlope
#print axioms LeanNewton.Collective.freeSky
#print axioms LeanNewton.Collective.sustainedNative
#print axioms LeanNewton.Collective.controlCharge
#print axioms LeanNewton.Collective.recovery
#print axioms LeanNewton.Collective.edgeLimit
#print axioms LeanNewton.Collective.skyLimit
#print axioms LeanNewton.Collective.directLimit
#print axioms LeanNewton.Collective.recoveringTrial
#print axioms LeanNewton.Collective.jointWitness
#print axioms LeanNewton.Collective.closedInflow
