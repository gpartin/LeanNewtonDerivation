# Newtonian motion from the populated C19 substrate

## Proof discovery and design review

Discovery ran against the local projects and 21 public checkouts before
starting the proof. The workspace question is GR-MOTION. Lock the following
dependencies for this proof.

* LeanGravityDerivation `dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d`.
  Import LeanEinstein.Stage2.point_histories, measured_point_response,
  continuum_point and LeanEinstein.c19_slice_kernel_fundamental. They describe
  one populated rotating family. The small parameter changes the source at
  fixed mesh. Its first energy variation is supported at the origin. The
  clock is the local chi-radius reading relative to the common far reference.
  Time step 1/19. Do not differentiate a bare far-field equivalence.
* C19Core `256162ba4119650411258c4776638458ad21a481`.
  Use Stage1.FreelyEvolves, V37WeakSourceBalance.rotatingLayers and
  V2.harmonic_phase_step_laws in the infinite geometry. The scalar temporal
  recurrence applies to the aligned history. For a localized disturbance
  the bonds and the response of chi have to be included.
* LeanDarkMatterDerivation `7e39d6cb78cd8f28081eee98d1e8ddc877c4dcce`.
  Dent.Inference.zero_tail prevents borrowing the far coefficient from a
  finite-time local launch. Different initial data. No import.
* LeanLensingDerivation local base `284352eb7b57443b422104886e9e9c8839aa8028`.
  LightDeflection.Mobility.alternatives varies preparation with the window.
  Local work on Matter.released and the two phase choices is unpinned.
  Use as a warning about initial data only. No dependency on working files.
  Neither a single-layer flux nor two separate existential histories supply a
  trajectory theorem.

## Status and precise scope

| Stage | Status | Lean result or missing link |
| --- | --- | --- |
| 1 | Proved on the aligned point family | `readout`, `measured_slope`, `sensitivity_pos` |
| 2 | Two temporal samples proved | `unique_counter`, `no_mixing`, `centered`, `preparation_slope`, `far_release`. Coupled spatial modes and localization remain open. |
| 3 | Open | Position, time and acceleration from a common probe history |
| 4 | Clock prediction proved | `source_calibration`, `contrast`, `radial_limit`. Comparison with acceleration awaits stage 3. |
| 5 | Open | Independence from admissible probe preparation |

All named declarations are in the LeanNewton namespace. For normalized
present and prior samples 1 and conjugate(d), write the prior as
(1−B) conjugate(z) + B z where z is the local forward phase. For a prior
chosen at source strength a s, the imaginary part of B has derivative at s=0

    (1−a) sensitivity × (clock deficit derivative) / (2 Im z₀).

Here a controls only the sample used for the comparison. The actual
history has strength s. The exterior nonvanishing theorem fixes a ≠ 1,
excludes a finite set of sites and allows the strength interval to depend
on site and a. It provides no uniform finite-strength far-field estimate.
The temporal coefficient does not measure a fraction of matter moving
backward. Spatial bonds can affect the next sample.

## Required stages and failure tests

1. Recover the temporal phase of the populated source from adjacent native
   fields and compare with its measured clock. Compute the signed first
   variation in the exterior. A vanishing signal would invalidate this route.
2. Classify release data. Resolve two consecutive samples against both
   temporal roots. Test whether a common reference phase is interchangeable
   with a locally matched one at first order. Then derive a localized
   freely evolving material preparation, including its spatial and coupled
   response. Check zero initial current and persistence of localization.
3. Measure acceleration. Use the same source and probe history, an independent
   material clock and ruler and a matched no-source control. Bound spreading,
   preparation transients and recoil in a center-of-charge displacement.
   Derive the coefficient multiplying the clock gradient without imposing it.
4. Take the weak-source limit at fixed mesh, refine at fixed physical
   radii and then shrink the radial baseline. Derive the clock prediction
   separately and compare its sign and coefficient to stage 3. A clock
   gradient alone is insufficient to infer a force.
5. Test universality across admissible probe shapes, orientations and
   inertias. Only claim Newtonian free fall on the class for which a common
   coefficient and errors tending to zero are proved.

All stages use analytical Lean proofs. No simulation, trajectory fitting,
external potential, imposed force, field projection or motion rule.
A calibrated weak test-body result would still leave mutual two-body
motion and relativistic gravity outside this claim.
