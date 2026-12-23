# Newtonian motion from the populated C19 substrate

## Current result

[FarMotion](Companion/FarMotion.lean) extends the point-source proof
through the first rebound. The mean acceleration between velocity
readings 1 and 3 has a positive inverse-square coefficient per squared
transverse amplitude. Doubling that amplitude changes the leading
response by a factor of four at identical initial excess charge.
A common nonzero coefficient fails for this preparation in the ordered
weak limit over every fixed window. Persistent-body free fall and the
sign on increasing windows remain open. See the
[measurement and limits](Companion/README.md). Earlier notes record
the questions as posed before each proof.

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
* C19Core `0bf8f898a7d44ce08b3eb03e52262fed489e6a40`.
  Use the v40.5 native variational dynamics and centered recurrence together
  with `LeanDirac.OccupiedMatterBackground` and
  `occupied_background_site_is_not_stationary`. Positive Ψ density is an
  action-derived occupied-background premise: it makes the chi=19 reference
  nonstationary without adding an external energy source or force. The
  scalar temporal recurrence remains a historical aligned-family control;
  localized disturbances must retain the C19 bonds and reciprocal chi response.

### Current occupied-background bridge

`LeanNewtonDerivation.OccupiedBackground` is now a required Stage-3 input.
`occupiedState_background` converts any existing native two-field state with
sitewise positive Ψ density into the shared C19Core contract. The existing
`LeanEinstein.Stage2.point_histories` family supplies that premise, so
`pointHistories_occupied` and `pointHistories_nonstationary` are proved without
replaying a lattice. The latter states the exact local result used here:

    deriv(canonicalUniformSitePotential rho, 19) > 0

for the density `rho` carried by each occupied site. This is a nonstationarity
statement, not yet a force or a Newton theorem. It must next be connected to
the actual chi component of the center-balance term. `OccupiedBalance` now
formalizes the exact residual decomposition and threshold equivalence, and
proves that positivity of the local contribution alone cannot close the sign
gate for arbitrary residuals. It does not yet identify that residual with the
full `Electron.Wave.balanceTerm`; that remains the first open bridge. If a selected electron
packet does not satisfy the positivity premise, change the prepared
background and re-prove the contract; do not modify the v40.5 action.

### New recurrence-to-margin bridge

`centered_scalar_norm_bounds` is now proved in `BackgroundCriterion.lean`. It is
an analytic, finite-horizon theorem for the exact centered recurrence, not a
simulation and not an externally imposed motion rule. Given an action-derived
acceleration bound `A`, initial coefficient bound `X`, initial displacement
bound `D`, and a nonnegative step `h`, it proves for every natural step `n`

    ||x(n+1) - x(n)|| <= D + n h^2 A
    ||x(n)|| <= X + n (D + n h^2 A).

The proof is by induction on the native recurrence and uses only the complex
triangle inequality and the stated acceleration bound. Consequently, the
coefficient norm `M` and per-step displacement `eps` required by
`two_site_scalar_positive_overlap_of_uniform_margin` can now be instantiated
from `A`, `X`, `D`, `h`, and a chosen finite horizon. This closes the
recurrence-propagation part of the margin certificate.

The local instantaneous action-bound obligation is now supplied by
`ActionBound.lean` below. The remaining open issue is temporal: proving that a
chosen evolving packet keeps its four coefficient norms below a finite `M` for
the required horizon. Until that temporal invariant and the material response
comparison are supplied, the overlap theorem remains conditional and no
Newtonian attraction or persistence claim is closed.

### Action-derived instantaneous force bound

`ActionBound.lean` now supplies the previously missing local algebraic piece for
the two-site scalar channel. `two_site_scalar_accA_formula` through
`two_site_scalar_accD_formula` expand all four surviving coordinates of the
full v40.5 action, including the local density term, exterior-area bond term,
flat sixth-power chi well, and direct C19 chi spring. The theorem
`two_site_scalar_action_acceleration_bound` proves finite norm bounds for all
four accelerations whenever the current coefficients satisfy
`||a||, ||b||, ||c||, ||d|| <= M`, with explicit functions
`twoSiteScalarPsiAccelerationBound M` and
`twoSiteScalarChiAccelerationBound M`.

This is an action-derived instantaneous bound, not a fitted force and not a
simulation. It advances the recurrence-to-margin bridge by providing the
candidate `A` once a temporal coefficient bound `M` is supplied. It does not
prove that `M` remains bounded along every future update, nor does it establish
localized electron motion, sustained attraction, or Newtonian universality.

### Finite-horizon temporal invariant

`TemporalBound.lean` closes the non-circular finite-horizon version of that
obligation. `two_site_scalar_temporal_norm_bound` assumes the exact four
centered recurrences, initial norm and displacement bounds, and the scalar
budget

    X + n (D + n h^2 A) <= M

for every `n` through the requested horizon. It then proves by induction that
all four evolving coefficients obey that same budget. At each induction step,
the force is bounded by `two_site_scalar_action_acceleration_bound` using the
current coefficient bounds; no force is inserted separately and no trajectory
is replayed.

This proves the invariant conditional on an explicit, checkable scalar budget
inequality. It does not assert that an arbitrary initial state satisfies that
inequality, and it does not yet compare the resulting material current to the
inverse-square clock gradient.
* LeanDarkMatterDerivation `7e39d6cb78cd8f28081eee98d1e8ddc877c4dcce`.
  Dent.Inference.zero_tail prevents borrowing the far coefficient from a
  finite-time local launch. Different initial data. No import.
* LeanLensingDerivation local base `284352eb7b57443b422104886e9e9c8839aa8028`.
  LightDeflection.Mobility.alternatives varies preparation with the window.
  The standalone library depends only on public inputs. The separate local
  companion uses the Lensing source closure described below.
  Neither a single-layer flux nor two separate existential histories supply a
  trajectory theorem.
* LeanMetricDerivation `baecb6ed73140d018e817291b609d29e85c48594`.
  The accepted optical-observer port supplies `LeanMetric.LocalTensor.opticalMetric`.
  Newton imports it through `LeanNewton.Observer.opticalReadout` in
  `LeanNewtonDerivation/ObserverBridge.lean`. This provider is readout-only,
  so it cannot be used as an effective force or as a substitute for the
  native coupled material equation.

## Status and precise scope

| Stage | Status | Lean result or missing link |
| --- | --- | --- |
| 1 | Proved on the aligned point family | `readout`, `measured_slope`, `sensitivity_pos` |
| 2 | Compact two-site release proved locally | `far_release` distinguishes temporal choices. The companion verifies a free pair, positive charge, and zero initial drift. `Weak.localized` proves nonnegative excess at every site and arbitrarily small leakage through layer three. Longer localization is open. |
| 3 | Initial response and a two-interval stress test proved locally | `Motion.release`, `Motion.measured`, `After.persistence`, `After.contrast`. Off-pair substrate clock and a signed center in a fixed lattice chart. `Weak.acceleration` reduces the weak second speed increase to one signed comparison. For n ≥ 2, `Weak.reversal` rules out a second inward increase in the nested weak regime. Material ranging remains open. |
| 4 | Pointwise weak diagonal limit proved | `adjacent_clock` and `transfer` are standalone. `Motion.motion_limit` covers release. `Far.rebound_limit` covers the first return. |
| 5 | Unrestricted universality fails for this release and return | `Motion.amplitude_test` and `Motion.phase_test` show preparation dependence. `Motion.normalized_limit` is a response ratio. `Far.amplitude_ratio` and `Far.no_common_positive` extend the test to the first rebound and fixed windows. Universality for persistent bodies remains open. |

The observer bridge is now compiled locally. It closes the dependency and
provenance question for optical measurements, not the material-motion gate.
`MaterialCurrent` now supplies the native directed bond observable, proves
exact bond antisymmetry, and proves zero current for equal-area (or real
multiple) endpoints. This is the local transport algebra needed before a
continuity proof. `Continuity` now proves, under an explicit local balance
assumption, total-charge conservation and the exact finite-lattice first-moment
increment from that antisymmetric current. It does not derive the balance
assumption from the action, so it is not yet a material-motion or Newton
theorem. `CenteredBalance` now derives the local balance law exactly for a C3
channel whose centered acceleration is decomposed into a phase-covariant local
term plus the directed C19 spatial term. It also reduces inward first-moment
motion to the sign of the current moment. The full nonlinear v40.5 area force
has not yet been proved to have that decomposition, so this is still a channel
bridge rather than a material-motion or Newton theorem. The next required
bridge is to derive the corresponding decomposition for the chosen native
material readout, then compare that readout with the electron `balanceTerm`.

The next required theorem after that is a non-circular comparison between the observer's
clock gradient and the full native center acceleration. `Electron.Wave.firstGravity`
already decomposes that acceleration into `pairTerm + balanceTerm`; the weak
far-field theorem `pairOutward` proves the extracted pair term is outward.
The remaining sign question is whether the complete `balanceTerm` overcomes
that term for an admissible coupled packet, or whether a counterexample proves
the proposed Newton gate fails for this preparation.

All named declarations are in the LeanNewton namespace. The Motion, After and Weak code lives in the local companion. For normalized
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

## GR-MOTION follow-up, preflight

Target the signed acceleration of the two-site charge center in the first
free interval after release. Fix the transverse amplitude, set drive to zero,
differentiate in source strength at zero and then take the far limit along
(0,n,−n). Test the limit for each individual diagonal link. A band average
cannot justify a pointwise derivative of the inverse-distance asymptotic.

* Reuse Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e and the exact Gravity
  and Core pins above. Use the rescaled integral, pointwise limit and
  exponential bound in C19GreenLimit together with c19_slice_kernel_swap.
  A transverse finite difference introduces one frequency factor. Bound
  that moment before taking the limit, then combine two transverse steps.
* Lensing local base 284352eb7b57443b422104886e9e9c8839aa8028 has unpublished
  LightDeflection.Matter.sourceSlope, dynamics, nearer and inwardRelease.
  The source and clock use the same populated history at h=1/19. The release
  changes two prior samples. Release.bandLimit is an average only. PushPhase
  and PushProduct rule out assuming a preparation-independent sign.
  Use these exact local proofs in a separate companion and pin the actual
  dependency closure before relying on it. Do not publish or change the
  provider checkout.
* Require an unforced freely evolving pair with zero initial drift, the
  source-free control, a positive weak response and the inverse-square limit.
  No fitted force, external motion, simulation, assumed geodesic or import
  from a different background. The signed center is in a fixed chart.
  A result at release would not settle persistence, binding, internal ranging
  or universality.


## Handoff

The standalone audit passed for all five modules. The local companion
compiled and passed the full declaration audit separately with
`LEAN_NUM_THREADS=1`. Only propext, Classical.choice and Quot.sound
appeared in the reported theorem dependencies. No Lensing source was
edited or republished. The verifier checks the same source fingerprint
before and after the consumer audit.

The [motion companion](Companion/README.md) records the preparation, exact
order of limits, counterexamples and reproduction boundary. In particular,
the far coefficient is for initial acceleration measured with a local
substrate clock in a geometric chart. This is not yet a time-extended
Newtonian trajectory.

Resume at stage 2 with the first independent post-release measurement.
Use the same two input layers and no retuning with time or distance.
Track the contribution from sites outside the initial pair as well as the
center. A change in the center can result from charge separating from the
core. Compare the next increment against the no-source control at the same
layer, retaining changing detector intervals. Inspect the existing Lensing
passage and transient results before proposing any new proof.

## Second interval design and preflight

Use the same GR-MOTION pins above and the local Motion companion. Discovery
found LightDeflection.Matter.bodyVelocity, shortCenter, followPair,
pairDressed, noOuter and the incident action update Dynamic.forced.
Passage.recordData controls derivatives of later currents but supplies
no positive sign. Mobility.matchedSmall varies a with the window. It
cannot establish a fixed-preparation trajectory. The public clock proofs
alone give no such trajectory either.

Compute the second velocity increment of exactly the same unpushed
pair, retaining the full reachable patch and the detector at (1,n,−n).
Account for the next detector interval separately. Require a positive
first reading, faster inward motion in the second interval, and comparison
with a no-source release. Exclude all time-dependent preparation changes,
holding, fitted forces, numerical trajectories and truncation of currents
at the original pair. The high-amplitude test studies exact polynomial
orders as an analytic diagnostic. A leading term dominated by the stiff
sixth-power well cannot demonstrate a stable weak probe or a long orbit.

## Sign check for the two-interval result

Use the same Newton working tree and Gravity, C19Core and Lensing pins above,
including Lensing closure e9830f7ba06afe416e68ed92707e9ecf02b140389ea1ce16ac8520ebb94b06f6.
Discovery for GR-MOTION found the local LightDeflection.Matter.counts and
shortCenter, both on exactly this Dressed pair. The public search supplies
no interchangeable fixed-preparation theorem. Mobility.alternatives has
different window quantifiers. Reuse After.signals and After.distance to
compare the transferred amount with the outer site's initial excess.
Check for a sign change on the same amplitude range as After.persistence.
A negative weight disallows interpreting the center as a positive mass
average. Keep all sites and the same history, without clipping, driving
or simulating. This tests the measurement, without assuming body motion.

### Large-amplitude control and its limitation

After.persistence proves a second speed increase at sufficiently large
transverse amplitude for each sufficiently weak positive source at each
fixed diagonal location. After.contrast bounds the no-source displacement.
After.balance and After.negative_outer expose a limitation in this same
regime. The outer excess crosses zero by layer two. No positive material
center or sustained body trajectory follows. The underlying signed-current
and initial weak-source results remain intact.

Keep GR-MOTION open. The weaker transverse release below meets the
necessary outer-site bound a² D ≤ 19 E and the stronger all-site sign
check. Its order of limits is small positive source first, then small
positive transverse amplitude. See [the companion](Companion/README.md)
for the derivation and audit command.

## GR-MOTION weak probe preflight

Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus its local companion,
Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, and Core
256162ba4119650411258c4776638458ad21a481 remain fixed. Lensing base
284352eb7b57443b422104886e9e9c8839aa8028 and the 448-module fingerprint
above are unchanged. Local and refreshed public discovery (24 and 21
checkouts) found no transferable third-layer positivity claim. The
DarkMatter compact comparison has different data. Mobility.alternatives
changes preparation with the window. ChargeLag alone leaves the shell open.
Reuse counts, shortCenter, matterStart, excessStep, chargeLag, offPair,
followPair, bodyVelocity and the Newton After.prepared, first_tick, alive,
balance and distance results. After.negative_outer rules out inferring
positive weights from the large-amplitude result.

Hold the prior axial offset fixed. Weaken the transverse chi amplitude a
at fixed small positive source, with zero drive. Require positive initial
charge, rest, two increasing inward velocities on the same substrate clock,
nonnegative sitewise excess, and confinement through layer three. Check
absolute leakage outside the initial pair, as well as exact support.
Factor a out of the third area and a squared out of flux before taking
a limit. Never clip signs, discard currents, choose a new chart, insert
a force or simulate. This concerns a finite signed-charge measurement in
diagonal lattice links. A material ruler and continuum free fall remain
separate from this test. See FRAMEWORK.md for the verified lock and laws.

For the same sign test, use the pinned Lensing Variation.orbitSmooth,
areaSmooth, lapSmooth, PushLaunch.bathMatter, BodyExtension.clockMatch,
Flyby.Modes.base, PushCount.uniqueStep and Carrier.total. The shell is
empty of excess at layer two. Show strict positivity of its leading
deposits at the homogeneous source reference, then transfer by continuity,
without assuming the acceleration sign. Enclose the analytic rotor values
using Mathlib's dyadic_interval (David Ledvinka) at the workspace pin.

## GR-MOTION symmetry and weak-source comparison

Use the same Newton, Gravity and Core pins above. The latest local and
public search for PairReflection found a compatible local source-free
control. At Lensing base 284352eb7b57443b422104886e9e9c8839aa8028,
importing PairReflection adds ten modules to the previously recorded 448,
giving closure b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0.
PairReflection.restZero uses twice the Newton position coordinate and
the same unpushed runBody. Transfer the zero drift to the reduced current
by continuity. Its driftSlope uses finite amplitude and a different patch
at layer two. Differentiate the reduced sums directly using smooth_stream.
Compare the first and second currents per unit source with both clock
values retained. No assumption about the sign, no simulation and no
exchange of the source and amplitude limits. A sign criterion alone does
not prove a second speed increase.

### Before evaluating the sign

`Weak.localized` proves the initial inward response and all-site
nonnegativity through layer three on the same free release, with
arbitrarily small total leakage. The neighboring shell gains a strictly
positive amount at layer three. Exact two-site confinement ends there.
Only the transverse component is weakened, keeping initial charge fixed.
`Weak.unforced_zero` removes the source-free drift exactly.
`Weak.source_limit` and `Weak.signed_test` leave a scalar sign question
for the second speed. Compare the first variations of the two projected
currents weighted by the opposite reference clock intervals, including
all shell bonds. A positive tilt proves a second increase and a negative
tilt rules one out in the nested weak regime. If it vanishes, inspect
higher orders. No value or sign of tilt is assumed in the localization
or reference results. GR-MOTION remains open.

## Sign of the second weak velocity

Preflight for GR-MOTION, Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus the local companion, the same Core and Gravity pins and the 458-module
Lensing closure above. The fresh 24 local and 21 public checkout search
found no matching signed comparison. The fixed-cut optical persistence,
large-amplitude After.persistence and variable-window choices do not
establish the weak two-site result. Reuse Weak.localized, source_limit,
zero_image, smooth_stream, reference_zero, PairReflection.supportMirror,
Flyby.Modes.reverseWhole, greenOrder, greenEquation, the C19 fundamental
solution and the existing rotor derivatives. Apply the reflection to
the third projected current, including neighboring sites. Bound the
reflected source differences with the discrete Green equation. Compare
the second speed with zero first, since a negative second speed already
settles the comparison with the positive first. Require the same source,
clock, reference, preparation and sign-valid weights. Start with positions
whose entire one-hop patch avoids the source. No simulated steps, field
changes, discarded flux or assumption of inward acceleration. This is
a finite charge-center result in a lattice chart, not continuum gravity.

### Separated release result

`Weak.negative_derivative` gives a strictly negative first variation of
the second reduced current. `Weak.tilt_negative` settles the clock-weighted
inequality. `Weak.reversal` applies it to the same localized free release
via the stronger direct current sign. At every fixed n ≥ 2 and sufficiently
weak positive source then transverse amplitude, the charge center starts
at rest, moves inward, then outward. The separation restriction excludes
the distinct pole contribution to the source derivative at n = 1.
See [the signed estimate](Companion/README.md#second-speed-for-the-separated-weak-release).
This rules out using this weak preparation as a witness of continued
inward acceleration. GR-MOTION remains open for material free fall.

## Net displacement after the weak reversal

GR-MOTION preflight. Reuse Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus local Companion, the Gravity and Core revisions above, and Lensing
284352eb7b57443b422104886e9e9c8839aa8028 with local closure
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0.
Local and public discovery included the public Lensing reversalCost at
5b8cdd4d2e08e40abe52500284c85fd284afae1c (optical aperture only).
Weak.reversal gives signs but no displacement comparison. After.persistence
uses large amplitudes. Flyby.Modes.weakPersistence uses a moving cut.
Use Weak.first_flux, inward_eq, oriented, budget, pair_total, After.distance,
Matter.sourceSlope, chargePair, bodyVelocity and PairReflection.restZero.
Compare the two signed fluxes with their common conserved denominator,
preserving the free history, positive clocks and localization at n >= 2.
Require a strict net sign or report the bound as inconclusive. No simulation,
selected bonds, frozen chi, altered update, summed unweighted speeds or
late-time inference from two steps. Examine cumulative current separately.
The observable is an excess-charge center in diagonal links. A material
ruler, long-time localization and continuum gravity remain separate.

Mechanism check on the same release and pins. Use radialLink, shortCenter,
first_flux, oriented, reflected_grad, hub_core, zero_image, weak_current and
stream_cont to compare the actual flow along the original link. Check both
the link and the total. A sign for one bond alone cannot settle the net.

### Net result and remaining question

For the same source and probe regime, Weak.link_turn proves reversal on
the initial bond with a return current more than 1.39 times the original.
Weak.overshoot proves the center crosses the starting point outward by
more than 1/20 of the first excursion with all currents included. This
excludes exact immediate cancellation and net inward displacement at
layer three. Weak.unforced_stationary proves the source-free center stays
fixed at every layer. Weak.cumulative gives the all-layer identity for
the sourced trial. See [the comparison](Companion/README.md#net-displacement-for-the-weak-release)
and [the action and hashes](FRAMEWORK.md).

GR-MOTION stays open. For this fixed preparation, the unresolved test
is whether the signed cumulative current ever recovers the deficit and
has a persistent trend while the weights remain nonnegative and localized.
No extrapolation from layer three or substitution of a different release.

## GR-MOTION beyond layer three

Discovery and design review. Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus local Companion, unchanged Core, Gravity and the same 458-source
Lensing digest and pins above. Checked 24 local and 21 public checkouts.
The public LeanDarkEnergyDerivation internal_region_current_zero at
5784648612342c54cf701dff215f066fd07ae6b1 cancels internal currents in an
unweighted regional total. A first moment has a signed jump on each bond.
The public LeanDarkMatterDerivation no_sustained_excess at
cc43698c1a45f531c026bae0b1bde43f482e2211 compares energies and clock
inference on a different launch. PairReflection.restZero removes the
source, and Flyby.Modes.weakPersistence changes the observable to a cut.
Neither decides the sourced charge center.

Use Weak.cumulative, overshoot, at_two, first_flux, After.distance,
Matter.bodyVelocity, flowArea, radialLink, the homogeneous pair algebra
of Companion.Scale and the full native update. Test exact recurrence
of the signed center and the long-window sign separately. At fixed weak
source, use the polynomial dependence on the one transverse preparation
parameter. A nonzero highest coefficient rules out an identity and
bounds the exceptional set of exact returns. Its sign alone cannot be
used as the sign at small amplitude. Compare all times on a single
release, retaining every bond and the common conserved load. No simulation,
changed force, resets, dropped shell, or exchange of weak and late limits.
A drift claim requires a persistent sign estimate, and material motion
additionally needs later localization and observer calibration. The
inward diagonal chart measures the signed center only.

### All-time recurrence result

[Drift.no_repeat](Companion/NoReturn.lean) rules out any exact return
of the signed center after initial rest for each sufficiently weak
positive source and every amplitude outside a countable exceptional
set. Drift.single_release selects an arbitrarily weak amplitude with
the layer-three overshoot and all the time comparisons simultaneously.
The exception set may depend on source and separation. The proof
does not certify an individually prescribed amplitude outside that set.

GR-MOTION remains open for long-term inward drift. The proof controls
the highest power of amplitude in each cumulative sum, which rules out
an identity. For a fixed weak nonzero launch the sign also involves the
lower powers. The next missing estimate is on their signed contribution
over long windows, including the shell. An increasing polynomial degree
is not an estimate of displacement over time. Do not use non-repetition
to infer a direction, material localization, or escape. See the
[proof outline](Companion/README.md#can-the-charge-center-repeat-exactly)
and [unchanged action and source hashes](FRAMEWORK.md).

### GR-MOTION signed displacement review

Discovery covered the 24 local and 21 public providers. Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the local Companion
provides cumulative, overshoot and Drift.no_repeat. Use Gravity
dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and C19Core
256162ba4119650411258c4776638458ad21a481 as pinned. Lensing
284352eb7b57443b422104886e9e9c8839aa8028 plus the 458-module closure
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0
supplies PairReflection.momentPair, price and squarePrice. Its freeWindow
uses zero source. Generalize the field pairing to this nonzero source.
DarkMatter 7e39d6cb78cd8f28081eee98d1e8ddc877c4dcce zero_tail concerns
a different clock. DarkEnergy 5784648612342c54cf701dff215f066fd07ae6b1
Regional.sustained allows the preparation to depend on the window.

Preflight. The requested conclusion needs a signed sum on one history
including every reached bond, beyond the layer-three crossing. Test the
reflected area fields against the exact overshoot, retaining both signs.
No forced drift, shell truncation, replacement of the release between
readings, simulation or change to [v40.5](FRAMEWORK.md). A necessary
bound alone cannot certify the later sign. This is a discrete signed
excess-center diagnostic. A material trajectory needs continuing positive
localized excess and internal clock/ruler calibration before a continuum
interpretation.

Result. [MirrorWindow](Companion/MirrorWindow.lean) proves the exact
signed test on the sourced evolution and a minimum field product for
a return. [WeakHistory](Companion/WeakHistory.lean) derives the normalized
weak response and transfers each nonzero leading sign simultaneously
through any fixed finite horizon. See [definitions and scope](Companion/README.md#what-would-erase-the-outward-overshoot).
The threshold can depend on the horizon. GR-MOTION remains open.

The first inequality identified at this point was Drift.fourth_test.
See the fourth reading below for the new result. For a strictly
signed weak result bound unitFlow n s 0 3 + base n s + inward n s 0.
Use the full second-neighbor response of the reduced fields, including
bonds touching the first shell. A zero leading comparison requires the
next order. Even a fourth-layer sign would still require a separate
estimate on later signed partial sums for a fixed release to decide
persistent drift. No simulations or edits to either governing equation.

### GR-MOTION fourth-layer sign preflight

Reuse the exact Newton, C19Core, Gravity and Lensing revisions and local
closure recorded in the signed displacement review above. Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e plus local Drift.fourth_test,
same_window, net_bound and GreenBudget.budget cover the readout and earlier
opposing impulses. Local Lensing Flyby.Modes.fullHalf is a different launch.
Public Dent.Late.weak_step at cc43698c1a45f531c026bae0b1bde43f482e2211
uses a plane triple, incompatible with the released spatial pair.
The estimate sought here was the signed source derivative of the fourth full
current. Differentiate the exact reduced expression and use spatial
reflection and the harmonic kernel off the source. Keep all bonds at the
boundary, no simulation, no imposed bias and no change to v40.5. A sign
for this finite reading alone concerns the excess center, without a
claim of permanent motion, clock calibration or late localization.

### Fourth reading and remaining formal boundary

The signed interval calculation and kernel proof give inward motion for
n at least 3. The first inward displacement is more than doubled when
measured from release to layer four. This is a weak-source,
weak-amplitude conclusion. The probe is identical throughout the four
readings. See [calculation and limits](Companion/README.md#fourth-reading-on-the-same-weak-release).

[Fourth](Companion/Fourth.lean) derives the full bond derivative, its
sum and the transfer to a finite release. [FourthTable](Companion/FourthTable.lean)
checks the 55 reflected rows using greenOrder. The original integer comparisons are
proved by the KernelClosure chain below. The [integer interval calculation](Companion/fourth_coefficients.py)
is the independent arithmetic witness, outside Lean. Keep n = 2
separate because its second ring meets the source. No inference of
sustained acceleration or a long-time mean is justified by this reading.

### Kernel enclosure preflight

For GR-MOTION, use Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus the local Companion and the unchanged Lensing closure and Gravity
and C19Core pins in the signed displacement review. Discovery checked
24 local and 21 public sources. Lensing 284352eb7b57443b422104886e9e9c8839aa8028
weakPersistence and noBias concern other launches. DarkMatter public
cc43698c1a45f531c026bae0b1bde43f482e2211 compact_comparison measures
a clock contrast on a window-dependent history. Neither decides the
fixed weak pair's drift. Reuse layer_derivative, oriented, pair_total,
reflected_grad, sector_eq and greenOrder to derive both native column
bounds. Check mirrored support and integer neighbor weights before
using outward-rounded real intervals. No simulated histories, supplied
coefficient signs, assumed current, new axiom, or changed v40.5 force.
Require an unconditional application of Certificate.reading before
reporting formal closure. Test later net drift separately on one
release. The observable is the signed excess in the lattice chart,
without inference of a continuum acceleration or calibrated clock.

### Current GR-MOTION proof status

1. Closed in Lean. Certificate.second_bound proves Encloses.second for
   every n at least 2. The fixed lo3 column, C19 weights and field inputs
   are unchanged. Certificate.first_mean proves an inward layer mean
   over 0 through 3 and a strictly outward endpoint at 3 on the same
   localized release. The overshoot lies strictly between 5% and 80%
   of the first excursion. This mean is not a net inward displacement.
2. Closed in Lean. Cert.both_bounds establishes both Encloses fields. Cert.fields
   encloses each reflected pair of native field derivatives, Cert.estimate
   recovers the total current, and Cert.third_bound compares it with the
   unchanged lo4 table when all 55 integer tests return true. Cert.exact_bath
   proves the clock cancellation at the source even when the outer
   spring reaches it at n = 3. Cert.transfer and Cert.window connect the
   cached comparison to the fourth endpoint and five-position mean.
   [KernelClosure](Companion/KernelClosure.lean) proves
   `LeanNewton.Weak.Drift.Certificate.Cert.checkAll = true` in the kernel.
   The 126 positions and their neighbor sums are shared. The central row,
   four outer rows and 13 subsequent groups cover all 55 entries.
   Both executable Lean checks remain separate diagnostics.
3. [Persistent](Companion/Persistent.lean) gives an inward clock-weighted
   mean through layer four. [Balance](Companion/Balance.lean) rules out
   exact cancellation of the signed positions on every finite set
   containing a moving layer, outside a countable exceptional set of
   amplitudes. A sufficiently large later outward swing can still change
   the sign without ever hitting zero.
4. The long-time sign needs control of later accumulated signed current
   on one preparation. Non-repetition and the four-layer comparison
   cannot decide this. A material interpretation past layer three also
   requires renewed localization and nonnegative excess checks.

### Signed fourth coefficient review

Discovery for GR-MOTION checked 24 local projects and 21 refreshed public
sources. Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the working
Companion supplies third_formula, jets_track, second_seed, remove_bath,
extra3_off and checked_sites. The local Lensing base remains
284352eb7b57443b422104886e9e9c8839aa8028 with the recorded provider digest.
The public Lensing revision 5b8cdd4d2e08e40abe52500284c85fd284afae1c
does not replace that dependency. CorePassage.locked requires zero
crossing phase current. Aperture.noBias requires a different symmetry
or zero source. Neither supplies the requested signed inequality.
Keep the existing Gravity and Core pins above. Use the same weak
history and the exact v40.5 equations in FRAMEWORK.md.

Finish line for this estimate is an unconditional application of reading.
Pair the reflected slopes before interval arithmetic and retain a separate
coefficient for each Green difference. Only prove an inward fourth reading
if all 55 lower endpoints follow from the actual differentiated fields.
No sampled evolution, fitted current, external numerical assertion or
nonstandard axiom. The sign concerns the full excess center in lattice
coordinates and by itself cannot settle sustained material acceleration.

### Clock weighting of the first overshoot

GR-MOTION preflight repeated for the same Newton, Lensing, Gravity
and Core revisions above, including local and refreshed public discovery.
Use first_mean, clock_pair, first_tick, clock3, advance_cut, hit_bounds
and smooth_reduced. LightDeflection.reversalCost concerns an optical
aperture. A witness chosen after a window cannot establish drift for
the fixed probe. The remaining question here is whether the clock at
the off-pair detector weights the outward overshoot heavily enough to
reverse the signed mean through layer three. Require the actual third
clock on the same launch, including the direct spring. No interpolation,
equal-tick assumption, simulation or inference of a long-time limit.

Drift.Certificate.measured_bias in Companion/ClockBias.lean passes
without the fourth-layer premise. The third interval lasts less than
1.02 times the second in this regime. Weighting the two moving endpoints
by the actual detector ticks gives an inward offset exceeding 9% of D,
with the final endpoint outward. This establishes a finite average only.

### Kernel closure and persistence review

GR-MOTION discovery refreshed for 24 local and 21 public projects.
Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the working
Companion supplies Cert.calculate_eq, Cert.window, cumulative,
measured_bias and Drift.no_repeat. Use the unchanged Lensing working
tree, Gravity and Core revisions recorded above. Public DarkMatter
cc43698c1a45f531c026bae0b1bde43f482e2211 compact_comparison chooses
a different source for each window. Lensing reversalCost is optical.
Neither answers the fixed probe question.

Require kernel verification of the original 55 comparisons before
removing the premise of Cert.window. Use staged exact evaluation,
standard Lean axioms only, no sampled trajectory, native_decide,
altered interval or discarded site. Distinguish an inward finite
mean from a permanent one and keep the same history for later sums.

### GR-MOTION fixed-release sign preflight

Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus working Companion,
Lensing 284352eb7b57443b422104886e9e9c8839aa8028 with verified 458-module
closure b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0,
Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and
Core 256162ba4119650411258c4776638458ad21a481. Discovery covered
24 local and 21 public projects. Public Lensing
5b8cdd4d2e08e40abe52500284c85fd284afae1c reversalCost is optical.
Mobility.matchedSmall and DarkMatter cc43698c1a45f531c026bae0b1bde43f482e2211
compact_comparison allow horizon-dependent preparation. Neither gives
persistence for a fixed release.

Reuse fourth_bias, measured_bias, factor_center, live_state, sum_derivative
and window. Test the running signed center relative to release from the
first moving endpoint, with the same off-pair material clock. Require
a single fixed positive amplitude and source for all prefixes. Keep the
unmodified synchronous v40.5 equations and hashes in FRAMEWORK.md.
Use analytic limits and compactness on a band bounded away from zero.
Exclude simulations, assumed equal ticks, retuning down to zero,
and any inference from noncancellation alone. The center uses all
causal sites in the inward chart. No claim of later localization,
operational ruler calibration or continuum acceleration.

**Status.** The sign remains open beyond four in Lean. See
[the derivation](Companion/README.md#persistence-of-the-clock-weighted-mean).
score_test, fixed_release_iff, start_band, prefix_sign,
stencil_exact, window_signs and fixed_probe_barrier are in the Drift
namespace. The barrier theorem uses the very same witness from same_probe.
Failure needs a clock-weighted RMS outward setback from layer four greater
than 2 D. The independent derivative calculation favors the 9% margin
through layer eight at n >= 7. It is outside the kernel.

**Remaining implication.** Bound the negative part of the native integrated
interference uniformly for a fixed positive release or exhibit a negative
clock-weighted prefix. A sufficient estimate is the lossSq bound in
fixed_probe_barrier at r = 0. The exact alternative is score_test.
Certifying later finite columns alone does not discharge either uniform
obligation. Preserve the chart, material clock and full causal support.

### GR-MOTION larger support preflight

Discovery refreshed across 24 local and 21 public providers. Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e with working Companion,
Lensing 284352eb7b57443b422104886e9e9c8839aa8028 with 458-source digest
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0.
Core and Gravity remain pinned as in FRAMEWORK.md and the preceding review.
Public Lensing 5b8cdd4d2e08e40abe52500284c85fd284afae1c reversalCost
uses optical signals. DarkMatter cc43698c1a45f531c026bae0b1bde43f482e2211
compact_comparison changes the history with the horizon.

Use native_sum, directed_sum, jets_track, off_uv, step, window_signs,
fourth_bias and the live clock. The old J.ok witness sums only 55
representatives. Generalize the witness, exterior clock and signed
stencil to transparent variable radius before testing the new layer.
Require every reflected pair, both endpoints and a single release.
No native_decide, sampled histories, equation changes or extrapolation
of positivity. Arithmetic outside the kernel cannot promote a layer.
The signed center is an external chart diagnostic weighted by an internal
clock. Later localization and a continuum law are separate questions.

**Status.** The variable-support argument compiles through
LeanNewton.Weak.Drift.Certificate.Cert.bias_through. See
[the proof and its premises](Companion/README.md#signed-response-on-larger-shells).
For a horizon N + 2 require 3 <= n and N < n. No clock premise or
real-valued force estimate is left to supply for these finite tests.
The kernel still requires checkCols j = true for 3 <= j <= N.
Start with j = 3, using all 148 columns. Keep executable checks separate
from theorem dependencies. The independent symbolic test also clears the
stronger twice-D endpoint comparison through layer eight at n >= 7.
This does not bound all late terms on a single unbounded history.

The Lean interpreter passed the 148 radius-three integer comparisons
using the explicit cache. CheckFifth.lean reproduces this diagnostic.
The owner and companion environment audits passed, including all 113
companion modules. Only propext, Classical.choice and Quot.sound appear
in the new endpoint and bias_through theorem reports.

Direct reduction of checkCols 3 with decide +kernel failed at both
4200 MB and 8300 MB (excessive memory consumption). The earlier
function-cache timing run was stopped with owner approval after the
explicit cache passed. Retain the latter. For a kernel certificate,
reuse Finite.tick_eq and Finite.lapProof to share the radius-two
subexpressions of the radius-three calculation. Prove the final
dot products in small groups as in KernelColumns.lean. Merely
splitting the Boolean over a freshly evaluated full table will
recompute the shared work at each group. Do not replace the proof
with the interpreter's output.

The first staged kernel replay now passes. FifthReplay reuses the
Finite.tick_eq, stageProof, middleProof and lapProof machinery.
Finite.fifth_home certifies one local area with its home input,
not a full column. The unconditional live_fifth_area result lifts its
value back to the actual layer-five field for n >= 4. Next share the
fourth-layer packs per input and the source-independent neighbor values
across all columns, then certify their signed contractions in batches.
The sign of the full center beyond four remains open in the kernel.

Final owner and companion audits pass with all 116 companion modules.
The Lensing closure fingerprint and both v40.5 hashes are unchanged.

### Kernel batches for endpoints 5 through 8

Preflight for GR-MOTION. Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus the local Companion sources. Reuse Finite.tick_eq, middle_proj,
finish_proj, netTable_eq, score_from_check and bias_through. Fifth_home
only covers one cell. The earlier reversal and failed monotonicity still
apply. Lensing 284352eb7b57443b422104886e9e9c8839aa8028 with frozen closure
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0,
Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Core
256162ba4119650411258c4776638458ad21a481 unchanged. Public Lensing
5b8cdd4d2e08e40abe52500284c85fd284afae1c reversalCost concerns optical
response. Its matchedSmall and public DarkMatter
cc43698c1a45f531c026bae0b1bde43f482e2211 compact_comparison cannot
supply these signs by changing the release with the observation horizon.

Require complete kernel coverage of checkCols 3..6, then use bias_through
on a single weak release. Use shared projected interval calculations and
small certificates. No simulation, native oracle, axiom, new force,
normalization or loss of the surrounding response. Same v40.5 as
FRAMEWORK.md. The signed center in lattice coordinates and its clock
mean are finite-window diagnostics. This does not test late localization,
continuous acceleration, an observer's distance law or infinite time.

Kernel result. Cert.checks3 in Through5 certifies
all 148 columns in seven modules, using 24-state pieces in the densest
columns. Cert.bias_layer5 closes the same-release signed displacement
and material-clock mean through five for n >= 4. This supersedes the
earlier four-layer status. BatchSitesNext proves geometry through eight.
The layer-six weights and first 12 rows are in BatchWeights4 and Batch4A.
Additional verified parts are staged individually. The remaining required
full tests are checkCols 4, 5 and 6, followed by bias_through at N = 6.
The same n >= 7 and the same weak release must cover the full window.

Verification. Both owner and companion audits passed, with all 140
companion modules included. The kernel reports only propext,
Classical.choice and Quot.sound for checks3 and bias_layer5. Public
discovery and the 458-module local provider fingerprint are unchanged.
No v40.5 edits or simulations. Stage later rows under
.lake/next-kernel/checked/ProofParts and read .lake/next-kernel/progress.log
for completed intervals. The first 12 radius-four rows belong to Batch4A.
The next-batch runner checks imports, rejects missing ranges at assembly
and uses separate kernel jobs before promoting pending results to the
checked directory. Each new horizon must pass its own claim audit.

### December 20 resume and preflight

Same Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e working tree,
same dependency pins and v40.5 hashes as above, provider closure rechecked.
Public refresh found no replacement for this signed center comparison.
Reuse Cert.bias_through, checks3, checks4, bias_layer6 and the checked
radius-five weights. The reversal counterexample remains binding. Lensing
reversalCost measures a different response and DarkMatter compact_comparison
changes the preparation with the horizon. Use the original two complex
fields, the same projected interval proofs and the same probe's material
clock. Require complete coverage before each new bias theorem. No
simulation, external arithmetic oracle, changed release within a window,
or inference of a continuum acceleration or persistent localization.
Layer six has a kernel theorem. Layer seven had 156 of 568 complete
columns at interruption. Finish five and six as radii for layers seven
and eight, respectively, and check all proof declarations for each.

Robustness subgoal at the same pins. Combine fourth_bias, measured_bias,
endpoint, window_signs and propagate via finite intersections. Test whether
the finite inequalities hold for every sufficiently weak positive probe
at fixed sufficiently small positive source. start_band only reaches four.
The aligned periodic force at Lorentz cac88cf1bc98873871b50d9416b58c112087788f
is not this nonaligned release. Do not generalize the separate countable
noncancellation choice, late localization, or the limit in time.

### Verified endpoint six and weak-amplitude interval

All 313 radius-four signs are kernel checked. Cert.checks4 and
Cert.bias_layer6 are in ProofParts/Through6.lean with all batch sources
retained outside the build cache. Cert.robust_through and Cert.robust_six
in Companion/BandBias.lean establish the displacement and clock bounds
for every positive amplitude below a source-dependent positive cutoff.
This does not extend the all-subset noncancellation statement to every
amplitude. It does not establish late localization or monotone motion.
The five owner modules and 168 companion and proof-part modules passed
the declaration audits with only the standard foundations. The source
copies for the sixth endpoint match the staged kernel inputs byte for byte.

Remaining work is full radius-five and radius-six coverage. At the
December 20 restart, the previous job had stopped after [0,156) at
radius five. The interrupted interval [156,162) passed on retry. Check
.lake/next-kernel/progress.log for subsequent completed intervals.
Run next_batches.py with the command in Companion/README.md. Preserve
the checked sources and audit the complete newly assembled imports
before promoting another horizon. Each new signs theorem can also be
used with robust_through on the corresponding separation range.

### GR-MOTION verification acceleration, December 20

The target is the same ordered checkCols 5 and 6 on the v40.5 motion
history in FRAMEWORK.md. The working tree at Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e already has Finite.cell_step,
dot_skip, row_done, finish_rows, boundedTerm, Cert.score_from_check,
bias_through and the layer-six endpoint. Keep these and the original
kernel route. The locked local Lensing closure at
284352eb7b57443b422104886e9e9c8839aa8028 has 458 modules with digest
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0.
Local Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Core
256162ba4119650411258c4776638458ad21a481 stay fixed. Public Lensing
5b8cdd4d2e08e40abe52500284c85fd284afae1c has an optical reversal
comparison, and DarkEnergy 5784648612342c54cf701dff215f066fd07ae6b1
has a different moving budget. Neither proves these interval identities.
Reversal at layer three rules out substituting monotone drift.

Preflight. Prove invariance of each rounded coefficient under the two
probe-axis reflections. Trace required terms backward, skipping only
certified zeros. Retain all original columns through finish_rows, check
imports and exact arithmetic in Lean, compare with original batches,
and keep assembly and audit mandatory. No native decision axiom,
simulation, dropped support, or changed amplitude or separation.
A faster batch does not certify a new endpoint.

The new BatchMirror and BatchTrace proofs compiled with warnings as
errors. The owner and extended companion declaration audits passed.
The latter checked 175 modules, including the shared table and two
benchmark slices. See Companion/README.md for times and assumptions.
The local discovery refresh found no removed declarations. Both layer
endpoints still need complete ordered coverage, assembly and audit.
A running Python process keeps the version loaded at startup. The
through-eight controller loads a fresh driver at each new radius.

### Three GR-MOTION questions on a common release, 2026-12-20

Preflight and reuse. Same action and hashes in FRAMEWORK.md. Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e plus working proofs, local
Lensing 284352eb7b57443b422104886e9e9c8839aa8028 (458-module closure
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0),
Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Core
256162ba4119650411258c4776638458ad21a481. Public refresh found no
replacement. Dirac 04b9938dda7065be2b9e0ffd15b97c935337649e treats the
linearized free sector. Public Lensing 5b8cdd4d2e08e40abe52500284c85fd284afae1c
uses different optical readouts. Neither transfers to this signed material
center. Reversal and phase_test forbid monotonicity or a universal fall law.

1. Use bodyConserved, fullMoment, running, and elapsed_pos to separate
   the inward transfer within the pair from signed exterior moments
   for every clock window. Test the missing uniform estimate on one
   launch. fixed_probe_barrier already gives a sufficient loss bound.
2. Generalize localized using excessStep, live_state, split_flow,
   state_cont and finite intersections. Bound absolute leakage over
   the entire support and keep both sites positive. The window may
   affect the amplitude threshold. Do not assume exterior positivity.
3. Use first_flux, distance, clock_pair, measured, motion_limit and
   robust_six to transfer the derivative prediction to small nonzero
   sources with control uniform in transverse amplitude. Retain the
   order of limits and the lattice chart. Tie all results to the same
   weak release before drawing conclusions.

Require compiled applications and declaration audits. No simulation,
amplitude retuning within a history, external clock or substituted forces.
Do not infer all-time persistence from a finite intersection, a moving
localized body from a signed centroid, or a physical ruler from link count.

### GR-MOTION results and remaining implication

The owner proof is in Companion/JointRelease.lean. The construction in
joint_through works for any certified prefix. common_six specializes it
with checks3 and checks4. persistent_release uses no_balance to exclude
all exceptional amplitudes simultaneously within the common interval.
The first six layers are the only motion prefix certified here.

* PairBudget proves the charge-center identity at all times, with no
  dropped sites. In diagonal links the inner site's arm is one, the
  outer site's arm is zero. Other sites keep their signed arms. The
  off-pair chi clock is evaluated on the disturbed history. Running
  means are offsets from launch, weighted from layer two onward.
  first_transfer locates the first inward change on the pair with zero
  exterior excess. late_reversal_cost and reversal_episode bound the loss required for
  any later mean to become nonpositive. Exact nonreturn for selected
  releases does not specify the side of the launch position.
* Concentration proves absolute exterior excess plus its absolute
  first moment below any given positive fraction of initial total
  excess, and positive excess on the original two sites, over any
  chosen finite window. The same weak amplitude works throughout
  that window. Sitewise nonnegativity everywhere is proved through
  layer three only. No assertion of a rigid translated body follows.
* FiniteFall converts motion_limit to an error bound on the normalized
  first acceleration for nonzero source strengths and probe amplitudes.
  Fix tolerance, take n large, then s small depending on n. No single
  fixed positive source is known to work over all distances. Amplitude
  dependence and phase controls still preclude universal free fall.

The missing sign proof is to bound the signed exterior clock moment
relative to cumulative inner gain uniformly in time for one fixed
release, or exhibit a violating prefix. The absolute leakage bound
alone cannot do this. It bounds leakage relative to total excess,
while the initial displacement also tends to zero with amplitude.
Later verified columns can extend the finite prefix but cannot by
themselves answer the infinite-time question. No continuum force,
material distance calibration or two-body law has been established.

Verification on December 20. Lean 4.36.0 compiled all four new modules
with warnings as errors using existing provider objects. The two compiled
declaration audits passed for five library modules and all 174 companion
and proof-part modules. All named new results use only standard foundations.
The 458-module provider fingerprint was unchanged. Workspace discovery
refreshed 24 local projects. Impact checks for common_six, persistent_release,
confined_window, finite_inverse_square, late_reversal_cost and reversal_episode
found references only inside this project. This was an incremental check.
It does not certify the separately running layer-seven or layer-eight jobs.

### GR-MOTION cycle sign preflight, December 20

Goal. Compare consecutive strict local maxima of the signed inward center
after release on one unforced history. Require a first rebound, an induction
rule covering arbitrary peak spacings, and a separate test of whether its
hypothesis follows from the dynamics. Reject choosing layers by the sign
of the net gain, imposing a period, resetting the probe, or treating the
clock-weighted mean as peak motion. No simulations. No change to
FRAMEWORK.md, its hashes, action, or synchronous update. Cube data remain
Psi and chi. The material clock and signed chart center are distinct
observables. No physical ranging or continuum force claim is in scope.

Discovery used Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e with the
working JointRelease proofs. Reuse common_six, prepared, no_repeat,
window, full_current, Confined, track_split and bodyConserved. The local
Lensing provider is 284352eb7b57443b422104886e9e9c8839aa8028 with the
458-module fingerprint above. Core 256162ba4119650411258c4776638458ad21a481
and Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d are unchanged.
Public DarkMatter cc43698c1a45f531c026bae0b1bde43f482e2211 inward_bounds
is one finite ring. Dirac 04b9938dda7065be2b9e0ffd15b97c935337649e
modified energy treats a linear uniform mode. Neither supplies the sign
on this nonlinear growing support. The reversal at three excludes a
stepwise monotone center. A positive mean and no exact repeats alone
cannot establish monotone maxima. Test a running deficit computed solely
from the full native reflected current, with no feedback into the fields.

Field-level continuation test for the same preflight. Reuse Lensing
PairReflection.splitPlus, splitLeft, symmetric, price, squarePrice,
costPos, driftSquare, momentPair, Matter.momentStep and fullMoment with
the same provider and closed footprint. Compare the actual next area
from forced with any common complex multiple of the prior area on
the larger support. The multiplier is a comparison in an inequality,
never a change to the state. Check the sign independently of the peak
test. An unsigned sufficient bound may fail even when the next current
points inward. The limit on fixed-site concentration uses bodyConserved
and track_split. It must not be treated as a bound on a translating pair.

### GR-MOTION cycle verdict

1. Proved on the original weak family. Cycles.cycle_release chooses
   one arbitrarily weak amplitude in the joint interval without equal
   readings after initial rest. The first reversal is repaid by more
   than 150% at the next step. Either positions increase strictly from
   layer three onward or the first subsequent peak exceeds twice the
   initial inward displacement relative to launch. This makes no
   assumption that the oscillation repeats.
2. Proved for arbitrary durations. Cycles.record and Cycles.criterion
   implement the induction with a current deficit. For this no-repeat
   history, strict progress at every consecutive maximum is equivalent
   to continuation of any partial inward rebound until recovery. A
   failure gives a lower adjacent peak and an incomplete rebound followed
   by outward current. The clock mean does not decide this. The analytic
   control in CycleControl rules out inferring the result from all later
   2D endpoint bounds and positive equal-weight means alone.
3. Open for the actual fields. At a positive current smaller than the
   remaining deficit, show that the next current cannot be negative, or
   produce the first violation on a weak release. Cycles.continuation_bound
   and Cycles.protected_advances provide a sufficient C19 field estimate
   in Companion/README.md. The signed condition may hold even if the
   absolute bound fails. No further fixed number of endpoint checks
   is an all-cycle proof.
4. Capacity check. Cycles.confined_gains_vanish rules out indefinitely
   repeating a gain bounded below by a positive constant under uniform
   confinement to the original sites. It permits decreasing positive
   gains. Neither permanent confinement nor a body moving between sites
   follows from the finite localization theorem.

Incremental verification. All six new cycle modules compiled with warnings
as errors under Lean 4.36.0. Both audits passed across five library and
180 companion and proof-part modules. Every named cycle report uses only
the standard foundations. The Lensing fingerprint was unchanged. Discovery
refreshed 24 local projects and 21 public checkouts. Impact queries for
cycle_release, criterion, protected_advances, confined_gains_vanish and
signs_do_not_suffice reported no downstream consumers. No simulation,
new equation, additional physical assumption or layer-seven/eight result
was used in the unconditional first-rebound conclusion.

### GR-MOTION actual partial rebound sign preflight, December 20

Aim to derive the continued-current condition for the original joint release
or find a native violation. The earlier endpoint test, even through every
layer, does not compare peaks. Use the unchanged framework and hashes in
FRAMEWORK.md. Keep the native pair, exact centered dynamics, all growing
support and the internal observer clock. Compare signed chart positions
at turns, without a physical ruler or a continuum claim. No driving,
restarts, simulations, imposed period, or supplied signs in a closure claim.
Use a comparison of signed source derivatives to search for a finite
obstruction and transfer strict signs to the full nonlinear release. A
directional test of a linear form alone cannot stand in for its physical
Green weights. Also check whether a norm bound can control the current.

Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus current Cycles,
Lensing 284352eb7b57443b422104886e9e9c8839aa8028 and the 458-module
digest above, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Core
256162ba4119650411258c4776638458ad21a481. Reuse cycle_release, common_six,
criterion, trace_of_joint, record, window, factor_center, sum_derivative,
weak_zero, zero_load_pos and per_source. Public discovery found no matching
cycle theorem. Public Lensing 5b8cdd4d2e08e40abe52500284c85fd284afae1c
uses different optical controls. DarkEnergy 5784648612342c54cf701dff215f066fd07ae6b1
bond antisymmetry gives conservation, not a sign. Finite mobility or a
fixed two-site assumption cannot be transferred to arbitrary growing support.

### GR-MOTION signed comparison and adverse columns

Same Newton, Lensing and Core pins and equations as the actual partial
rebound preflight. Reuse Newton Weak.budget, gap_pos, Certificate.loc_step,
loc_zero, Cert.enclose_rate, basis_origin, C.ok.add via C.ok bounds,
BatchMirror.coeff_mirror and the BatchChunks.boundedTerm generator.
A column sign for netCol is insufficient for the change between two
noninitial layers. Check the single contraction for the fifth reading.
For a later two-step comparison the outward coefficients may live on
the first C19 neighborhood. Bound their joint effect by the existing
26 G absolute Green budget. No new dynamics, affine Green assumption or
unsigned current surrogate. A conditional reduction is not a certification
of its input signs.

### GR-MOTION peak comparison results, December 20

* **Proved** in Companion/PeakOrder.lean. For the live history, a premature
  reversal occurs exactly when an inward step ends at a strict local
  maximum below an earlier reading. Strict comparisons of two exact
  source derivatives transfer to the nonlinear launch for small positive
  s followed by small positive a. One derivative witness with three
  strict inequalities would therefore refute universal continuation for
  weak releases. There is no such witness in these results.
* **Proved** in Companion/ClimbCheck through ClimbRows and PeakRelease.
  The layer 4 to 5 increment is strictly inward for n > 3 and sufficiently
  small positive s, then a. All 148 coefficients were checked using 50
  independent representatives and proven reflections. Cycles.narrowed_release
  uses the original joint family and the same amplitude throughout.
  Its first possible lower peak is at 7, confirmed by 8. The existing
  logical control fails the newly proved 4 to 5 inequality.
* **Proved implication** in PeakBudget and Cycles.clear_seven. A
  weighted bound on adverse columns and central dominance suffice for
  X(7) > X(5), excluding that first possible failure. The comparison uses
  the true Green budget, not the sum of nominal C19 weights.
  **Outside the kernel**, python -B Companion/peak_coefficients.py passed
  the two input tests for 568 columns. Seven are adverse. The home lower
  bound minus the worst allowed cost is greater than 93.59 in derivative
  coefficient units. This comparison is distinct from the existing
  radius-five cumulative proof jobs, which do not establish these inputs.
* **Still open** for a fixed positive launch over unbounded time. Neither
  finite comparison nor pointwise continuity in amplitude supplies the
  necessary uniform sign. No conclusion of sustained gravity, material
  localization forever or continuum force follows. The quantity tested
  is the native signed excess center on all reachable sites in the
  diagonal chart. No simulation or framework modification was used.

Incremental verification with Lean 4.36.0 and warnings as errors passed
the ten new modules. One combined column check exceeded memory. Five
separate checked batches and a full-support assembly succeeded. Both
declaration audits passed, including 190 companion and proof-part
modules. The 458-file Lensing fingerprint remained unchanged. Refreshed
local discovery across 24 checkouts and checked seven declaration impacts.

### GR-MOTION 5-to-7 certificate preflight, December 20

Finish line is the strict comparison X(5) < X(7) for the joint weak
history and the consequent exclusion of a lower peak at seven. Apply
PeakBudget.two_step and Cycles.clear_seven only after the lower bounds
and the strict home bound are kernel checked for the complete support.
Reuse BatchTrace.tracedTerm, Finite.coeff_mirror, net_add, turn_wt,
loc_step, budget, and the existing source-response interval proof terms.
The launch-based endpoint inequality passes is insufficient. Recheck
selected proof terms, never infer an inequality from a printed result.
No simulations, equations changes, unchecked numerics or native_decide.
The actual pair, internal clock, expanding support and signed position
chart are unchanged. No continuum, permanent acceleration or localization
claim. The trace control in CycleControl and the optical counterexamples
in CoreFit do not decide this material comparison.

The providers remain Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
with the local peak results, Lensing 284352eb7b57443b422104886e9e9c8839aa8028
with the 458-module fingerprint above, Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d
and Core 256162ba4119650411258c4776638458ad21a481. Same FRAMEWORK.md
equations and hashes. Public DarkEnergy 5784648612342c54cf701dff215f066fd07ae6b1
conserves phase charge but cannot order two charge centers. The exact
missing comparison is the sum of the k=4 and k=5 contractions.

### GR-MOTION symbolic drift preflight, December 20

Use FRAMEWORK.md v40.5 equations and hashes unchanged. Compare one fixed
release in the lattice inward chart, including signed exterior charge,
with its own off-pair clock. Separate average position, motion and change
of velocity. Seek a bounded correction to the live current whose
one-step inequality controls arbitrary windows. Prove both directions,
test confinement and the actual weak-release quantifiers. Do not infer
the sign from transient peaks, perform layer checks, change the source
or assume a continuum ruler, periodic driving or a fixed background.

Discovery covered 24 local and 21 public checkouts. Use the Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e working tree including
Cycles.live_step, Cycles.pair_capacity, track_split, factor_center,
weight_cont and Cycles.narrowed_release. Cycles.criterion tests peaks.
Cycles.confined_gains_vanish controls increments at peaks only.
The local Lensing 284352eb7b57443b422104886e9e9c8839aa8028 plus
458-module digest b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0
remains pinned with Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d
and Core 256162ba4119650411258c4776638458ad21a481. Mobility.matchedSmall
chooses amplitude after the window. Public Lensing
5b8cdd4d2e08e40abe52500284c85fd284afae1c optical budgets and Core
7585b7887882cbfc791e51d864535172a6182c11 centered velocity identity
cannot sign the material current. No provider switch. Require checked
symbolic applications and declaration audits. Distinguish a general
criterion from a certificate for one fixed nonzero amplitude.

### GR-MOTION results for net motion, December 20

The current question concerns a single freely evolving probe. The
position is the signed excess center in a lattice chart. The clock
uses the perturbed chi at the off-pair detector. Neither a positive
average position nor consecutive higher peaks establish a force.

1. **Proved** in Companion/DriftLaw.lean. For the actual current,
   uniform progress across all windows with a single finite allowance
   for reversals is equivalent to a one-step inequality after subtracting
   a bounded oscillatory part. The converse uses the supremum of future
   deficits. Its existence does not provide an independently known field
   formula. Apply the rule to changes in speed to test acceleration.
2. **Proved** in Companion/DriftRelease.lean. Permanent confinement
   to the original pair in the Confined sense gives zero long-run
   displacement per tick on an unbounded clock. The bound on escape
   includes the exterior lever arms. Separately, for any finite prefix
   one can choose an actual positive weak launch with an early return
   and arbitrarily small absolute average speed throughout the prefix.
   The finite-window quantifier cannot be interchanged with the launch.
3. **Proved** in Companion/DriftCone.lean. The reach expands by at
   most one diagonal unit per update. A uniform positive lower mean
   acceleration (allowing a bounded velocity shortfall) implies at
   least quadratic growth in clock time. With strictly positive ticks
   and a positive lower average clock pace, the ratio of absolute to
   signed total excess must then diverge. Nonnegative excess rules
   that out even for a translating probe. The current nonnegativity
   result only covers layers through three. Do not extrapolate it.

These obstructions do not exclude finite attraction, a pull that
weakens, or a bodily moving packet. No claim of a continuum force or
a universal absence of gravity follows. Layer seven is conditional
on its support certificate. This route uses no layer seven or eight
values, no simulation, and no restart of the earlier batch jobs.

4. **Proved conditional rule** in Companion/DriftInvariant.lean.
   Secular.next_frame and from_fields identify the exact v40.5 update,
   full current and velocity. Secular.balance telescopes a single
   state inequality. Secular.advancing_turns gives strictly increasing
   inward velocity at successive equal-correction readings if the
   residual acceleration is positive throughout an invariant set and
   the detector ticks are positive. The acceleration may decrease
   without a uniform floor. Strictly increasing signed velocity can
   still be outward until it becomes positive. The index in Frame
   tracks causal support, it is never an input to the dynamics.

**Open for this same fixed launch.** Identify an oscillatory component
from the actual fields, prove that the remaining impulse has a sign
on a preserved set of states and establish the return condition or
use the bounded endpoint allowance in field_rule. A residual chosen
by assuming the desired speed increase would be circular. No witness
of persistent inward pull or of its eventual reversal is claimed.
Use the measured, signed center. Any interpretation as probe motion
also needs control of the surrounding field contribution.

Verification for the symbolic drift results used Lean 4.36.0 with
warnings as errors and one worker, with precompiled dependencies.
All 22 theorems in the four new modules compiled. Both declaration
audits passed with five Newton and 197 companion and proof-part
modules, including exact companion coverage. Fifteen named reports
use only the allowed foundations. Both FRAMEWORK.md authority hashes
and the Lensing fingerprint matched. Local discovery refreshed across
24 checkouts. Checked impacts for motion_rule, nonnegative_obstruction,
confined_zero, arbitrarily_slow and advancing_turns. No layer replay,
full cold rebuild or simulation was run.

### GR-MOTION packet motion preflight, December 20

Finish line is free material motion on the populated point background.
Test whether a clock gradient governs the signed center beyond launch
by extracting the slow envelope from the exact update. Require the
live reciprocal terms, all C19 bonds, an actual free history, an off-pair
clock and a remainder comparison. No assumed potential, frozen chi,
new force, simulation, layer enumeration or fit. A signed center is
not necessarily a localized body. Do not infer universal free fall from
a response identity or a conditional sign bound.

Local and public discovery covered 24 and 21 checkouts. Use the v40.5
equations and hashes in FRAMEWORK.md. Local Newton
67c9bc4b4597ee916459d38b4c2ce861e90a985e with the working tree
provides load_slope, adjacent_clock, transfer and the companion motion,
reversal and Secular results. Use the Lensing provider at
284352eb7b57443b422104886e9e9c8839aa8028 with the same 458-file digest
as above, specifically Dynamic.forced, Matter.flowArea, bodyVelocity,
footprint and dressed_pair. Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d
provides the populated source and Core 256162ba4119650411258c4776638458ad21a481
the centered harmonic roots. KleinGordon 4b3aa672a526e125369d9c54a1efa6f81d1c8f44
finite_shadow assumes real orthogonal fields, and the free Schrodinger
limit uses the vacuum rather than the populated point family. Generalize
the rest-phase removal to the live vector problem here. Public Lorentz
cac88cf1bc98873871b50d9416b58c112087788f native_packet_history_step
is a free mode sum. Metric 78c2e905633ab54fa332d88a42b35d6fb9e3e9d6
clockObstruction concerns optical intercepts, not a material trajectory.
Prior reversal and phase_test rule out automatic attraction from a
clock profile alone. No change of pins.

For the kinetic cancellation use Lensing Dynamic.Flyby.bondInterior
and commuteStep with the proven causal margin. Test the remainder
against the same release via onPair, followPair, noOuter, nearer,
environment, positiveGrowth and Newton Weak.reversal. These have the
same pins as the packet preflight. A source gradient term separated
by subtraction is not evidence of dominance unless the competing
terms are controlled in that very history.

For a concrete clock comparison, also use the existing common_six,
OutAndBack and Joint on the same Newton working tree. Take a
three-reading acceleration from initial rest over the entire elapsed
interval and compare with the initial timed response. Prove a finite
inequality retaining the observed durations. Do not infer a late force
from an inward endpoint. The motion law must distinguish a change in
velocity after launch from this weaker displacement comparison.

Clock control for this comparison: retain the original nearby clock
and add a second internal clock at the axis swap of the detector. Use
Gravity c19_slice_kernel_swap on the pin above and Newton
Secular.reach_arm with Lensing footprint. Prove that the launch cannot
yet have reached it and its tick equals the original launch tick.
No substitution of lattice time, field freezing or claim of receiving
a remote message within the window. Test actual speed after the
outward leg against the earlier inward speed, using a common clock.

### Stage 4. Exact packet equation on the populated source

The free envelope theorem is insufficient on this background. The
following local results instead start at the nonlinear v40.5 update.
See [the derivation and definitions](Companion/README.md#what-acts-on-the-probe-after-release).

* PacketEnvelope proves contracted and demod (namespace LeanNewton.Packet)
  which retain the temporal curvature and the variation of both fields.
  The rest roots use the actual populated reference.
* PacketKinetic and PacketForce prove the cancellation of the
  translation-invariant kinetic contribution on the full causal support
  and give an exact equation for the change in inward current.
* PacketGradient identifies the source density sum at every layer
  and transfers the clock slope to the oriented difference in load.
  PacketMotion.step and window recover a change of signed velocity
  on the original off-pair clock, including changes of that clock.
* PacketLeading.signal_inverse_square transfers the inverse-square
  result to the gradient component at the first rebound. The order
  of limits is the derivative at zero source followed by large diagonal
  separation. PacketLeading.leading_obstruction proves the competing
  contribution is larger on the very same weak release, even with
  arbitrarily small early leakage. Weakness does not suppress the
  correction relative to the gradient. The initial kick occurs when
  the middle-layer area is zero and also requires the correction.

The sign of the correction accumulated across many oscillations is
still open. A proof of material free fall requires a localization
estimate about a moving center, a material distance readout, and
control of the complete response over a fixed physical interval
under refinement. Tests of probe independence follow. No inferred
spacetime, measured SI coupling or mutual two-body law is claimed.

### Same-clock return and the coupled tangent handoff

PacketClock.joint_rebound applies to one joint release. Finite propagation
and the swapped kernel give the same tick for the second clock through
layer 2n. The signed inward velocity from layer 3 to 4 exceeds 41/20
times the inward velocity from 1 to 2 despite outward motion from 2 to 3.
The mean acceleration over those two ticks exceeds 21/40 of the initial
acceleration. Its rescaled lower bound is 21/40 times (gravityScale - eta)
for any positive eta, in the stated far, weak source, weak transverse
order. There is no upper asymptotic equality or many-cycle claim.

Handoff preflight. Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus local WeakScale.advance_cut, cut_area and WeakHistory.factor_current
give an exact finite-amplitude change of variables. Use them to derive
the transverse tangent at zero amplitude and test a zero substrate
perturbation. Reuse LightDeflection.Matter.flowArea, continuity,
excessStep and bodyConserved from the same Lensing working tree
(base 284352eb7b57443b422104886e9e9c8839aa8028). Signed excess charge
need not be positive locally. The public LeanDirac periodic generator
04b9938dda7065be2b9e0ffd15b97c935337649e concerns a different sector.
Neither it nor an instantaneous Hessian establishes a stable branch here.
Require the centered v40.5 equations including the full spring, both
transverse components and no held background, imported force, trajectory
replay or assumption that a probe inherits the clock slope. A nonzero
linear coupling is a local statement. The local weak launch fixes axial
offsets, so its excess denominator does not scale like a squared.

For the two-layer charge use LeanGauge.Matter.charge and cross
at f6de20bd2b62e6c4960f279b0f2e3745242ec32e as imported by
the Lensing consumer, plus Newton Weak.split_flow. Test the same
transverse-only preparation against its axial control at release
and after one full native update. Preserve all axial backreaction
by using exact continuity. Do not divide by an untested charge.

Use Lensing Dressed, Bath, free, flowArea and bodyConserved at the
same pin to construct a separate compact purely transverse release.
Test zero current on every bond, positive conserved total excess
and the first center step. Never transfer a velocity conclusion
from the fixed-offset family to this distinct initialization.

CoupledTangent.centered_tangent and area_first_variation (in
LeanNewton.Packet) now differentiate the transverse sector directly
from the centered step. substrate_response gives the nonzero mixing
criterion. split_charge and charge_after_release keep the full
second-layer response. MaterialCurrent.compact_release, at_rest,
initial_excess, released_at_rest and positive_conserved construct
a freely evolving compact release with zero bond currents and a
strictly positive conserved excess proportional to amplitude squared.
See [the two preparations](Companion/README.md#two-different-preparations).

Next compare the subsequent current of that release with a matched
source-free control. Derive the mode response from both rotating
temporal roots. At zero spatial symbol both co-rotating orientations
admit a constant envelope, so isolation of a single material branch
cannot be assumed. Only compare with the independently measured clock
gradient after deriving motion. Uniform localization, operational
distances and preparation independence remain open.

Local verification on 2026-12-20. Lean 4.36.0 checked ten new modules
with warnings treated as errors. Both declaration audits passed using
cached dependencies, five main and 207 companion modules. The 30 packet
axiom reports use only the standard foundations. The 458-module Lensing
source fingerprint still matches the pinned local verifier. Module
coverage and import order agree with Companion/verify.py. Refreshed
local discovery over 24 repositories and ran nine impact checks.
No simulation, layer replay, full clean rebuild or publication.


### Newton after release, same prepared probe

Preflight. Extend the existing 1/r proof on the same source. Gravity
dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d owns measured_point_response
and the rescaled integral. The local Dirac checkout at
0885f746890bd0c57875f0812130f3cba810ba01 and public Dirac
04b9938dda7065be2b9e0ffd15b97c935337649e concern free modes.
They cannot supply a force law on the populated point family.
Use Core 256162ba4119650411258c4776638458ad21a481, the same Lensing
closure at base 284352eb7b57443b422104886e9e9c8839aa8028 and
Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the local
companion. Reuse Adjacent.moment_bound, first_seed, second_seed,
Cert.paired, layer_derivative, normalized, clock_control and
joint_rebound. Extend the Green difference to every translated
point on the causal support. Transport that limit through the
coupled update to the velocity difference, retaining the whole
signed moment and the observed clock. Test positivity after launch.
The first release slope alone fails to control the reversal.
No inferred force, phase adjustment, simulation or layer enumeration.
Fixed observation intervals and their weak limits alone do not
establish sustained free fall or a universal coupling.

Result. The four local Far modules implement the extension described
in [the measurement notes](Companion/README.md). The integral argument,
induction on the coupled jets, sum over the reflected support and two
physical clock readings give `Far.rebound_limit`. At any fixed
window, `Far.window_limit` allows a zero or negative coefficient.
`Far.unequal_rebound` provides simultaneous releases with matching
initial excess on the same reference and more than a threefold
difference in the mean accelerations. `Far.amplitude_ratio` gives the
limiting factor four. These results use the populated rotating source
with a stationary radial profile. The full local restoring force is
live. No cosmic radiation or evolving cosmological reference was added.

Local verification on 2026-12-20. Compiled the four additions in order
with warnings as errors and cached providers. Both environment audits
passed. All 211 companion modules matched the verifier and all ten new
axiom reports used only propext, Classical.choice and Quot.sound.
The 458-module Lensing fingerprint matches the existing pin.
No layer jobs, simulations, clean rebuild or publication.

### Collective Newton preflight

GR-MOTION, v40.5. Use the action and hashes in FRAMEWORK.md. Local owner
67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the audited Far modules,
Gravity dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Core
256162ba4119650411258c4776638458ad21a481 and the local Lensing tree
284352eb7b57443b422104886e9e9c8839aa8028 with 458-module closure
b9a7035d08f7cd3e8919cc97728a6113cacec2cfd08801c2e5f92a09997775e0.
The public Lensing snapshot lacks the latest background work.
Use Matter.linkRate, quietCone, hasTangent and localRotor on a broad
phase-matched transverse Psi preparation in the populated exterior.
Use Cert.misses_source for clearance and diagonal_gradient for distance.
Secular.acceleration_rule requires changes in current. Far.unequal_rebound
blocks identifying this with the earlier compact probe. BackgroundScale.zeroMean
blocks discarding radiation by averaging its two signs.

Target a positive inverse-square change in inward current on every step
of growing windows. Establish the current from freely evolving native
fields using Weak.advance_cut, split_flow and matched subtraction.
Vary transverse background and initial radial chi independently for
each finite experiment. No frozen fields, force, simulated trajectories,
fitted constants or assumed sign. Test a C19 radial link in the protected
interior and distinguish flux from center-of-body acceleration. A changing
ruler alone cannot stand in for evolving chi. A weak perturbation result
does not cover a specific CMB spectrum or arbitrary recovery rates.

The same Lensing pin includes BodyCalibration.windows and sustainedSurface.
Check whether contributions from other directions cancel the radial signal.
Transfer the closed C19 surface sum through the native weak amplitude
limit, including the joint perturbations. A closed surface around the
source measures total influx, not translation of a separate finite body.

### Collective result and remaining Newton question

The [collective proof](Companion/README.md#collective-response-on-the-populated-background)
uses the lensing team's finite protected region. No field is reset or
held in place after release.

1. CollectiveLink and CollectiveMatch connect the native update to
   Matter.linkRate. CollectiveLimit gives the same inverse-square
   coefficient at every protected time for the diagonal current change.
2. CollectiveReading.sustainedNative gives a clock-referenced response
   with independent small radial and transverse initial disturbances.
   CollectiveWitness.jointWitness also proves positive raw current changes
   and one computed rise of axial chi in the same matter preparation.
   The first difference includes both prepared layers. Later differences
   use the free evolution. No absolute background intensity is inferred.
3. CollectiveShell.closedInflow extends Matter.sustainedSurface to native
   perturbed preparations. The signed weighted sum through the entire
   bounding surface remains positive for any chosen finite window with
   a suitable region and weak amplitudes.

The remaining physical test is translation. Use the full excess-current
moment for a separate localized probe with a matched control. The proof
needs a bound on the terms outside the protected interior, including the
probe boundary, compared with the interior response. A closed surface
around the source tests compression and cannot supply that bound.
Check probe dependence and internal units before asserting Newton's law.

Verification used the cached provider pin above. Compiled 13 collective
modules with one Lean thread and warnings as errors. Both environment
audits passed, including the complete 224-module companion set. Named
axiom reports use only propext, Classical.choice and Quot.sound.
No layer jobs, simulation, publication or clean rebuild.

### GR-MOTION preflight for the electron probe

Same v40.5 action and hashes in FRAMEWORK.md. Same Core, Newton, Lensing
and Gravity pins as the collective preflight. Dirac checkout
0885f746890bd0c57875f0812130f3cba810ba01 contains FieldBridge.rest_mode
(namespace LeanEinstein.Stage2.FreeDiracSector), action_agrees and
LeanDirac.uniform_positive_rest_density_noether_bridge. Public Dirac
04b9938dda7065be2b9e0ffd15b97c935337649e also identifies the positive
rest readout. Lensing uses ea8060a4994a36c8b0f7c457f859759a680bc1de
for its partial Dirac cache. The local Dirac tree adds SpectralTails
and agrees on the previous LeanDirac sources and FieldBridge.

Test the derived transverse rest state and its temporal sign using the
centered root at step 1/19. Reuse Matter.probe, still, added, rawCurrent,
twoReadings and diagonal_gradient on the populated source. Check the
response and what fails when localizing. A zero-momentum plane wave and
a clipped packet have incompatible support. SpectralTails treats free
momentum modes. The populated rotating source has a different load.
Packet.released_at_rest uses the other phase sign. Far.unequal_rebound
rules out transferring the earlier compact probe coefficient by fiat.
No light-ray proxy, fitted force, held profile, layer runs or simulation.
Require a localized positive-branch translation with controlled boundaries
and internal scales before claiming electron free fall.

For the localization test also use LeanDirac.positive_native_generator,
free_fermion_exact_c19_positive_energy_square and
free_fermion_pi_axis_transport_exact at the same local pin. A point
envelope carries every momentum, so check the centered root separately
for each one. A position cutoff with a common rest phase must not be
identified with a spectrally positive localized electron.

Use LeanDirac.c19_no_momentum_doublers on its fundamental box to check
whether a rest multiplier can apply to any nonzero active momentum.
Use c19_transport_symbol_zero for the zero mode. This test concerns
the free tangent only. It cannot enforce a frequency on the live bath.

### Electron release result

[Five electron modules](Electron/README.md) now separate the actual
free positive branch from a truncated rest launch. Electron.restOnly
rules out one rest multiplier on active nonzero modes in the fundamental
box. Electron.spill proves immediate transverse response outside the cut
even without a source. Electron.inverseSquare and Electron.inward hold
for the first normalized interior reading of that truncated preparation.
The sign follows from the signed phase density, not an electric charge.

GR-MOTION remains open. Use the free positive packet with a different
root for each momentum as the control. Derive its continuation and
current on the coupled populated background. Test the entire packet's
center and tails with matched control before asserting sustained motion.
No further light deflection or radius-only calibration can replace that
test. No electron radius is inferred from the prepared support.

The main, 224-module companion and five-module electron environment audits
passed using cached dependencies. All named electron reports use only
propext, Classical.choice and Quot.sound. No trajectory replay.

### GR-MOTION preflight for a positive spectral packet

Use the same Newton 67c9bc4b4597ee916459d38b4c2ce861e90a985e with the
local electron work, Dirac 0885f746890bd0c57875f0812130f3cba810ba01,
Core 256162ba4119650411258c4776638458ad21a481, Gravity
dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Lensing
284352eb7b57443b422104886e9e9c8839aa8028 with the 458-module pin above.
The public and local inventory checks identify Electron.centeredMode,
Electron.restOnly, c19_frequency_integral_cos, cubic_character_neighbor,
and the C19 transport sum. Reuse the exact mass-19 centered roots
over the whole Fourier cube, in the two native transverse coordinates.
Generalize the Fourier synthesis to the infinite lattice so that the
point source and packet share one geometry. The Lorentz finite sum
94c3efda9308da76dadab1518737b65802139dff is a comparison only. Its finite expansion does not supply
localization on this lattice. The periodic_integrated_positive_packet_current_bridge
requires a continuum shell. PositiveFrequencyPacketScope explicitly
refutes local density identification. Use native phase charge and
Matter.continuity, avoiding the compact two-layer hypothesis in
Matter.excessStep. Do not truncate the previous-layer tails.

Finish line is sustained acceleration of the entire center relative to
a matched control with localization and independently calibrated units.
No source-dependent phase, optical proxy, frozen force, simulation or
layer replay. A free control or a first signed moment does not close it.

For this same packet use the Orientation.invertedLap argument with a
general inversion center and revPerm. Matter.released with zero transverse
amplitude yields the off-source axial field on the first computed layer.
Use the actual Fourier recurrence and outside-bond cancellation, not a
finite cutoff or an assumption that a field is zero far away.

For the same packet also check Newton Electron.edgeLaw,
Electron.spill, Dynamic.axialStep and axialArea at tick 1/19, the native
current and Newton diagonal_gradient. The old envelope deletes the prior
tail, so transfer only its chi response, correcting Psi by the full prior
sample. Test the two equal-offset samples of the same release. A component
asymmetry cannot stand in for the acceleration of the full charge center.
Use the axial zero-probe control to eliminate its currents for all times.
Retain all other currents, including those crossing an aperture boundary.

### Electron packet result and remaining Newton test

See [the electron derivation](Electron/README.md). Wave.centeredPacket
and Wave.released construct the free-sector packet and launch it on
the populated source. Wave.noDrift removes a source-independent center
bias for all times. Wave.mixed proves immediate coupling to chi.
Wave.outwardSignal is a weak-source inverse-square slope for one
transverse quadrature. It gives no acceleration sign.

Wave.matched and Wave.early reduce the first actual center measurement
to the complete impulse with no omitted tails. The next inequality is
the sign of impulse on axis 2 minus axis 1 at a diagonal focus.
Wave.wholeAcceleration supplies the later exact current-change rule.
The new `Wave.centerAcceleration_ne_zero`, `Wave.centerAcceleration_pos`,
and `Wave.centerAcceleration_neg` theorems close the purely kinematic bridge:
the exact signed C19 current moment divided by the positive excess charge is
the center second difference, so its nonzero/sign assumptions imply the
corresponding center motion. They do not supply those current assumptions for
the full coupled packet and therefore do not close the gravitational sign or
localization gates.
Prove its summability and normalization hypotheses beyond the first
three intervals and control localization. Test the projected sum for
a sustained positive inward coefficient in the far field. Keep the
direct evolution, source control and clock calibration independent of
the desired Newton law. No extra radiation preparation is covered here.

### GR-MOTION step 3 preflight, electron center

Scope is the release in Electron.Launch only. Owner base
67c9bc4b4597ee916459d38b4c2ce861e90a985e plus the local Electron modules.
Keep the provider set in the preceding preflight, including Lensing
284352eb7b57443b422104886e9e9c8839aa8028, Gravity
dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d, Dirac
0885f746890bd0c57875f0812130f3cba810ba01 and Core
256162ba4119650411258c4776638458ad21a481.
Reuse wholeAcceleration, early, flipTwice, flowArea, revPerm, flowRev,
bondInterior, tailFlow and the diagonal_gradient used by outwardSignal.
The compact two-layer Dressed premise in BodyMotion.momentStep fails
as a reuse justification for the untruncated Fourier launch. Keep all
boundary currents, or prove they vanish for the interval in question.
Packet.leading_obstruction reverses a different probe. Neither it nor
Collective.sustainedNative fixes the sign of this history.

Test the part of the native bond current odd under inversion of both
endpoints about the focus. Check transverse sign symmetry separately.
Require an actual inward, phase-independent sum with an inverse-square
limit over growing time windows and control of localization for a
sustained-motion claim. Prohibit simulations, force insertion, cutoff
of the prior sample and replacing a charge moment by one quadrature.
This reduction alone is a diagnostic. Equations and hashes in FRAMEWORK.md.

### Step 3 results and decision rule

The [electron notes](Electron/README.md) map the full argument.
Use Wave.signTest as a counterexample to reading the force direction
off the real transverse component. For the same packet changing the
input sign reverses that slope but leaves all center accelerations
unchanged. Wave.radialLaw cancels like-parity products. Wave.sevenDirections
uses endpoint reversal and zero crossing flow to keep seven directions
at first motion. This is a sum over sites, not seven individual links.

For sustained mean acceleration use Wave.accumulated and Wave.comparison.
Measure the remaining mixed current moment at the end of a window from
release. Divide its 19-fold value by the initial total, duration in steps,
source strength and the one-link Green difference. A positive limiting
ratio along a family of growing windows would give a positive inverse-square
mean response along that family. The equivalence does not supply that
limit. Do not infer pointwise acceleration from an average, or assume the
window charge and moment conditions. Independently control localization
and identify the material branch before claiming physical free fall.
No simulation, radiation perturbation or equation change was used.

### GR-MOTION decision preflight

Retain the step 3 provider set at owner 67c9bc4b4597ee916459d38b4c2ce861e90a985e
plus the local Electron modules. Lensing 284352eb7b57443b422104886e9e9c8839aa8028,
Dirac 0885f746890bd0c57875f0812130f3cba810ba01, Gravity
dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d and Core
256162ba4119650411258c4776638458ad21a481. Compare against Electron.Wave.meanSign,
accumulated, comparison, splitFlow, offsetLaw, Matter.flowArea and flowRev.
The public Lensing reversal and Newton packet reversals concern
other preparations. LinkSquares.fluxBound controls a different optical
observable. The periodic free current identity is not a populated-source
matter theorem.

Test whether the actual terminal moment can sustain a positive mean.
Derive a two-sided bound from the same native current and all C19
directions. Keep the full spatial sum, with no assumed decay of boundary
products, no simulated steps, fixed potential or forced motion. Use the
v40.5 equations and hashes in FRAMEWORK.md. A fixed-release long-time
limit is distinct from the weak-source, growing-radius question. Do not
claim a finite-window sign or eternal localization from a conditional
bound. An inward bias in velocity is distinct from mean acceleration.

On the original diagonal release also determine the sign of the explicit
Green pairTerm. Use Lensing Modes.base, rotorOrder, Matter.harmonic,
rotorMatch, Newton priorPositive, outwardSignal and firstThreshold with
the same pins. Keep the 24-weight central area response and transverse
chi recoil. No substitution of the pair for balanceTerm or the sum.

### GR-MOTION decision results

Use [Electron/README.md](Electron/README.md) for the hypotheses and limits.
Wave.phaseLaw, strictLag, transferLimit, signedInverseSquare and pairOutward
give the outward sign of the extracted first-motion term in the weak
far field. The positive real Psi skew is multiplied by a negative phase
factor. For the full first motion the missing comparison is balanceTerm
greater than -pairTerm, including recoil and all other currents.

Wave.finiteBudget and cost give a whole-lattice necessary condition
19 Q g t <= 10 P(t) for mean acceleration at least g in a measured
window. Wave.sublinearZero and noFixedInverseSquare concern one fixed
release with well-defined charge and moments. Bounded summed squared
area excludes an indefinitely positive mean lower bound at the initial
radius. Neither that bound on area nor a sign of the total current
along the growing windows in Wave.comparison has been established.
Do not equate vanishing mean acceleration with zero velocity or a
failure of finite-duration attraction. No layer runs or simulations.

## Background search result (required Stage 3 diagnostic)

The first background search is formalized in
`LeanNewtonDerivation.BackgroundCriterion`.

1. **Exact inward-current candidate — PROVED.** A two-site C19 geometry with
   a quarter-turn Psi phase between the sites has native directed current
   moment `-96/361`, hence a strict inward sign in the declared coordinate.
   This uses the actual `W = chi ∧ psi` readout and C19 weights; it does not
   add a motion rule.
2. **Full-action stationarity check — PROVED FALSE for this candidate.** The
   complete v40.5 first variation in a local Psi scaling direction is nonzero,
   and the corresponding native acceleration component is nonzero. The state
   is not an equilibrium or frozen background; it is only an exact moving-
   background seed.
3. **Next required implication.** Construct a compatible previous layer or
   velocity for this phase-twisted seed, or generalize it to a periodic
   phase-gradient family, and prove persistence of the negative current moment
   under the full v40.5 centered update. If persistence fails, record this
   candidate as a counterexample and search the next phase/amplitude family.

This narrows the background problem without claiming Newtonian closure: an
inward algebraic current can coexist with nonzero native forces, and the sign
must be shown to survive free coupled evolution.

4. **Compatible-layer check — PROVED for one interval.** The previous layer
   `twoSiteTurningPrevious h` is generated by the native inverse centered map.
   The next free update returns exactly to the candidate, so the inward
   `-96/361` current moment persists across that interval without an external
   force. This is a turning-point construction only; it does not establish
   persistence over multiple intervals.

5. **Remaining background search.** Replace the turning-point pair with a
   periodic phase-gradient or rotating mode whose compatible previous layer
   keeps the current sign for a nontrivial interval. A failure must be recorded
   as a counterexample rather than repaired by holding fields fixed.

6. **Phase-family criterion — PROVED.** For
   `twoSitePhaseState z`, Lean derives
   `directedCurrentMoment = -(96/361) * Im(z)`. Every state with
   `Im(z) > 0` is therefore inward. The remaining dynamical implication is
   sharply isolated: prove from the v40.5 centered update that the relative
   phase stays in this positive-imaginary sector for more than the turning
   interval. The family law itself is not being substituted for that proof.

7. **One-step closure test — REFUTED for the fixed-amplitude release.**
   `two_site_phase_family_not_closed_one_step` proves that the candidate used
   as both committed layers at `h = 1` leaves the fixed-amplitude phase family
   after one free v40.5 update. The proof uses the exact nonzero transverse Ψ
   acceleration and the family's unchanged false-site component. This closes
   the logical question for this seed: its positive current sign cannot be
   promoted to multi-step persistence by assuming family closure. A different
   freely evolving mode (with its actual amplitude and previous layer) is still
   needed before any sustained inward-motion claim.

8. **Induced χ response — PROVED.**
   `two_site_phase_twist_chi_imaginary_response_differs` proves that the two
   sites have unequal imaginary χ accelerations under the same full update.
   The next mode cannot keep χ equal and real. The reverse-engineered target is
   a finite-dimensional action-invariant normal mode containing the common Ψ
   envelope/phase, the relative Ψ phase, and the induced complex χ response;
   its previous layer must be generated by the same centered recurrence. Only
   after that mode is closed can the proven current-sign formula be used as a
   multi-step attraction test.

9. **Four-coordinate current law — PROVED.**
   `twoSiteScalarState a b c d` exposes one complex Ψ and one complex χ
   coefficient at each site. Lean derives the exact current moment
   `-(96/361) * Im(conj(c*a) * d*b)`, so positive imaginary overlap is the
   general inward-sign condition. This parameterization is only a mode
   candidate until the current sign is shown to persist; no coefficients are
   fitted here. The companion theorem
   `two_site_scalar_acceleration_support` proves that the full v40.5
   acceleration has no Psi components 0/2 and no chi components 1/2 for this
   ansatz. `two_site_scalar_update_coefficient_recurrence` now exposes the
   exact four scalar centered recurrences, each retaining the full action-
   derived acceleration. The unconditional sign claim is refuted by
   `two_site_scalar_positive_overlap_not_unconditional`: at zero step size,
   an allowed previous layer reverses the next overlap sign. The conditional
   theorem `two_site_scalar_positive_overlap_of_margin` proves one-step sign
   preservation whenever the recurrence change is smaller than the current
   positive margin, and
   `two_site_scalar_overlap_change_bound` bounds that change using the four
   coefficient displacements and endpoint norms, and
   `two_site_scalar_positive_overlap_on_finite_history` proves the corresponding
   finite-horizon induction. What remains is to derive that margin bound from a
   physically generated v40.5 release (or prove a genuine invariant mode). One
   explicit zero-velocity release at `h = 1/100` now passes the exact margin
   check and has an inward current for one step via
   `two_site_scalar_explicit_zero_velocity_step_positive` and
   `two_site_scalar_explicit_zero_velocity_step_inward`. The conditional
   certificate alone still does not close sustained Newtonian attraction. The
   same release also passes the exact second-step positivity and inward-current
   checks through `two_site_scalar_explicit_zero_velocity_two_step_positive` and
   `two_site_scalar_explicit_zero_velocity_two_step_inward`; a general
   finite-horizon margin or preparation-independent attraction theorem remains
   open. The third exact update also passes through
   `two_site_scalar_explicit_zero_velocity_three_step_positive` and
   `two_site_scalar_explicit_zero_velocity_three_step_inward`.
   `two_site_scalar_positive_overlap_of_uniform_margin` now proves the
   general finite-horizon implication from bounded coefficient norms, bounded
   displacements, and the explicit budget
   `N * 4 * M^3 * eps < initial overlap`; establishing those bounds for a
   physically generated release remains the open dynamical step.

### Exact center-of-charge acceleration bridge — PROVED

`CenterAcceleration.lean` now composes the existing local current-balance and
antisymmetry theorems at two consecutive centered steps.  For any finite
domain, nonzero common excess charge, and nonzero timestep, it proves that the
center-of-charge second difference equals the change in the directed bond
current moment divided by `2 * Q * dt^2`:

`center_of_charge_acceleration_eq_current_variation`

The companion theorem
`center_of_charge_acceleration_eq_current_variation_of_conserved_charge`
also returns the two adjacent total-charge conservation equalities.  This is
an exact native readout identity, not a Newton force law.  The remaining
Newton step is to derive a localized v40.5 packet whose current variation has
the independently established inverse-square clock-gradient coefficient,
with a preparation-independent positive response and controlled errors.

### Conditional inverse-square comparison — PROVED

`NewtonComparison.lean` proves the exact implication from a native response
coefficient to the already-independent clock gradient.  For any `K > 0`, if a
measured center acceleration equals `K` times the clock slope at every
baseline separation, then it has an attractive inverse-square limit and a
strictly inward sign at every positive short-baseline offset.  This closes the
algebraic comparison only; the required v40.5 packet-response equality and
universality of `K` remain physical obligations, not assumptions hidden in the
action.

`center_acceleration_of_native_current_response` makes that remaining
obligation native: an explicit equation for the change in the directed
bond-current moment implies the center acceleration response at the same
baseline. No theorem currently derives this response equation for a localized,
freely evolving packet; the collective-current results do not identify their
flux observable with this center moment.

### Red-team result — PROVED

`NewtonObstruction.lean` closes the logical audit of the current bridge. The
theorem `centered_center_acceleration_zero_of_zero_current` proves that exact
charge balance and antisymmetric bond currents allow zero center acceleration
when the two current layers vanish. The theorem
`kinematic_hypotheses_do_not_force_newton_response` packages this as a concrete
counterexample to the implication from those kinematic hypotheses to the
strictly attractive clock response. Therefore the full Newton theorem is not
proved: the only missing implication is the action-derived, packet-specific
current-moment response (including its sign, inverse-square limit, and
preparation independence). This does not disprove that a particular v40.5
electron branch can attract; it proves that such a branch must be constructed
and analyzed rather than inferred from conservation alone.

### Finite native response witness — PROVED

`NativeResponseWitness.lean` proves
`two_site_action_update_inward_current_witness`: an inverse-prepared pair of
committed layers under the complete v40.5 centered update reaches the phase-
twisted state with a strictly inward native area-current moment and a nonzero
native acceleration. The witness is finite and action-derived, but it does not
identify that current with the center-of-charge current variation or establish
an inverse-square coefficient. Those are still required for Newton closure.

`NativeResponseWitness.lean` also proves
`two_site_action_update_current_moment_variation_zero`: on this compatible
turning-point history the inward native moment is exactly unchanged across the
update. Hence this witness cannot be promoted to a center acceleration by
itself; the missing packet-specific current-variation theorem remains a real
obligation, not a documentation gap.

### Action-to-center readout bridge — PROVED

`ActionCenterBridge.lean` proves the first-moment increment from
`LeanGauge.Matter.continuity` for the complete v40.5 centered update. It then
proves the exact centered center-of-charge acceleration identity as the change
in the action-derived outward-flux moment divided by total phase charge and
timestep. This removes the need to assume a separate pair-current law. It does
not yet prove that the outward-flux moment has a preparation-independent
inverse-square dependence on a source.

### Clock-to-action source response — OBSTRUCTION PROVED

`SourceResponseObstruction.lean` constructs two native states with identical
chi-only clock data but different action-derived outward moments: one is zero
and the other is strictly inward. Thus the existing inverse-distance clock
gradient does not, by itself, determine the material response. Newton closure
requires a derived coupled Psi--chi packet relation, not an identification of
the clock gradient with force by definition.

### Conditional coupled packet response — PROVED

`PacketResponse.lean` proves the exact two-site action response

`M_out = -(96/361) * Im(relative Psi phase)`.

If the packet phase is supplied by the clock-slope response, its outward moment
has a proven (1/r^2) limit. This is not yet a free-packet theorem: the phase
locking must still be derived from v40.5 evolution rather than supplied as an
initial condition.
