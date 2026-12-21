# Collective and compact material probes

## Collective response on the populated background

This is a different preparation from the compact two-site probe below.
The action, constants and synchronous update are those in [FRAMEWORK.md](../FRAMEWORK.md).
The argument uses finite dependence and derivatives of the recurrence.
There is no numerical layer replay.

* **Preparation.** The reference is the rotating, populated, aligned
  point-source family of the Gravity and Lensing proofs. The two initial
  layers add a transverse Psi component of amplitude a on a finite
  plateau. Its second sample uses the local phase of the source family.
  Only those two layers are prepared. The boundary of the plateau cannot
  reach the measured bonds in the stated time. The prepared phase can
  already contribute to the first difference.
* **Observable.** At diagonal index n, read the directed material current
  per unit weight from index n+1 to n. Take the change from step k to k+1.
  Subtract the corresponding no-probe change, divide by the no-source
  release excess charge times the timestep (proved in controlCharge), and
  multiply by the ratio of initial to current ambient clock readings.
  Difference this quantity with and without the point source using the
  same disturbances. Divide by source strength s and multiply by squared
  lattice radius R². This defines [measured](CollectiveReading.lean).
  R is an external distance label. The clock is a local reference on the
  background without the added probe.
* **Independent disturbances.** [sustainedNative](CollectiveReading.lean)
  permits arbitrary fixed transverse chi profiles on both initial layers
  and a radial deficit profile on the older layer. Their sizes may vary
  independently in an open neighborhood of zero for each finite choice
  of n, s and a. The proof uses continuity of the full nonlinear update.
* **Simultaneous preparation.** [jointWitness](CollectiveWitness.lean)
  takes an arbitrary fixed complex profile u and a positive number eta.
  The older layer has transverse chi equal to a²u and axial chi multiplied
  by 1 - eta a. The newer layer has the reference chi. Axial chi grows in
  magnitude from layer 1 to the computed layer 2 everywhere on the patch,
  even with matter present. This continues a prepared rise for one step.
  It does not derive spontaneous or sustained recovery. Transverse initial
  data allow weak wave disturbances. No radiation spectrum, thermal state
  or measured cosmic microwave background is assumed or identified.
* **Order of limits.** Given any positive tolerance, for all sufficiently
  large n, then sufficiently small positive s, then sufficiently small
  positive a, every k with k+1 < n has the same positive limiting gain
  within tolerance. In each such experiment the raw current change is
  also positive before subtraction. These windows grow with the patch.
  The smallness thresholds may shrink. This gives no uniform bound for
  a fixed body, fixed radiation intensity or fixed source over all time.
* **Closed surface.** [closedInflow](CollectiveShell.lean) uses a separate
  finite preparation surrounding the source for any requested finite
  window. It sums the changes of all signed C19 crossing currents with
  both face and edge weights. Per a² S and per s, this sum approaches
  12 localScale / chiRef at every step in that window. Hence cancellation
  around the entire surface does not remove the collective response.
  This is a total flux law. The inverse-square result uses the radial link.

The proof reuses the Lensing team's BodyCone, BodyLink and BodyCalibration
and the point-source kernel gradient. CollectiveMatch identifies the
tangent with the native update in the protected region. CollectiveJoint
and CollectiveResponse control the weak limit with both perturbations.
The field equations never receive a clock-gradient force.

An inward change of current through a region can describe compression.
It is insufficient to conclude acceleration of the center of a separate
localized mass. The latter requires control of the full current moment
including the outer part of the probe, localization, independence of
release and conversion to internal clock and ruler units. The earlier
amplitude-dependent rebound result still applies to its own preparation.

## Weak two-site probe through its first inward return


### What the inverse-distance proof gives after release

The four local modules [FarKernel](FarKernel.lean), [FarJets](FarJets.lean),
[FarRate](FarRate.lean) and [FarMotion](FarMotion.lean) extend the Gravity
point-source proof to material motion. The free Dirac sector alone gives
no force on a populated background.

* For every fixed pair of reflected offsets, the C19 kernel difference
  times the squared diagonal index has a finite limit. This step uses the
  integral for the actual Green function. A leading 1/r equivalence alone
  would leave the error in the difference uncontrolled.
* The coupled update transports these limits by induction. Both fields
  enter. The current sum includes every site in the causal support.
* Compare speeds at intervals 1 and 3. Divide their difference by the
  intervening two reference ticks. This measures a mean acceleration
  after the initial kick and includes the reversal. With inward positive,
  call that value A in diagonal links per squared tick. The source
  parameter is s, the transverse chi amplitude is a, and R is the
  diagonal lattice radius. For the weak releases,

      R² √2 A / (s a²) → L,   L > 0.

  The order is small positive a first, small positive s second, then
  large R. The thresholds can depend on the outer parameters. The
  theorem does not give a uniform error in all three variables.
* The actual acceleration retains the factor a². At the same source,
  doubling a gives a ratio tending to four. The initial excess charge
  is identical. Every fixed observation window has zero limiting
  coefficient without the amplitude normalization. This excludes a
  common positive Newton coefficient in this ordered weak limit for
  this signed center. The sign of the normalized coefficient for
  arbitrary later windows remains open.

The rotating populated reference has a time-independent chi magnitude
at each site by `point_histories`. The probe evolves with the full
v40.5 restoring and spring terms. No CMB radiation distribution or
secular recovery of the reference is assumed. The clocks are material,
the distance is a lattice coordinate, and a signed center after reversal
need not follow an enduring body. Long observation times scaling with
distance, material ranging and persistent-body universality remain open.

### Previous finite-window results

**Weak separated release.** [The sign proof](Reversal.lean) shows that the
charge center first moves inward and then reverses, even with nonnegative
excess at every site. See [the comparison](#second-speed-for-the-separated-weak-release)
for the order of limits and the distinction from the large-amplitude case.

The [Lean proof](Motion.lean) measures the first change in velocity of
a signed excess-charge center. Its motion is relative to the same populated
point-source solution without the probe. The two-site launch changes the
prior Ψ and χ data. The current layer starts equal to the background.
The source parameter is s and the transverse χ amplitude is a. The drive
is zero. Both histories evolve freely under v40.5.

## What acts on the probe after release?

The free Klein–Gordon and Schrödinger theorems describe different
backgrounds from this experiment. Here both native fields are populated.
[PacketEnvelope](PacketEnvelope.lean) contracts the exact vector Psi
equation with the current chi and removes the two homogeneous rest
phases of this populated family. It keeps the centered second difference
of the envelope. No new potential enters the update.

Write W for the native area, L for the positive C19 difference operator,
S for the sum of field densities and S0 for its homogeneous value.
The phase-removed change in W over one step satisfies

    2 sin(thetaPsi) changeW = i dt² [V W + (2 χref²/361) L W] + defect
    V(i) = S_background(i) - S0
    dt = 1/19

The defect includes the actual density change relative to the source
background, the difference between the vector bond force and the
constant-coefficient spatial term, temporal curvature of the envelope,
and the change of chi relative to its reference rotation. All are
calculated from committed native data and the action update.
[PacketGradient](PacketGradient.lean) proves that S_background is
the measured density sum at every site and layer for the small-source
family. The oriented radial difference in V has the weak inverse-square
limit. The decomposition would be algebraically possible with other
reference profiles. This measurement fixes the choice used here.

[PacketKinetic](PacketKinetic.lean) pairs reverse bonds and proves
the constant-coefficient kinetic term cancels in the total current
change for the inward chart. [PacketForce](PacketForce.lean) gives
the remaining source contribution on a directed bond as

    dt² w_ij (x_j - x_i) (V_i - V_j) Re(W_i† W_j).

There are also cross terms with the defect and a quadratic term
in the change of area. [PacketMotion](PacketMotion.lean) adds the
change in the off-pair clock, divides by the conserved excess and
the correct time factors, and telescopes over any window with positive
ticks. This gives the exact change of signed center velocity. It does
not assume positivity of the neighboring overlaps or neglect radiation.

[PacketRelease](PacketRelease.lean) and [PacketLeading](PacketLeading.lean)
apply that identity to the actual unpushed probe. At launch the area
vanishes. The initial motion is entirely in the correction in this
decomposition. At the very next interval the gradient contribution
is positive and has a weak inverse-square coefficient, yet the combined
correction is larger. At fixed diagonal index n >= 2 the correction
exceeds a positive n-dependent constant times s a² for sufficiently
small positive s followed by sufficiently small positive a. The
arbitrarily small leakage allowance still holds. Dropping those
terms on the basis of probe weakness alone gives the wrong sign.
This proves a failure of a specific approximation. It does not identify
one term as the cause or settle the sign after averaging many cycles.

### Two different preparations

[PacketClock](PacketClock.lean) works on the original two-site release
with a fixed axial offset. A second material clock exchanges the last
two coordinates of the nearby detector. The point-source kernel is
unchanged by that exchange and the compact disturbance cannot reach
the second clock through layer 2n. This proves equality of its ticks
on the moving history without freezing the substrate. With inward
positive, the 1 to 2 speed is positive, the 2 to 3 speed is negative,
and the 3 to 4 speed exceeds 41/20 times the 1 to 2 speed. Excluding
the initial kick, the velocity gain divided by two ticks exceeds
21/40 of the initial acceleration. The scaled lower bound holds for
large diagonal separation, then small positive source strength,
then small positive transverse amplitude. This measures signed excess
in a lattice chart. It does not construct a material ruler or give
a continuing acceleration after the first return.

[CoupledTangent](CoupledTangent.lean) differentiates the centered
update when both initial layers have their first two components
scaled by a and their axial components held at the given initial
values. The actual next layer is free. Its axial derivative vanishes.
The transverse derivative is exactly Weak.rows 0, including the direct
chi spring. In exterior coordinates (01,02,12), the area derivative
has entries (0,W02,W12) for the unscaled input. When both initial
transverse chi layers and the transverse spring vanish at a site,
the first transverse chi response is

    -(2/361^2) conjugate(Psi2) lap(W)02.

Here 1/361 is the squared time step. Nonzero population and this
nonzero spatial residual suffice for mixing. A vanishing temporal
coefficient alone cannot remove the spatial coupling.

[MaterialCurrent](MaterialCurrent.lean) uses an alternative compact
release on any aligned Bath, including the source when environment
holds. On a finite patch, add a times the conjugate of current axial
chi to the first Psi coordinate. Multiply this increment by the
conjugate of the populated rest root z for the previous layer.
Leave all other entries alone. The area is real on each site, so
every initial bond current is exactly zero. The initial time-link
excess on the patch is

    19 a^2 Im(z) |chi2|^2.

It vanishes elsewhere and is unchanged on the first step. Its sum
over the full causal support is strictly positive and conserved for
every finite layer when a is nonzero and the patch is nonempty.
The proof uses the Lensing library's continuity and finite-support
charge theorems. The outward flux for weight w is 2 w times flow,
since flowArea includes only one directed action contribution.
The exact next-link relation charge_after_release retains axial
backreaction. No common frequency response, stable material mode,
or later inward velocity is assumed or established for this release.

## Long-time motion with no layer enumeration

Use [DriftLaw](DriftLaw.lean) for the distinction between inward position,
velocity and acceleration. Let X be the diagonal excess center and T the
sum of off-pair clock ticks, starting at layer one. For any specified
slope v and allowance B, the following tests are equivalent.

* Every window satisfies X(end) - X(start) >= v times elapsed time - B.
* There is a correction f in [0,B] with each signed step at least
  v times its tick plus the change in f.

In the forward proof f is the supremum of future shortfalls, so this
direction is a characterization. To get an independent proof from the
fields, give a formula for f and prove its bound and the step inequality
on an invariant set. Summing leaves only the endpoint correction.
The same equivalence for velocity differences tests mean acceleration.
A positive slope has long-time content only if the clock keeps advancing.
B here bounds the oscillation and is unrelated to the kinetic constant.

[DriftCone](DriftCone.lean) proves the signed center relative to the
outer launch site has magnitude at most (k+1) times the ratio of absolute
to signed total excess. This follows from C19 geometry and conservation,
including every site in the expanding support. With positive ticks and a
positive lower average clock pace, a fixed positive mean acceleration
with bounded deficit would eventually require that ratio to exceed
every constant. For nonnegative excess the ratio is exactly one.
This obstruction allows the probe to move. It only excludes that
strong acceleration law. A freely moving probe could still accelerate
for a finite time or experience a pull that weakens.

[DriftRelease](DriftRelease.lean) proves a distinct confinement result.
If the original pair stays positive and the exterior absolute moment
stays bounded as in Confined, mean speed from launch tends to zero
on a diverging clock. A moving localized packet need not stay near the
original pair. The actual weak releases allow arbitrarily small net
speeds over any specified finite prefix while retaining the early
overshoot. The chosen amplitude may depend on the prefix and bound.
This gives no sign verdict for the late motion of a fixed release.

[DriftInvariant](DriftInvariant.lean) uses two committed layers and
the exact source-free update. If the change in inward velocity is at
least the change in an oscillatory correction plus a positive impulse,
the oscillation cancels between readings with the same correction.
The proof works for unequal cycles and a weakening impulse. The
assumptions are proof obligations for this probe. Neither the correction
nor the proposed bound is inserted in the dynamics. The sign of the
late impulse of this particular release remains open.

## What is measured

For each positive integer n, use the inner site j = (0,n,−n) and its outer
neighbor i = (0,n+1,−n−1). Let X be the center measured inward in diagonal
links. Both charges and currents come from the native fields. X includes
the entire causal support, including any radiation. The denominator is
positive for sufficiently small s. The initial difference X₁−X₀ is zero.

The off-pair detector at (1,n,−n) uses the local χ clock on the **perturbed**
history. Its two relevant readings are equal to the reference readings
by the local update. Normalize each by the common clock at infinity.
For time intervals t₁ and t₂ in this normalization, the measured quantity is

    A = 2 [(X₂−X₁)/t₂ − (X₁−X₀)/t₁] / (t₁+t₂).

This is the first acceleration of the signed center. The position chart is
geometric. No independent material ruler or procedure for transmitting all
the charge readings to the detector is claimed.

## What follows

* `release` gives zero A at zero strength and strictly positive inward A for
  every fixed n and a ≠ 0 at sufficiently small positive s. The permitted
  strength may depend on n and a.
* `measured` proves A′(0) = F(a) [D(j)−D(i)]. D is the derivative of the
  relative clock deficit measured on the reference history, at any layer.
  F(a) = 4a² H g / 361, H = (1/19)², g = χref² (1−Stage2.slope).
  The time normalization contributes no first-order correction because the
  zero-source acceleration vanishes.
* `motion_limit` proves that r² √2 A′(0) tends to 2 F(a) Γ M, with r = n√2
  and one link of length √2. Γ and M are the gravity normalization and
  the derivative of source energy at zero. First differentiate at fixed n,
  then send n to infinity. This is a sequence of separate releases. It
  gives no bound uniform in n at a fixed finite source strength.
* `amplitude_test` gives a factor of four when a doubles. In
  `normalized_limit`, division by the independently measured source-free
  speed response to a small drive removes this dependence for a ≠ 0.
  That ratio is a calibrated response, distinct from raw free fall.
* `phase_test` tests two alternate prescriptions for the transverse χ phase.
  Copying the outer phase gives zero and swapping endpoint phases reverses
  the effect. These are different source-dependent preparations. They
  coincide at s = 0. This rules out inferring a universal direction from
  the static clock field and initial charge profiles alone. The
  `control_inputs` theorem proves that the current layer, both initial
  excess charge profiles and the off-pair clock reading at the next
  layer coincide with the baseline. The prior transverse phase differs.

## Second interval

[Persistence](Persistence.lean) uses the same perturbed history and detector.
For every n > 0 and every sufficiently small positive source s, there is a
threshold depending on n and s. For every positive transverse amplitude
above that threshold, the center begins at rest and satisfies

    0 < (X₂−X₁)/t₂ < (X₃−X₂)/t₃.

Here t₃ is the clock reading on the evolving fields, allowed to differ from
t₂. The source-free control uses the same n, amplitude and preparation rule
on its own background. The second displacement exceeds the absolute control
displacement in diagonal links (After.contrast). This comparison is before
clock division. The separate symmetry argument below gives zero control drift.

How the sign is certified

1. [Scale](Scale.lean) sets t = 1/a, a parameter independent of clock time.
   At layer two rescale χ by t. At layer three rescale Ψ by t² and χ by
   t¹¹. After.same_step proves this algebra is identical to the native
   update. The high power comes from the flat well.
2. [Current](Current.lean) sums both orientations of all bonds over the
   three-step causal patch. For current D₂ and D₃ the regularized quantities
   t²D₂ and t²⁶D₃ are respectively constant and continuous in t. At t = 0
   the latter equals the former times a strictly positive determinant.
   Off-pair terms vanish only in that limit. No actual update sets t = 0.
3. [Watch](Watch.lean) proves that the axial component keeps the third
   clock positive and that t¹¹t₃ has an exact continuous representation.
   Thus t²⁶D₃ t₂ exceeds (t²D₂) t¹³ (t¹¹t₃) for small positive t. Charge
   conservation converts that inequality to the two readings above.

The first inverse-square result differentiates at fixed amplitude. The
second proof takes large amplitude at fixed nonzero source. These limits
cannot be interchanged here. The finite-source estimate below concerns the
first reading only. The second reading has no inverse-square conclusion.

## What moves in this stress test?

[Sign](Sign.lean) tests the weights in that same center. If E is the
initial outer-site excess and D is the first current at unit amplitude,
the outer-site excess at layer two is exactly

    E − a² D / 19.

For sufficiently weak positive sources E and D are positive. Consequently
the outer weight is negative for all sufficiently large a. The total excess
stays positive. A signed average can then move outside the occupied sites
without a body traversing that distance. This is a local deficit relative
to the background. It has no negative-mass interpretation.

A candidate positive-weight release must first satisfy a² D ≤ 19 E.

## Weaker transverse release

The weak test fixes the original axial offsets and varies only the transverse
χ component in the prior layer. The initial excess stays fixed. This is
not a limit of vanishing total probe charge. Each trial uses one fixed
preparation, zero drive, the populated reference and the same detector.

[WeakScale](WeakScale.lean) and [WeakFlow](WeakFlow.lean) factor the
third-layer C19 currents exactly. Write z = a². Both velocities have a
common positive factor a²/(19 Q) for a > 0, with Q the initial total excess.
The remaining first and second factors are D/t₂ and J(z)/t₃(z), respectively.
Here D is After.base and J is Weak.inward. The projected current includes
both directed copies of all bonds on the reachable patch. The clock comes
from the full χ radius on the perturbed layer.

[WeakTest](WeakTest.lean) therefore reduces the acceleration sign to

    margin(z) = J(z) t₂ − D t₃(z).

[WeakLimit](WeakLimit.lean) proves transfer of strict signs at z = 0 to
sufficiently small positive amplitudes. At zero amplitude the actual
velocities vanish. The reduced expressions retain their leading coefficients.
An equality at zero needs a higher-order argument.

### Where the charge goes

[Positive](Positive.lean) proves `Weak.localized`. Fix any diagonal index
n > 0 and any leakage fraction ε > 0. For sufficiently small positive s,
then sufficiently small positive a depending on s, both original sites
keep positive excess through layer three. Every other site has zero excess
through layer two. At layer three every immediate C19 neighbor outside
the pair receives strictly positive excess. No site farther away receives
any. The sum of absolute exterior weights is less than ε times the initial
total. The center starts at rest and the first speed is strictly inward.

The proof bounds the oriented areas on the pair and shell at the
homogeneous reference with Mathlib's dyadic_interval tactic by David
Ledvinka. It sums all incident bonds, including shell-to-shell currents.
[Image](Image.lean) connects those bounds to the reduced update.
Strict inequalities on this finite set persist for weak positive sources
and transverse amplitudes. No negative weights are clipped. Arbitrarily
small leakage differs from exact confinement, and the finite window gives
no long-term stability guarantee.

### The source comparison

[Symmetry](Symmetry.lean) transfers the Lensing theorem
`PairReflection.restZero` to the same third-layer current. The Newton
chart counts one link per two lateral labels. At zero source the full
drift is exactly zero for every transverse amplitude. Continuity through
nonzero amplitudes then gives J(0) = 0 at zero source. D also vanishes
there. The third clock may still differ from the first.

With z = 0, differentiate the two reduced currents in **source strength**
at s = 0. `Weak.source_limit` proves that margin(s,0)/s tends to

    tilt(n) = (1/19) ∂s J(0,0) − t₃(0,0) ∂s D(0).

No derivative of the clock is needed because both reference currents
vanish. `Weak.signed_test` proves that if tilt(n) is nonzero its sign
decides whether the second speed exceeds the first in the localized weak
regime. The separated case below has strictly negative tilt. A zero tilt in a
different case would require higher orders. Positive deposits alone cannot decide the direction of their
weighted sum around the pair.

### Second speed for the separated weak release

[Reversal](Reversal.lean) proves `Weak.tilt_negative` and `Weak.reversal`.
At each fixed diagonal index n ≥ 2, fix any positive leakage fraction ε.
For all sufficiently small positive s and then all sufficiently small
positive a, with the permitted amplitude depending on n, s and ε, the
same unpushed preparation satisfies

    X₁ = X₀,     (X₂−X₁)/t₂ > 0,     (X₃−X₂)/t₃ < 0.

The signed center moves inward and then outward. Both original weights
stay strictly positive. All other weights are nonnegative through layer
three, with the support and leakage guarantees above. [The displacement comparison](Overshoot.lean)
shows the return carries the center strictly past release. The simultaneous
sign and localization statements exclude the negative-weight artifact of
the large-amplitude comparison. Redistribution among neighboring sites
can still move a center without transporting an intact material body.

The proof uses derivatives at zero source of the exact v40.5 update.
[Witness](Witness.lean) reduces the third area to its active component.
[AreaRate](AreaRate.lean) differentiates it, including both the local
field variation and variation of the neighboring fields. The source site
has a distinct population derivative. Taking n ≥ 2 keeps that site out
of the pair and its first neighbor shell.

[Direction](Direction.lean) reverses directed bonds and reflects the
patch across the middle of the pair. The reflected Green difference at
the inner site is G > 0. The directed weighted sum of its absolute values
at the neighbors is exactly 26 G. Harmonicity gives 24 G before taking
absolute values. The one crossing bond has difference −G, adding 2 G.
See [GreenBudget](GreenBudget.lean) and [Total](Total.lean).

[Constants](Constants.lean) encloses the analytic coefficients with
Lean's checked interval arithmetic. [Weights](Weights.lean) bounds the
reflected sum before division by 722. The pair contributes at most −26 G.
The exterior terms cost at most (0.21 × 52 + 0.29 × 48) G = 24.84 G,
even allowing the full neighbor budget. The result is strictly negative.
These rational bounds are proof estimates. They never enter the update.

The zero-source control vanishes. The negative derivative therefore
gives an outward second current at weak positive source, which persists
for small positive transverse amplitudes. Both clock readings are positive
so clock division keeps each sign. The result does not cover n = 1,
arbitrary finite strengths or later times. It makes no universal claim
about v40.5 gravity or other probe preparations.

## Net displacement for the weak release

Measure X inward, in diagonal links. Let D and J be the first and second
reduced currents defined above. The two displacements share a positive
factor a²/(19 Q). The clock intervals need not be equal. Adding the
displacements gives the exact net result without adding unequal-duration
speed readings.

[FirstRate](FirstRate.lean) recovers D from the existing source slope and
the conserved amount. [NetLinks](NetLinks.lean) shows the two projected
bonds at a shared neighbor cannot reinforce each other. [NetShell](NetShell.lean)
subtracts the midpoint of the exterior interval before taking absolute
values. Opposite C19 directions cancel that constant exactly. At s = z = 0
the bounds on source derivatives from [NetBound](NetBound.lean) are

    722 D′ ≤ 24.65 G
    722 J′ ≤ (−2 × 16.32 + 52 × 0.059 + 48 × 0.076) G = −25.924 G.

Since G > 0, J′ + 1.05 D′ < 0. Both reference currents vanish. The
strict sign persists for sufficiently small positive s followed by
sufficiently small positive a. The exact nonlinear result is

    X₁ = X₀ < X₂,     X₀ − X₃ > (X₂ − X₀)/20 > 0.

The 5% is a lower bound relative to the first excursion. The excursion
itself can be arbitrarily small. This excludes an immediate two-step
return. It leaves longer oscillations and eventual drift undecided.

### Why the direction flips

[LinkTurn](LinkTurn.lean) checks the original bond directly. Its signed
current F from the outer site to the inner one is −1/361 times the sum
of the imaginary parts of conjugate(W_outer) times W_inner, component
by component, where W = χ ∧ Ψ. Thus the relative phases and amplitudes
control the transfer. At layer two the only contribution to the projected
current is 2 F₂. In the weak regime F₂ > 0 and F₃ < −1.39 F₂. The
current on the original bond itself reverses and exceeds the magnitude
of the first transfer by more than 39%. The proof uses the difference
between the two sites' field responses to the source, including their
neighbor response. The 39% bound applies to one bond. The 5% displacement
bound includes every bond. Both strict inequalities hold on a common
weak neighborhood by intersection. Neither bound sets a field parameter.

[Cumulative](Cumulative.lean) expresses displacement at any layer N
as the sum of the full signed projected currents divided by 19 Q.
Without the source, reflection forces that center to stay fixed for all N.
With the source, the total after layer three must overcome the initial
overshoot before there is net inward displacement. Later exterior positivity and transport of a localized profile remain
open. A separate finite-window bound below controls the absolute leakage.

## Can the charge center repeat exactly?

[NoReturn](NoReturn.lean) uses one fixed source strength s in the
positive weak range. As a function of the launch amplitude a, the
cumulative current to each finite layer is a polynomial. The preparation
holds the initial charge fixed. Below, p and c denote degree bounds in a
for the two fields. The index starts at layer two.

    (p, c) starts at (0, 1)
    (p, c) advances to (2c + p, 11c)
    projected current degree = 2(c + p)

[Highest](Highest.lean) and [TopField](TopField.lean) transport a
polynomial witness and one coefficient. [HighStep](HighStep.lean)
derives those degrees from the complete v40.5 recurrence. The degree
11 comes from multiplying the fifth power of a quadratic density
difference by χ. The degree of Ψ stays below that of χ.

[TopLink](TopLink.lean) proves that if the leading transverse χ
coefficient is r on the pair, the highest current coefficient is
multiplied by After.gain times r^24, strictly positive at each step.
Only the highest coefficients have this pair support. The full
polynomials retain the exterior fields and all lower powers. The
initial coefficient is positive by the weak release result.

Successive currents have strictly increasing degrees. The latest
coefficient therefore cannot cancel in the cumulative sum over any
nonempty window after release. A nonzero polynomial has finitely many
real roots. Taking the countable union over time pairs gives a single
exceptional set of amplitudes. Outside it, the signed center never
exactly revisits a previous reading after the initial rest interval.
Arbitrarily weak releases exist with this property and the layer-three
overshoot on one and the same history.

The highest power does not decide the sign at small a. An irregular
oscillation can avoid all exact repeats. The result permits bounded
oscillation, convergence, and drift. It establishes neither a persistent
inward bias nor localization after layer three.

## What would erase the outward overshoot?

[MirrorWindow](MirrorWindow.lean) imports the Lensing reflection argument
and applies it to the actual sourced fields. Reflect W = chi wedge Psi
across the release midpoint and form its difference and sum with the
reflection. Let S(m,N) be their signed pairing over N intervals starting
at m, including the entire growing support. Q is the conserved excess.

    S(m,N) = 152 Q (X_{m+N} - X_m)
    -S(0,3) > S(0,2)/20 > 0

The factor 152 is 19 times 8. The reflection identity gives a factor of
two, the symmetric current pairing gives another two, and the Lensing
axis is twice the inward chart. The center is inward at 3+N precisely
when S(3,N) exceeds -S(0,3). It is outward for the opposite strict
inequality. Equality means return to start.

Let A and C sum the bond-weighted squared norms of the difference and
sum fields over the later window. Then (361 S(3,N))^2 <= A C. Reaching
the starting position requires A C > (361 S(0,2)/20)^2. This necessary
test cannot distinguish signs by itself. Large fields may cancel.

[WeakHistory](WeakHistory.lean) keeps the exact two-layer recurrence in
the rescaled transverse coordinates for every layer. For amplitude a,
z = a^2 and B_N(z) = weakSum n s N z, the full displacement is

    X_N - X_0 = a^2 B_N(a^2) / (19 Q).

B_N is continuous at zero. Its value there is the leading response
after dividing out a^2. It fixes the direction if nonzero for
sufficiently small positive a at that N. One neighborhood works for
all N through any preselected finite horizon. This gives no uniform
neighborhood for an infinite history. The exact fourth-layer test is

    unitFlow(n,s,a^2,3) > -(base(n,s) + inward(n,s,a^2))

for inward net motion, with the reversed inequality for outward motion.
The new term uses rows applied to the committed second and third states,
including the shell. See the new layer-four comparison below for n at least 3.
No later nonnegative localized material track is inferred.

## Clock-weighted inward bias through the first reversal

[ClockBias](ClockBias.lean) proves measured_bias from first_mean on the
same launch for every n at least two, sufficiently small positive source,
then sufficiently small positive transverse amplitude. With X measured
inward, write D = X2 - X0. Let t2 and t3 be the actual off-pair clock
durations of the two moving intervals. At the end of each interval,
sample the full charge center and weight that sample by the elapsed time.

    (t2 (X2 - X0) + t3 (X3 - X0)) / (t2 + t3) > 0.09 D

The third clock includes the direct chi spring from the two launch sites.
Its limiting axial field is alpha^3 chiRef plus
alpha^2 (2 hits offset / 361). Here hits is the C19 weighted count
of adjacent launch sites. Its upper bound of four and the proved offset
interval give t3 < 1.02 t2 in the weak regime by continuity. Since the
outward overshoot is less than 0.8 D, the time-weighted mean is inward
even though X3 < X0. These are two endpoint samples. No continuous
interpolation or asymptotic drift follows. This theorem has no fourth
coefficient premise. Its positions still use the diagonal lattice chart.

## Fourth reading on the same weak release

**Kernel-checked finite-window result.** For each diagonal
separation n at least 3, take a sufficiently small positive source s,
then a sufficiently small positive transverse amplitude a. Keep that
same preparation for all readings. The theorem fourth_bias gives

    X1 = X0 < X2,    X3 < X0,    X4 - X0 > 2 (X2 - X0).

X is the signed excess center in the inward diagonal chart. The comparison
is against displacement from the common start. It says nothing about a
constant inward acceleration, a long-time average, or the speed in an
inhabitant's clock units. The existing layer-three result also covers
n = 2. The new stencil calculation keeps the source site outside its
two-hop support.

### What Lean verifies

[Fourth](Fourth.lean) differentiates the complete weak response of
[WeakHistory](WeakHistory.lean). In each directed bond the source
derivative acts on both area factors. The chart contributes minus one
half of the lateral difference and the current contributes minus 1/361.
Thus layerRate is 722 times the derivative of the corresponding current
coefficient. The common zero-source term vanishes by the exact stationary
control. The two nested weak limits transfer a strict coefficient sign
to finite positive releases. No time averaging or refitting is involved.

[FourthTable](FourthTable.lean) checks each integer row with the kernel
and uses the Lensing greenOrder theorem to compare the spatial sums
at all separations in scope. The input bounds are scaled by 10^20.
The initial current uses the existing first_bound result and is at
most 24.65 times the central Green difference in these units.
[FoldSecond](FoldSecond.lean) proves the entire lo3 column bound
for n at least 2. Reflection and zero support leave 12 representatives.
Their C19 weight sums give six distinct cases. Each bounds the local
Green difference and its contribution to the home coefficient separately.
The signed home shares sum to at least the original table floor.
The proof keeps the original integer endpoints. No external certificate
or simulated trajectory is assumed.

[BiasFloor](BiasFloor.lean) uses the exact neighbor budget of 26 times
the home gap to get a conservative lower bound of -43 times the home
gap on layerRate n 2. The first rate exceeds 24.5 times that gap.
[FirstMean](FirstMean.lean) transfers the strict comparison into the
same small positive source and probe amplitude neighborhood as overshoot.
With D = X2 - X0 > 0, the result is

    D/20 < X0 - X3 < 0.8 D
    X0 < (X0 + X1 + X2 + X3)/4

This is a mean of four positions at equal lattice intervals. A mean
velocity over the same interval has the opposite sign because X3 < X0.
Neither statement settles a long-time bias or an observer's clock average.

[RateSupport](RateSupport.lean) proves finite support and an absent area
component at every order of the weak response. [NativeSum](NativeSum.lean)
accounts for both endpoints by reversing directed bonds. The exact
two-hop list in [RadiusTwo](RadiusTwo.lean) has 126 sites. The 55 pairs
cover all off-plane sites. The full sum retains the 16 plane sites.
Certificate.reading_of_last isolates the lo4 inequality for that sum.
The signed interval derivation below reduces it to integer comparisons.

[SourceJet](SourceJet.lean) pairs each complex value with its source
derivative. [AdvanceJet](AdvanceJet.lean) proves that the differentiated
update follows the native rows, retaining the fifth-power restoring
force and full spring. [ThirdFormula](ThirdFormula.lean) identifies
the exact current with the resulting sum. [JetSeeds](JetSeeds.lean)
derives both starting layers off the source. [RemoveBath](RemoveBath.lean)
and [JetShells](JetShells.lean) prove the harmonic subtraction used
below, including the vanishing of extra2 off the pair and extra3 off
the first ring away from the source. Only the value and first variation
are subtracted in that calculation. The physical fields are unchanged.

### Signed fourth coefficient

The arithmetic premise of `LeanNewton.Weak.Drift.Certificate.Cert.window`
is `checkAll = true`, a closed Boolean
on the fixed tables, independent of n, source and amplitude.

1. [SignedIntervals](SignedIntervals.lean) checks outward rounding on a
   10^20 integer grid. [OddLinear](OddLinear.lean) represents the difference
   of two reflected source derivatives as a sum over the 55 Green gaps.
   It preserves a common field value at zero source. Bounds are taken on
   the coefficients, without bounding a small difference by two large
   independent Green values.
2. [SignedBasis](SignedBasis.lean) gives each site its signed coefficient.
   Sites on the mirror plane have zero initial difference.
   [SignedSeeds](SignedSeeds.lean) derives the coefficients from the two
   native starting layers. [SignedClock](SignedClock.lean) handles the
   case where the outer spring reaches the source at separation three.
   Locality and the running clock remove the unperturbed axial background
   even there. This avoids assuming the off-source rotor law at the source.
3. [SignedStencil](SignedStencil.lean) transports the enclosures through
   both action-derived updates with all 18 directed neighbors.
   [SignedSum](SignedSum.lean) proves that the derivative at both ends
   gives the reflected sum, including the factor of two. The entire
   sum occurs before the final coefficient comparison.
4. [SignedTransfer](SignedTransfer.lean) uses the positive Green gaps to
   prove the requested third bound from the finite checks. [SignedCache](SignedCache.lean)
   proves equivalence with the version that shares field and neighbor
   evaluations. [SignedWindow](SignedWindow.lean) then combines both
   estimates on one preparation. With D = X2 - X0, the conclusion is
   X4 - X0 > 2D and mean(X0,...,X4) - X0 > 0.44D. The second inequality
   uses the earlier 80% overshoot bound. It concerns equal lattice
   intervals. It does not establish a long-time drift.

[CheckFourth.lean](../CheckFourth.lean) runs the Boolean independently.
The kernel proof below discharges the arithmetic premise without
importing the result of this executable check.

### Kernel verification of the 55 rows

[FiniteJet](FiniteJet.lean) proves that restricting each field jet to
one Green coordinate commutes with the full differentiated stencil.
[KernelReplay](KernelReplay.lean) constructs equality proofs for the
projected fields using the original interval arithmetic. The term
generator is untrusted. Every claimed numerical equality must reduce
in the kernel. [KernelPush](KernelPush.lean) proves the entire shared
neighbor table on the ordered list of 126 sites, including the zero
region beyond the support. [KernelColumns](KernelColumns.lean)
proves the resulting dot product is the original coefficient.

The central row, four outer rows and the four KernelBatch modules
cover disjoint consecutive pieces. [KernelClosure](KernelClosure.lean)
joins them in the original order and discharges the Boolean in
`Cert.kernel_checked`. No generated CSV, native evaluation axiom or
simulation enters the proof.

[Persistent](Persistent.lean) uses both bounds on a single weak release
at n at least three. The inward mean exceeds 9% of D both for clock
weighted endpoints 2 and 3 and for endpoints 2 through 4. The fourth
weight is nonnegative. The proof does not require a strictly positive
fourth tick. The full signed excess center is measured in diagonal links.
Localization and nonnegative excess are established through layer three.

[Balance](Balance.lean) carries the highest-power argument to sums
of offsets over arbitrary finite sets of layers. At sufficiently small
positive source, all but countably many amplitudes avoid exact balance
on every such set containing a layer at or after two. This yields
arbitrarily small positive examples on the same release. If the
equal-layer running sum from layer two ever turns nonpositive after
four, the later offsets must sum to less than -2.2 D. See
[LaterBias](LaterBias.lean). A discrete sum can cross zero without
being exactly zero. The signs of later sums, the infinite-time mean
and sustained attraction remain open.

### Persistence of the clock-weighted mean

Let X be the full signed excess center in the inward chart, D = X(2) - X(0)
and w(j) the off-pair detector tick at endpoint j. The statistic in
[LongWindow](LongWindow.lean) is

```
R(k) = sum[j=2..k+2] w(j) (X(j)-X(0)) / sum[j=2..k+2] w(j).
```

The early theorem gives R(0), R(1), R(2) > 0.09 D, despite X(3) < X(0).
The denominator is positive at every horizon even if a later tick vanishes.
The external chart measures positions. Only the weighting uses a material
clock. A positive R does not imply a positive velocity or acceleration.

[fixed_probe_barrier](ClockLoss.lean) applies to one arbitrarily
weak release selected by same_probe. It retains the earlier noncancellation
property. Define L(j) = max(0, X(4) - X(j)). For r at most 0.09, a drop
of R to r D or below at endpoint M >= 4 requires

```
sum[j=4..M] w(j) L(j)^2 > ((2-r) D)^2 sum[j=4..M] w(j).
```

Thus to erase the bias completely the root-mean-square outward setback
relative to layer four has to exceed 2 D. The proof uses the full signed
area interference after layer four, so opposite currents cancel before
the outward part is taken. The theorem is stated in current units.
MirrorWindow.window multiplies both displacements by 152 times the same
positive load, which cancels from the comparison. The bound is necessary
for failure. Exceeding it alone does not establish failure.

[UniformWindow](UniformWindow.lean) proves a second route for a fixed
source. On a closed positive band of weak amplitudes, a single amplitude
with R(k) >= r D for every k exists exactly when every finite prefix can
meet all its margins simultaneously within that band. Compactness and
continuity carry the finite witnesses to one launch. The band cannot
shrink toward zero. A positive r gives a uniform margin. Taking r = 0
here gives only nonnegativity.

[PrefixRate](PrefixRate.lean) and [ClockStencil](ClockStencil.lean) prove
an analytic sign test on every fixed finite window. Divide out the squared
probe amplitude first, then take the source slope. The clock enters at
its actual zero-source value because the unforced displacement vanishes.
The test keeps both bond endpoints and all causal sites. A negative
coefficient at r = 0 would prove reversal for sufficiently weak launches.
A zero coefficient is inconclusive. Even strict positivity at every fixed
horizon would still require controlling how the weak neighborhood depends
on that horizon.

**Independent calculation outside Lean.** Run
`python -B Companion/prefix_coefficients.py` from the repository root.
This contracts symbolic first derivatives in odd Green differences with
outward-rounded integer intervals. It uses the input enclosures from
SignedInputs, removes the harmonic background only from the spring and
checks overlap with the earlier three coefficient tables. No finite source
strength, trajectory or sampled Green values enter. For the radius-six
calculation require n >= 7 so the stencil excludes the origin. In the
9% comparison only the home column changes. The omitted factor in each
clock is common and strictly positive.

| Endpoint | Independent columns | 9% weighted slope check |
| --- | ---: | --- |
| 3 | 12 | Mixed signs, use the existing detector proof |
| 4 | 55 | Positive, also covered by the existing kernel proof |
| 5 | 148 | Positive, also checked in Lean by Cert.checks3 |
| 6 | 313 | Cumulative sign checked by Cert.checks4 despite a negative home current coefficient |
| 7 | 568 | Positive in the external calculation |
| 8 | 935 | Nonnegative lower bounds with a strictly positive home bound |

Layer eight is a candidate extension. The mapping from the later interval
tables to stencilScore is **not** kernel verified. No all-time bound on
lossSq or uniform positive amplitude band satisfying every prefix has
been established. Localization past layer three is separate.

### Signed response on larger shells

The theorem [bias_through](RadiusMotion.lean) works for a fixed finite
horizon N + 2 with N < n and n >= 3. For every sufficiently small
positive source it selects a single arbitrarily weak positive probe.
It retains the original freely evolving history, the same early
localization and leakage conclusions, and the same noncancellation
property as [same_probe](Persistent.lean).

The result is **conditional** on `checkCols j = true` for j from 3 to N.
No comparison is required for N = 2. The original 55 kernel checks supply
that case. For each passing later radius the displacement at the
corresponding endpoint exceeds twice the first inward displacement D.
The running mean exceeds 0.09 D through every endpoint in the window.
Individual current increments can have either sign.

1. [RadiusExterior](RadiusExterior.lean) proves by two-step locality that
   the unperturbed axial clock survives outside the expanding support of
   the zero-amplitude response. This includes exterior sites at the source.
   The inner region avoids the origin by the bound N < n. The raw spring
   acts on all neighbors. The proof uses harmonicity to subtract the
   untouched radial term only where it is justified.
2. [RadiusAlgebra](RadiusAlgebra.lean), [RadiusSeeds](RadiusSeeds.lean)
   and [RadiusLayers](RadiusLayers.lean) generalize the earlier interval
   witness to a variable reflected basis. They reuse the existing complex
   interval operations, two-field jet update and directed C19 forces.
3. [RadiusFlux](RadiusFlux.lean) and [RadiusSum](RadiusSum.lean) pair
   the reflected sites and retain the derivative at both bond endpoints.
   [RadiusCache](RadiusCache.lean) proves the cached expressions equal
   the original ones. Missing keys fall back to the original expression.
4. [RadiusMargin](RadiusMargin.lean) subtracts **twice** the initial
   response from the accumulated response. All other columns need a
   nonnegative lower bound. The home column must be strictly positive.
   Strict Green ordering then proves the net sign. This is a sufficient
   test. Failure of an individual column would not prove outward bias.
5. [RadiusMotion](RadiusMotion.lean) transfers each strict slope back
   to the nonlinear fields, intersects the finitely many neighborhoods
   and applies the material clock. No assumption of equal ticks enters.

The independent symbolic check in `prefix_coefficients.py` now reports
the stronger endpoint test as well as the original clock test. At
endpoints 5, 6, 7 and 8 the respective home-column margins are above
37.37, 10.83, 156.97 and 159.37 in the script's derivative convention.
Every other lower endpoint is nonnegative. These are coefficients,
not positions or measured velocities.

The standalone [CheckFifth](../CheckFifth.lean) runs the 148 comparisons
in the Lean interpreter. The explicit cache implementation passed at
layer five with 148 representatives in about 12 minutes including startup
on this machine. The tested evaluator definitions were compared to the
retained ones after renaming. This command does not construct a kernel
proof. The kernel proof below is independent of that run.
Direct reduction exhausted memory at both 4200 and 8300 MB. The staged
[FifthReplay](FifthReplay.lean) instead retains all four entries of
the previous response, applies the full neighbor stencil, and lets
the kernel check the resulting equalities. [FifthHome](FifthHome.lean)
proves the first site and input combination this way.
[FifthField](FifthField.lean) then proves that for n >= 4 and sufficiently
weak positive source and probe, the imaginary part of component 1
(zero-based) of the actual home area at layer five is below minus the
probe amplitude. This is a nonzero local orientation result. A signed
current needs the neighbor contraction and a full displacement needs
the sum over all sites.

### Fifth endpoint on the same release

[Through5](Through5.lean) discharges `checkCols 3 = true` and instantiates
`bias_through` as `bias_layer5`. For every n >= 4 and every leakage budget
epsilon > 0, for all sufficiently small positive sources there are arbitrarily
weak positive probes on that source whose single release has all the listed
properties. With D the first inward displacement, the signed center is
outside its initial position at 3, then more than 2D inward at 4 and 5.
The material-clock means from 2 through each endpoint up to 5 exceed
0.09D. The center includes the full signed excess, including the surrounding
response. No new late-time nonnegativity or localization follows.

[BatchGeometry](BatchGeometry.lean) proves a compact membership table
reproduces list deduplication. [BatchRules](BatchRules.lean) checks the
domain on which each projected computation can be reused. [BatchDot](BatchDot.lean)
requires zero slope to omit a contribution. The 330 sites supply 148
representative columns. Seven modules certify disjoint half-open ranges
[0,12), [12,48), [48,96), [96,109), [109,122), [122,135), [135,148).
[BatchJoin](BatchJoin.lean) checks coverage against the original filtered
shell. Each generated equality goes through the kernel.

### Sixth endpoint and robustness

[Through6](../ProofParts/Through6.lean) combines [the first twelve
columns](Batch4A.lean) and 26 further batches. Lean checks the entire
ordered list of 313 representatives and its contraction on 682 sites.
The original existential theorem retains the additional noncancellation
property. [BandBias](BandBias.lean) establishes a different quantifier
for the motion and clock inequalities. Fix n >= 5 and a positive leakage
budget. For each sufficiently weak positive source there is a positive
cutoff. Every positive probe amplitude below it has these properties
on one free v40.5 history, with D its own first inward displacement.

* The layer-three outward overshoot is strictly between D/20 and 0.8D.
* At four, five and six the signed center lies more than 2D inward of
  the initial position. Successive positions need not increase.
* Each mean starting at two and ending at two through six exceeds 0.09D,
  weighted by readings from the material clock. The chart is still in
  lattice coordinates. This does not prove late localization or a
  continuum inverse-square force.

The proof intersects finitely many neighborhoods before choosing the
amplitude. It gives no numerical cutoff and makes no claim that every
amplitude avoids all exact cancellations on arbitrary finite subsets.

### One release for concentration, initial acceleration and inward bias

[JointRelease](JointRelease.lean) combines the estimates. Choose a positive
concentration tolerance, a positive error tolerance on the normalized
acceleration and any finite concentration horizon N. At sufficiently
large diagonal index n and then sufficiently small positive source s,
`common_six` supplies one positive amplitude cutoff. Every smaller positive
amplitude gives the following on a single freely evolving history.

* [Concentration](Concentration.lean) proves that both original sites have
  positive excess through max(N,6). Write Q for the conserved total, and
  E for the sum over exterior sites of absolute excess times one plus
  absolute inward distance from the original outer site in diagonal links.
  E stays below the concentration tolerance times Q. The signed changes
  scale as a squared times a continuous function of a squared. Beyond the
  causal support the excess vanishes exactly. The cutoff can shrink with N.
* [FiniteFall](FiniteFall.lean) bounds the difference between
  r² √2 A(s,a)/(s a²) and 2 F(1) Γ M by the chosen error. This follows
  from exact amplitude factorization and the source derivative at zero.
  The source threshold can depend on n. The raw acceleration A depends
  on the preparation. Only the clock is material, the distance is a chart.
* [PairBudget](PairBudget.lean) splits Q times the displacement into
  inner-site gain G and the signed exterior first moment, bounded by E.
  At the first inward reading the inner site has gained charge and E is
  exactly zero. The mean displacement weighted by the perturbed clock stays inward
  through layer six, despite the layer-three reversal. At a later cutoff
  with nonpositive mean, the sum of tick times (E minus G) after layer
  six must exceed 0.09 D times Q times the accumulated clock through six.
  For any b whose product with the additional clock time is at most this
  reserve, some later positive tick must have E minus G greater than b.

`persistent_release` additionally selects arbitrarily weak amplitudes with
no exact cancellation on any finite unweighted subset containing a layer
from two onward. This selection does not prove that every clock-weighted
mean stays positive. Bounding leakage relative to Q alone cannot settle
that question, since the first displacement D also shrinks with amplitude.
Concentration near the two launch sites does not prove translation of an
intact body. The prefix in `joint_through` can be extended with checked columns.

### Is there a gain on every complete oscillation?

[CycleRelease](CycleRelease.lean) uses `common_six` and `no_repeat` on the
same history. For fixed tolerances and finite concentration horizon,
sufficiently large n, then a sufficiently small positive source, it selects
an arbitrarily weak positive probe. It keeps every site in the causal
support. With inward chart position X, a turn is a strict local maximum at
a layer p ≥ 2. A cycle joins consecutive turns. No period is supplied.
Positions use diagonal links and the turn order uses committed layers.
Neither a physical ruler nor a constant observer-clock period is assumed.

[FirstCycle](FirstCycle.lean) proves the first maximum is at layer 2.
The outward move to layer 3 is followed by an inward move more than
1.5 times as large. Either the center continues strictly inward from
layer 3 onward or the **next** maximum is more than 2D inward from launch,
where D is the first inward displacement. Thus the first completed cycle
gains more than D whenever it completes. A second maximum is not assumed
to exist and the first rebound alone does not prove there are many cycles.

[CycleLaw](CycleLaw.lean) uses the full reflected area current J and
conserved positive excess Q. Its scalar R is only a diagnostic.

    J(k) = 152 Q (X(k+1) - X(k))
    R(0) = 0
    R(k+1) = max(0, R(k) - J(k))
    R(k) = 152 Q (max_{0 ≤ i ≤ k} X(i) - X(k))

The final identity is proved by induction. Under the no-repeat property,
every consecutive peak advances if and only if, whenever 0 < J(k) < R(k),
the next current is nonnegative. A partial recovery has to continue.
A failed cycle has a strictly lower later peak, and there must be a
premature reversal somewhere on that history. This equivalence leaves
the actual later sign open. It does not use the sign of a running average.

[CycleCapacity](CycleCapacity.lean) gives a constraint that applies even
if the sign problem is solved. Positive original inner charge and positive
remaining outer charge imply Q (X(k) - X(0) - 1) < E(k) with E defined
above. Consequently, with infinitely many improving turns and a uniform
bound on leakage around the original sites, the individual gains tend to
zero. Persistent steps bounded away from zero require leaving that regime.
A translating body need not stay near its launch sites.

[CycleField](CycleField.lean) gives a sufficient estimate that can be
stated directly on two committed layers. Let f be the next oriented area
W from the unmodified v40.5 update, g the current W multiplied everywhere
by a single comparison factor z in the complex numbers, and C the C19
weighted square cost of PairReflection on the enlarged support. Then

    (361 (J(k+1) − |z|² J(k)) / 2)² ≤ C(f−g) C(f+g).

This uses the bilinear pairing with both bond orientations. The proof
first enlarges the earlier summation region using charge continuity.
When 0 < J(k) < R(k), it would suffice to find some z with

    C(f−g) C(f+g) ≤ (361 |z|² J(k) / 2)².

Such a z need only exist at partial rebounds. It never enters the
evolution. This sufficient estimate is **open** on the weak history.
The exact signed test above still applies if the estimate is too loose.

[CycleControl](CycleControl.lean) checks the logic of relying solely
on successive endpoint bounds. The sequence beginning 0, 0, 1, −1/2,
5, 3, 4 and followed by 2 + 1/k has distinct positions after initial
rest, every position from layer four exceeds 2D, and all equally weighted
means from layer two exceed 0.09D. Yet the peak at six is lower than
the peak at four. This is a counterexample to that inference alone,
with no claim that it solves the field equations. The actual v40.5
clock uses variable weights. The cycle proof does not substitute equal ticks.

### Comparing successive inward excursions

[PeakOrder](PeakOrder.lean) tests the entire evolved support. For any
amplitude on the stated bath with positive excess charge, the current
continuation rule fails exactly when some earlier reading exceeds a peak
reached after an inward step. The equivalence permits ties. For histories
without repeats after rest, the previous cycle theorem also equates this
failure with a decrease between successive peaks.

The comparison uses source derivatives on the physical Green profile.
For fixed positive n, each strict comparison of two derivatives persists
for sufficiently small positive source s, then sufficiently small positive
amplitude a. A strict lower peak in the derivative sequence would refute
the rule for the nonlinear family. The weak neighborhood can depend on
the pair of readings. Intersecting infinitely many such neighborhoods
does not give a fixed positive launch.

[ClimbCheck](ClimbCheck.lean) extracts the proof of the last contraction
from the existing interval calculation. [ClimbRows](ClimbRows.lean)
assembles the 148 reflected columns from five batches, using the two proved
mirror maps. The first three batches use 18, 9 and 12 direct representatives
and the last two use 5 and 6. A missing representative fails assembly.
[PeakRelease](PeakRelease.lean) combines this result with the same
arbitrarily weak joint release. Its fifth position is strictly inward of
its fourth position. The first possible lower peak is consequently at
layer 7, which would require the outward reading at 8. This rules out
the early lower peak in the logical control above for the actual release.

[PeakBudget](PeakBudget.lean) permits adverse contributions in a two-step
comparison. If the negative coefficients cost at most the C19 weights on
the direct neighbors and every more distant coefficient is nonnegative,
their total cost is at most 26 times the home Green difference G. The
factor 26 comes from the absolute reflected Green sum, not a stencil change.
A home coefficient above 26 then suffices. This uses the native Green
identity, without assigning a gradient or approximating it as uniform.

Run `python -B Companion/peak_coefficients.py` for the separate integer
interval diagnostic. For the change from 5 to 7 the adverse columns are
two faces and five edges. The central coefficient exceeds 119.59, leaving
more than 93.59 times G on the source-derivative scale before conversion
to a position. This finite calculation is outside Lean's kernel. The
existing layer-7 endpoint test compares with twice the initial shift and
does not certify the 5-to-7 difference. Even a certified comparison of
5 and 7 would leave the all-time claim open.

### Checking the two increments together

Run from the Newton checkout after building the companion. The radius-five
endpoint jobs and their receipts live under `.lake/next-kernel`. Keep them.
The endpoint worker and this checker have separate output names. This
checker only uses completed endpoint objects.

```sh
python -B -X utf8 Companion/rebound_seven.py
python -B -X utf8 Companion/rebound_seven.py --assemble
```

The first command takes a snapshot of the already checked ranges. The second
also demands complete coverage and builds the final theorem. Both reuse
previously completed checks. The grouped ranges report input files visited.
Only the assembled theorem checks every required column. Use the progress
log and `Rebound*.log` files to distinguish completed checks from estimates.

* [SevenReplay](SevenReplay.lean) reads the proof term for each independent
  endpoint. It extracts the last two contraction equalities from the
  nested additions. The kernel rechecks those proofs against the site and
  layer indices in [SevenBound](SevenBound.lean). The cumulative inequality
  by itself would be insufficient.
* Paid requires a nonnegative lower bound or an identified C19 neighbor
  whose weight pays for the loss. The origin needs more than 26 units.
  The budget is a single bound for all adverse columns together.
  The kernel checks both reflections, the filtered list of sites, and
  the conversion from integer intervals to real inequalities.
* [SevenJoint](SevenJoint.lean) retains one fixed choice of amplitude
  throughout the measurements. The result is conditional on the complete
  column certificate. The staged assembly in [Seventh.lean.in](Seventh.lean.in)
  must produce `paid_all_seven`, `seventh_inward` and `seventh_release`
  and their axiom reports before this condition is discharged. The output
  is `ProofParts/ReboundSeven.lean` in the checked staging tree.
  A failure at an eighth-layer peak would require the ninth reading.
  This procedure does not establish permanent inward acceleration.

### Continue the kernel proofs

The owner verification rebuilds the sources in ../ProofParts through
layer six. Later intervals are staged under
`.lake/next-kernel/checked/ProofParts`. Only a successful assembled
theorem certifies a whole new endpoint. Use the same batch sizes on
restart. Completed intervals with current dependencies are reused.
The progress log records starts, failures and completions separately.
An empty temporary object is never a completed proof.

```sh
python -B Companion/next_batches.py 4 12 313 --through-eight
```

#### Reflections and sparse certificates

For a complete layer-seven or layer-eight assembly the driver now
uses [fast_batches.py](fast_batches.py). It accepts existing direct
batches and fills uncovered intervals. Individual range commands
without assembly retain the original direct checker for comparisons
on an empty interval. Do not mix a partial manual range with an
existing interval. To test the scheduler use
`python -B Companion/test_fast_batches.py` from the repository root.

[BatchMirror](BatchMirror.lean) proves that the two maps
`(x,y,z) -> (-x,y,z)` and `(x,y,z) -> (x,-z,-y)` preserve the two
launch points, the mirror pairing, every shell, the weighted C19
stencil and the signed diagonal jump. The inner induction uses both
previous layers. Addition of integer endpoints permits reordered
sums. Products and their rounding remain in their original order.
Thus `coeff_mirror` is an equality of full intervals for each layer,
and `pass_mirror` transfers the original test including strictness
at the origin. There are 172 classes among 568 columns and 275 among
935. Concurrent tasks may still do some duplicate arithmetic.
The Python planner picks imports only. Lean checks the actual point
in each use of `next_row` and the complete ordered list at assembly.

[BatchTrace](BatchTrace.lean) traces required dependencies backward
from nonzero measurement weights, then checks them forward with the
original transition proofs. This is dependency analysis, not a new
adjoint evolution or a change to the equations. A zero weight must
be proved by `dot_no_push`. Blocks of up to 24 sites share a proof
that they contribute zero outside the union of their dependency masks.
A missing dependency still has to satisfy `cell_step` and the original
contraction equalities. Quiet tables for higher radii import the
lower tables to avoid duplicate declarations.

On December 20 the two layer-seven benchmark ranges [0,6) and
[240,246) took 24.3 and 48.4 seconds versus earlier direct runs of
61.2 and 150.3 seconds respectively. The second test reused [234,240).
The shared quiet table cost 16.9 seconds once. Load varied between
runs. Neither comparison is a full-layer timing or a new endpoint.

On Windows the optional second worker runs alongside the default
through-eight command. Start it once in another terminal.

```sh
python -B Companion/parallel_batches.py
```

The helper reads the forward job's checked weights and quiet table and works from the
last interval backward, with six batches of clearance. Each independent
Lean process checks the same generated source in a private directory.
The worker checks available memory and disk before each launch. It
leaves oversized batches to the forward job. See
`.lake/next-kernel/reverse/progress.log` for helper progress. Only
entries marked `published` there enter the shared local checked cache.
The forward job checks source and dependency freshness before reuse.
It alone runs `join_checked` and assembles the endpoint. No helper is
required for correctness. The helper waits for the next weight table
between horizons, so use it with the complete through-eight command.

To run the pending horizons separately, in order, use

```sh
python -B Companion/next_batches.py 5 0 568 --size 6 --assemble
python -B Companion/next_batches.py 6 0 935 --size 3 --assemble
```

The finite-window selection cannot be iterated to claim an infinite
result for a fixed amplitude or a fixed source separation.

### Independent arithmetic checks

Both the cached check and the [direct evaluator](../FourthRows.lean)
passed 55 of 55 comparisons. Materializing the intermediate tables
reduced the local command time from about nine minutes for the direct
row report to about 52 seconds for CheckFourth. These are executable
checks on the same machine. The time does not estimate kernel cost.
[Recorded integer endpoints](fourth_rows.csv) use the original factor of
10^20. The smallest positive margin was 4458785500 at (0,-2,-2).
At the central site the lower endpoint is 8292317174712202562690
against 8244765590743409224156. These are coefficient bounds, not
positions. The CSV is a record only. No theorem reads it as input.
Run the direct evaluator in the same Lean environment as CheckFourth
to reproduce the rows. Its columns are offset, computed lower endpoint,
required lower endpoint and signed margin.

### How to reproduce the external calculation

Run `python -B Companion/fourth_coefficients.py`. This is polynomial
differentiation at zero source, with no simulated field histories.
The script verifies every integer endpoint in the Lean table. It uses
the rational input boxes of [Constants](Constants.lean), including the
rotor and release derivatives from [RotorRate](RotorRate.lean).
It rounds each product outwards on an integer grid. Addition and
subtraction are exact on that grid.

At z = a^2 = 0 in the reduced variables, the fields have components
Psi = (v,0,p) and chi = (u,0,c). Only W[1] = u p - c v survives.
Write L for the weighted sum of center minus neighbor, t = 1/361,
h = 3/19^8, m = 2 - t (|p|^2 + h (|c|^2 - 361)^5) and
b = 2 - t (|p|^2 + |c|^2). Direct substitution into rows gives

    p' = b p - p_old
    c' = m c - c_old - 2t Lc
    u' = m u - u_old - 2t Lu - 2t^2 conjugate(p) LW
    v' = b v - v_old + 2t^2 conjugate(c) LW

Primes in this display denote the next layer. The script expands the
middle, third and fourth area expressions in the algebra of constants
and first source derivatives. Products discard degree two and above
only in that derivative calculation. The initial axial values and
derivatives come from mp, mc, first_rate and supp_rate. Away from the
source, L annihilates a constant plus a multiple of the Green function.
This permits removal of the undisturbed axial part from Lc at layers
two and three only to first order. Both the local well and spring
remain in the calculation.

The two initial sites give 30 sites after one enlargement and 126
after two. The area vanishes outside each respective support. Reflection
on offsets sends (x,y,z) to (x,z+1,y-1). The origin in offset coordinates
is the inner site. Reflection fixes 16 sites and pairs the other 110.
For each pair write g_i = K(i) - K(reflect i), choosing y ≤ z.
All 55 g_i are positive. At zero source the area is reflection even.
Differentiation and subtraction of the reflected formula replace K by
g. Reversing a bond doubles the first endpoint term and averaging over
reflection cancels that factor of two. The resulting contribution is

    sum_i sum_j w_ij (lateral(j)-lateral(i)) Im(conjugate(dW_i[g]) W_j).

The second computation in directed_check retains both differentiated
endpoints and checks interval overlap after the factor of two. The
central coefficient intervals of the three successive contributions,
rounded outwards for display, are [24.623,24.625], [-37.199,-37.040]
and [82.447,83.439]. The later two together exceed the first even
before adding the positive combined contributions of the other rows.

The separate shell check finds positive leading excess increments
summed through layer four at all 28 first-ring and 96 second-ring
sites. Its output is independent arithmetic evidence. The original sitewise
nonnegativity guarantee stops at layer three. Absolute leakage has the
separate finite-window guarantee above.

## Reproduce locally

Run the Newton owner audit first. With the sibling LeanLensingDerivation
provider built, execute from the Newton checkout

```sh
python -B Companion/verify.py --packages=.lake/package-overrides.json
```

The verifier builds the companion modules sequentially with one Lean
worker. The numeric batches need several GiB of free memory. A 4200 MB
Lean memory cap failed on the shared table. The 8300 MB cap passed.
The proof needs no precomputed numerical files.
The standalone library needs only its normal pinned dependencies. This additional
proof currently requires an unpublished Lensing working tree at base
`284352eb7b57443b422104886e9e9c8839aa8028`. That base alone is insufficient.
The verifier checks the content fingerprint of the 458 imported Lensing
source modules, its Lake files and toolchain, then compiles and audits the
consumer. It uses the already built provider objects. It does not rebuild
or publish the provider. Before distribution, replace the local path by a
reviewed published pin and verify from a clean checkout.

Primary dependencies include LightDeflection.Matter.dynamics, sourceSlope,
inwardRelease, chargePair, sourceFreePush, controlTest and sameStart,
LightDeflection.Release.outwardRadial and radialSize, and the pinned
Gravity measured_point_response. The existing Release.bandLimit is a
separate band average. The new adjacent-site proof uses the rescaled
integral and majorant from LeanGravityDerivation, opened with the
Batteries OpenPrivate tactic at the pinned version.
