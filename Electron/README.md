# GR-MOTION — release from the free electron sector

The target is acceleration of the center of a localized electron relative
to a matched control. A change of current on a single bond is a diagnostic.
The [v40.5 equations and hashes](../FRAMEWORK.md) are unchanged.

## What was checked

1. [Rest](Rest.lean) uses the positive-frequency Dirac rest state from
   FieldBridge. Its Dirac density is 4, all three spatial currents vanish,
   and its native phase density is -19. This sign follows from the
   exp(-i E t) convention. It does not measure electric charge. The
   centered recurrence with time step 1/19 at zero momentum has the unit
   root with real part 1/2 and negative imaginary part. The original
   collective release used the other time orientation and the populated
   local load. Even with zero source strength that load differs from 361.
2. [Spectrum](Spectrum.lean) uses the actual C19 positive branch from
   LeanDirac. Its squared energy is 361 plus the C19 transport symbol.
   For oscillatory modes below the centered stability threshold the
   forward root has negative imaginary part and real part
   1 - E(k)^2 / (2 * 19^2). By restOnly, within the fundamental momentum
   box a nonzero coefficient can use the vacuum rest multiplier on the
   positive branch only at zero momentum. The axial Nyquist example has
   squared energy 409. This is a free-sector test. It does not diagonalize
   the coupled system around the populated background.
3. [Response](Response.lean) and [Far](Far.lean) test a specific proposed
   preparation. Restrict the transverse position of the rest state to
   two adjacent radial sites and their C19 neighborhoods. Use the same
   backward rest multiplier everywhere. All initial spatial currents
   vanish. Both fields then evolve by the unmodified coupled recurrence.
   Divide the first change of inward bond current by the release excess
   phase charge at the outer endpoint times the native step. This
   signed normalization matters. The response vanishes without a source.
   For small positive probe amplitude, then sufficiently large distance,
   then sufficiently weak positive source, this local reading is positive.
   Its derivative at zero source scales as inverse squared lattice radius.
   Its weak-amplitude coefficient differs from the earlier tuned result.
4. [Boundary](Boundary.lean) shows why that reading cannot establish free
   fall. At any unoccupied site touching a nonnegative real envelope with
   a positive neighbor, the next transverse Psi and chi components have
   strictly positive and negative real parts respectively for weak sources,
   including zero source. The calculation includes both bond endpoints
   and all C19 weights. The packet can spread even without gravity.
   This proves neither a loss of total charge nor an outward acceleration.

   The theorem `Electron.inward` is the larger-dent result in its precise
   scope: the already-proved analytic `dclock`/1-r background produces a
   strictly positive directed response of the second packet for sufficiently
   small positive amplitude, sufficiently large separation, and sufficiently
   weak positive source. `Electron.inverseSquare` proves the corresponding
   far-field inverse-square scaling. This establishes that the probe is
   affected by the dent; it is not yet a theorem about the whole charge-center
   acceleration or a self-generated dent.

   Do not compose `Electron.inward` directly with
   `Wave.centerAcceleration_pos`: the former uses the `run`/`packet` bond
   preparation and one directed response, while the latter uses the `trial`
   history and the summed `kick` over the complete aperture. No theorem yet
   identifies those preparations or rules out cancellation from the other
   bonds. That compatibility lemma is the remaining whole-center gate.

## Momentum-dependent release

The new packet uses one native transverse polarization. The choice of a
point focus gives equal spectral weight across the full Fourier cube,
including short wavelengths. This tests the lattice theory directly.
It does not specify the physical size or spin of an interacting electron.

* [Fourier](Fourier.lean), [Modes](Modes.lean) and [Evolution](Evolution.lean)
  synthesize the two samples on the infinite lattice. For each momentum
  use the centered root z with negative imaginary part and real part
  1 - E(k)^2 / 722. At layer m the Fourier weight is conj(z) z^m.
  The average gives a unit point focus on layer 1. Layer 0 retains all
  spectral tails. The free recurrence holds for every layer.
* [Launch](Launch.lean) adds the samples to the populated source and
  releases both native fields. The added samples are independent of
  source strength. The observable is minus the excess native material
  phase charge, with the no-packet history at the same source subtracted.
  Its initial total is positive for every nonzero real amplitude a.
  On intervals 0 and 1 all of this charge is at the focus.
* [Control](Control.lean) proves exact inversion symmetry when the source
  strength is zero. The populated medium remains present. Its packet
  center stays at rest on every symmetric aperture for every layer.
* [Tail](Tail.lean), [Balance](Balance.lean) and [Impulse](Impulse.lean)
  handle the first possible displacement. At interval 2 the field tails
  still exist, but their mutual current vanishes outside the source and
  the one-hop focus region. One further C19 expansion contains the
  entire excess charge. For sufficiently weak sources, the infinite
  sum gives the same total and center as this finite calculation.
* [Recoil](Recoil.lean) proves that free-sector phasing does not persist
  on this background. At a neighbor i of focus o the real transverse
  departure from free propagation is
  a (2/361) links(o,i) [rad(s,i) rad(s,o)/361 - 1].
  The transverse chi response is also nonzero, even at zero source.
  Both follow from the same native update.
* [Skew](Skew.lean) compares two sites equally spaced about a single
  focus on the lattice diagonal. At the first update the outer minus
  inner real Psi component has a positive weak-source derivative for
  positive a at sufficiently large radii. Multiplication by the inner
  lattice radius squared gives a positive finite limit. The observable
  changes sign with a. It is a phase-sensitive field measurement.
* [Center](Center.lean) removes the zero-probe background current at
  every time by axial symmetry. It gives the exact second difference
  of the relative first moment on any aperture, with crossing currents
  retained. The whole-lattice identity needs summable first moments
  and the same conserved total at three consecutive intervals. Lean
  establishes those hypotheses through interval 2. Use nonzero a for
  a meaningful center. An aperture moment is normalized by the original
  total, even if some charge later leaves the aperture.

### Exact native motion bridge (proved)

`Center.centerAcceleration_ne_zero`, `Center.centerAcceleration_pos`, and
`Center.centerAcceleration_neg` close the kinematic implication that had
previously been left implicit. For a nonzero release amplitude, the exact
center second difference is the signed first moment of the native directed
C19 current divided by the positive excess charge. Therefore a nonzero
current moment gives nonzero center acceleration, and its sign is preserved.
This is a native v40.5 identity; it introduces no force, external potential,
projection, or simulation. It does **not** prove that the full interacting
electron packet supplies a nonzero or persistent-sign current moment, nor
does it by itself prove localization or Newtonian free fall.

### Background sensitivity (proved)

`Center.centerAcceleration_continuous` proves that the exact finite-layer
center acceleration is continuous in the live source/background parameter
`s`. Consequently, `positive_background_stable` and
`negative_background_stable` prove that a strict positive or negative center
acceleration persists under sufficiently small background changes. These are
local robustness results, not a sign selection theorem: the development still
needs one admissible background at which the full current moment has a proved
sign. A sign change between backgrounds must therefore pass through a zero;
the continuity result makes that dependence explicit without treating the
background as an external force.

The exact zero-source control is now explicit as well:
`zero_background_centerAcceleration` uses `Control.controlSymmetric` and
`Control.noDrift` to prove zero center acceleration on every reflection-closed
aperture at `s = 0`. Thus the attractive sign, if it exists, must be generated
by a nonzero background perturbation; it is not already present in the
source-free control.

## Step 3. Which parts of the current move the center?

Positive acceleration points toward the source along the (0,n,-n)
diagonal in link units. The numerator is the change in a signed charge
moment. It includes contributions outside the focus and both endpoints
of every relevant bond.

1. [Interference](Interference.lean) splits the area W at opposite sites
   into its average and half-difference about the focus. In the whole
   center calculation, average with average cancels. Half-difference
   with half-difference also cancels. Only cross terms survive. The
   reflection acts on both bond endpoints. It is an algebraic pairing
   of one history, with no assumption of symmetric evolution.
2. [Radial](Radial.lean) proves the exact radial acceleration from the
   change of that mixed current. The infinite sums require the charge
   and moment hypotheses of Center. Those are proved for the first
   acceleration. The calculation does not require absolute summability
   of each separate amplitude channel.
3. [HalfTurn](HalfTurn.lean) proves that changing the sign of the
   transverse release is an exact symmetry of both coupled updates.
   The entire native charge distribution is unchanged. The inverse-square
   slope in Skew reverses sign. Thus the sign of the real Psi difference
   by itself cannot determine the direction of motion.
4. [Fold](Fold.lean) and [Seven](Seven.lean) reduce the first full
   acceleration to seven weighted directions per site. Four of the
   eighteen have zero radial projection. The other fourteen pair under
   endpoint reversal. The finite domain includes the source, the focus
   neighborhood and their reflections. The proof establishes zero
   crossing current here. This boundary result is specific to release.
5. [PhasePair](PhasePair.lean) and [Extract](Extract.lean) identify
   where the Green difference actually enters the full center formula.
   The first acceleration is 19 times (pairTerm + balanceTerm) divided
   by the positive total for nonzero amplitude. The first term includes
   the Green difference between the inner and outer sites, multiplied
   by a phase-dependent factor from the live fields. The second includes
   the remaining components of that pair, chi recoil and all other links.
   Neither contribution was fitted or assigned a favorable sign.
6. [Epoch](Epoch.lean) sums the exact radial acceleration over a window
   from release. Intermediate current changes telescope. The mean has
   the sign of the final mixed current moment. This avoids an argument
   about the sign at each intermediate time. Computing that moment
   analytically and controlling localization are still required.
7. [Comparison](Comparison.lean) uses diagonal_gradient from the existing
   Green proof. It gives an equivalence for any admissible family of
   windows. Mean acceleration per unit source strength scales with
   inverse squared diagonal distance with coefficient green times k
   exactly when the normalized final mixed current tends to k. This
   does not establish existence, positivity or universality of k.

## Sign of the extracted inverse-square term

[FocusRows](FocusRows.lean) computes the central update using all 24
units of C19 weight. [PhaseCost](PhaseCost.lean) includes the transverse
chi response. The phase factor contains a quadrature whose zero-source,
zero-amplitude value is strictly negative. This follows from the order of
the two background phases and the positive imaginary part of the previous
packet at the focus. No sign assumption on a field current enters.

[PairDirection](PairDirection.lean) proves the following for sufficiently
small positive amplitude a. For a focus at diagonal n+1 let r be the
lattice radius at diagonal n. Take the weak positive source limit first.

    lim(s -> 0+) pairTerm(n,a,s)/s = lagScale(a) slopeAt(n,a)
    lim(n -> infinity) r^2 lagScale(a) slopeAt(n,a)
        = lagScale(a) amplitudeGain(a) < 0.

Hence for each sufficiently large n and sufficiently weak positive source
at that n, this part of the first acceleration points outward. The
coefficient 19 / total(a) multiplying it is positive. This is one product
in a decomposition of one reflected pair. Other terms on the same pair
and other bonds can contribute at the same order. In particular, dropping
the remaining terms cannot justify an inward first acceleration.

## What a sustained acceleration would require

[Budget](Budget.lean), [Parts](Parts.lean) and [LimitBound](LimitBound.lean)
bound the current using both endpoints of every bond. Reflecting the
sites preserves the summed squared area. The radial C19 sum of weighted
absolute projections is 10 after pairing. Bounded position tests and
dominated convergence justify summation by parts for the full first
moment. No restriction on field support or reflecting wall is imposed.

Let Q be the positive initial excess charge and let P(t) be the sum over
the lattice of ||chi wedge Psi||^2 at layer t+1. For a release measured
through t > 0, with the full charge and first moment conditions in
`recorded` and a finite P(t), [Duration](Duration.lean) proves

    |mean acceleration through t| <= 10 P(t) / (19 Q t).

Thus any positive mean of at least g requires P(t) >= 19 Q g t / 10.
For a single release with valid measurements at every time, sublinear
growth of P forces the mean acceleration to tend to zero. In particular,
a bounded P rules out a persistent positive lower bound proportional to
the inverse square of the *initial* distance. P is a field diagnostic.
We have no proof that the nonlinear evolution bounds it uniformly.

`Duration.sustainedAcceleration_requires_unboundedArea` packages this as a
necessary-condition theorem: any fixed release with a positive sustained
mean acceleration must have unbounded integrated area intensity. This is why
the current Lean development cannot honestly promote the conditional center
bridge to a theorem of persistent attraction without an additional native
growth/localization result.

This limit allows nonzero inward velocity, finite falls and a response
measured at changing distances. It does not imply oscillations, or decide
the joint limit of increasing distance and observation time.

## What remains

`WeakThreshold.lean` now packages the remaining first-acceleration sign gate
for the actual `pairTerm`/`balanceTerm` decomposition.  Given the already
proved `transferLimit`, a zero-source value for `balanceTerm`, and a genuine
`HasDerivAt` certificate for its complete weak-source response, Lean proves
the strict threshold whenever the combined slope is positive.  This is an
action-level interface, not a supplied force law.  The derivative certificate
and its positive combined coefficient are still open for the freely evolving
packet; no Newton closure is claimed until those hypotheses are derived.

The kinematic current-to-center implication is now proved by the three
`Center` theorems above. For the full first acceleration, firstThreshold
still requires balanceTerm to exceed the strictly positive quantity
-pairTerm in the regime above.
There is no estimate here deciding that inequality.
For sustained mean attraction, bound the same mixed current in meanSign
over growing windows, establish the required charge and moment bounds
beyond the first three intervals, and control spreading. The comparison
uses the starting radius. Motion over which that radius changes
appreciably needs a separate local-in-time comparison.

The free positive-frequency preparation is established in vacuum.
Selection of a coupled electron mode on this populated background
remains open. No independent radiation field was added to this trial.
Lengths and time here are lattice diagnostics. Internal clock and
ruler calibration and the relation to the Dirac probability center
remain separate questions.

## Verification

Run `python -B Electron/verify.py` from the Newton repository with the
compiled owner, collective and provider caches available. This runs the
owner and companion environment audits, builds the 32 electron modules and
audits all their declarations. It does not launch layer checks.

The workspace arrangement and pins are documented in [STAGES.md](../STAGES.md).
The companion cache supplies the Lensing matter primitives and the
full sibling LeanDiracDerivation build supplies FieldBridge and SpectralTails.
No optical deflection result is used as evidence of electron motion.
