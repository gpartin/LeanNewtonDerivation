# LeanNewtonDerivation

**Research paper:** [read the preprint](papers/LeanNewtonDerivation.pdf) ([citation and manuscript license](papers/README.md)) | [Zenodo DOI 10.5281/zenodo.25642127](https://doi.org/10.5281/zenodo.25642127).

Can a freely released material probe acquire the acceleration predicted by
the clock signal of a weak source? This is the **GR-MOTION** project in
[C19Workspace](https://github.com/gpartin/C19Workspace). Free fall remains open.

## Electron motion

[The electron packet](Electron/README.md) now uses the positive centered
phase at each momentum. Its excess charge starts at rest, and the
source-free control remains centered by symmetry. The first sourced
update produces inverse-square asymmetry in one field component.
Reversing the release sign reverses this asymmetry while the center
stays on the same trajectory. The exact motion test uses the current
between the even and odd parts of the area field. For weak far-field
release the [extracted inverse-square term](Electron/PairDirection.lean)
points outward. Its contribution alone leaves the full sign open.
The [time-average bound](Electron/Duration.lean) gives a necessary
condition for sustained acceleration.

## What Lean establishes

* [ObserverBridge](LeanNewtonDerivation/ObserverBridge.lean) imports the
  accepted optical-observer result from `LeanMetricDerivation` at the pinned
  commit `baecb6ed73140d018e817291b609d29e85c48594`. The reusable theorem
  `LeanNewton.Observer.opticalReadout` supplies the optical metric, interval
  law and speed-limit readout for a fixed background. This is an observer
  readout only. It does not add a force, change the v40.5 action, or identify
  the optical metric with material motion.

* [Phase](LeanNewtonDerivation/Phase.lean) reads the phase advance of the
  populated background directly from two adjacent native Ψ samples. At every
  exterior site its real part changes at first order by a positive constant
  times the relative clock deficit. Both readings belong to the same freely
  evolving point-source history.
* [Release](LeanNewtonDerivation/Release.lean) resolves two normalized samples
  into the two senses of local temporal rotation. A uniform reference phase
  produces an opposite component away from the source for sufficiently small
  nonzero strengths. Matching the local phase removes this component in the
  two-sample test. This does not select an eigenmode of a coupled moving packet.
* [Gradient](LeanNewtonDerivation/Gradient.lean) derives the outward slope
  of the weak clock deficit. For fixed physical radii r and r+b, the continuum
  slope is −ΓM/[r(r+b)]. As b decreases to zero it approaches **−ΓM/r²**.
  M is the first variation of source energy at the origin and Γ is the
  coefficient of the existing clock response in lattice normalization.
  The distance hypotheses are geometric. An inhabitant's material ruler
  and trajectory are still needed to interpret this as acceleration.
* [Adjacent](LeanNewtonDerivation/Adjacent.lean) proves the inverse-square
  limit for consecutive sites along a diagonal. The proof bounds the error
  after differencing the rescaled Fourier integrals. It uses no band average.
* The [local motion companion](Companion/README.md) applies this theorem to
  the actual initial acceleration of a two-site excess-charge center using
  a clock on the same evolving substrate. The unpushed reference preparation
  moves inward for weak positive sources. Other phase choices can suppress
  or reverse the response. At sufficiently large transverse amplitude the
  signed center speeds up for a second interval. The outer contribution
  becomes negative in that regime, so the center can misrepresent body motion.
  The companion uses unpublished Lensing work and has its own verification
  command.

[The collective preparation](Companion/README.md#collective-response-on-the-populated-background)
gives an inverse-square increase of inward material current on a
radial link in the weak limit. The [closed-surface proof](Companion/CollectiveShell.lean)
also finds positive net inward current changes around the source.
The observation windows can grow with the prepared region. Neither
result identifies that current with translation of a compact body.

[The post-release extension](Companion/FarMotion.lean) derives a positive
inverse-square coefficient for the first rebound per squared transverse
amplitude. Doubling that amplitude gives a ratio tending to four. The
actual response has no common positive coefficient in this weak limit.
See [the assumptions and order of limits](Companion/README.md).

For the weaker transverse release, Lean now proves the center starts at
rest and moves inward, with nonnegative excess at every site through
layer three. Only an arbitrarily small fraction reaches the neighboring
shell. For diagonal indices n ≥ 2 the second step is outward. [The net displacement proof](Companion/Overshoot.lean)
shows that the return carries the center past release by more than 5%
of the initial inward distance, even for arbitrarily small fractional
leakage. [FirstMean](Companion/FirstMean.lean) bounds that overshoot
strictly below 80% of the inward excursion. The mean of the four positions
at layers 0 through 3 lies inward, although the last position lies outward.
These are equally weighted lattice layers. Removing the source leaves the center fixed at every layer.
[The all-time comparison](Companion/NoReturn.lean) rules out
exact repeats of the signed center after initial rest except possibly
at a countable set of amplitudes for each sufficiently weak positive
source. The [sourced reflection bound](Companion/MirrorWindow.lean)
and [weak response](Companion/WeakHistory.lean) include the growing
exterior. The [fourth reading](Companion/README.md#fourth-reading-on-the-same-weak-release)
points inward again for n at least 3, more than twice as far from release
as the first inward move. [KernelClosure](Companion/KernelClosure.lean)
verifies all 55 integer inequalities in Lean.
See [verification scope](Companion/README.md#signed-fourth-coefficient).
Long-term drift and continuing material localization remain open.
The one-link case overlaps the source's site and is outside this sign proof.
See [stages and assumptions](STAGES.md) and the [unchanged v40.5 action](FRAMEWORK.md).

[The clock-weighted proof](Companion/ClockBias.lean) covers the first
two moving intervals. The nearby chi clock gives a mean inward offset
greater than 9% of the first inward excursion, even though the second
endpoint lies outside the starting position. This result is independent
of the fourth-layer calculations. [The extension](Companion/Persistent.lean)
retains the 9% bound through layer four. Positions include the surrounding
fields and use the diagonal lattice chart.

[The all-window result](Companion/Balance.lean) concerns equally spaced
samples. One can choose a single arbitrarily weak probe for which no
finite sum of offsets that includes a layer from two onward is exactly
zero. This permits negative sums as well as positive ones.

[The clock-weighted persistence test](Companion/README.md#persistence-of-the-clock-weighted-mean)
uses the full field current. Erasing the inward average requires a
clock-weighted root-mean-square setback from layer four larger than twice
the first inward excursion. Whether this happens remains open. Independent
symbolic coefficients favor persistence through layer eight for n >= 7.
[Layer six](ProofParts/Through6.lean) covers all 313 radius-four columns.
For n >= 5, the signed center first moves inward, reverses past its
starting point at layer three and returns more than twice the first
inward displacement at each of layers four, five and six.
[Amplitude robustness](Companion/BandBias.lean) proves these signs and
the positive prefix clock means throughout a small positive amplitude
interval at each sufficiently weak positive source. The interval may
depend on the source, separation, leakage budget and horizon.
[The variable-radius theorem](Companion/RadiusMotion.lean) now reduces
the later signs to finite integer comparisons at every added radius.
Its single-release guarantee applies within the chosen finite window.

[One common weak release](Companion/JointRelease.lean) combines the
through-six motion with an absolute leakage bound over any prescribed
finite horizon and an inverse-square estimate for the first acceleration
at small nonzero source strength. The concentration cutoff may shrink
with the horizon. The late sign still requires control of the inner-site
gain and the first moment outside the original pair. See the
[scope and quantifiers](Companion/README.md#one-release-for-concentration-initial-acceleration-and-inward-bias).

[Turning points](Companion/README.md#is-there-a-gain-on-every-complete-oscillation)
compare successive inward maxima. The first completed cycle must advance
if it completes. The all-cycle theorem identifies the exact condition on
the full native current. Its persistence on the weak release remains open.

## Reproduce

Use Lean 4.37.0 with the committed Lake manifest and Python 3.

```sh
lake exe cache get
python -B verify.py
```

From a pinned C19Workspace checkout with its shared packages configured, run
`python -X utf8 c19.py verify LeanNewtonDerivation` instead. Verification builds
every standalone library module and audits all local declarations for dependencies outside
the standard Lean foundations. The discovery workflow indexes published proofs.
The Lean verification command runs separately.

The [gravity proof](https://github.com/gpartin/LeanGravityDerivation/tree/dc0c63d353f2d241147eff7d3fd59e23cf5a8c4d)
provides the source and clock limit. [C19Core](https://github.com/gpartin/C19Core/tree/5c23753dadeb219dffe2400efdf8a5ca8737bae4)
provides the native variational dynamics, centered recurrence, and the
occupied-background contract, and the shared directed action flux. The audit and verification scripts adapt the
MIT-licensed gravity project tooling.

## Occupied-background contract

The Newton development now consumes C19Core at commit
`5c23753dadeb219dffe2400efdf8a5ca8737bae4`, which includes an action-level
certificate for a populated substrate. `LeanNewtonDerivation.OccupiedBackground`
repackages the existing two-field native state without adding a field or force.
It proves:

* positive native Ψ density implies `LeanDirac.OccupiedMatterBackground`;
* the existing positive-density point histories satisfy that contract; and
* at every occupied site, the v40.5 chi=19 reference configuration has a
  strictly positive derivative of the local action potential, exactly
  `19 * rho` for local matter density `rho`.

This is the precise meaning of “the system needs energy to work” here: matter
occupancy makes the chi reference nonstationary, so the native equations can
transfer energy into chi motion. It is not an external energy injection and it
does not by itself prove a center-of-charge acceleration or Newtonian gravity.
The full `pairTerm + balanceTerm` sign gate remains open. If the current
electron packet cannot meet the occupied-background premise, the contract
supports changing the prepared background rather than changing v40.5.

## Balance bridge status

`LeanNewtonDerivation.OccupiedBalance` now records exactly what the occupied
background result does and does not supply. It defines the local contribution
`occupiedChiGradient / 19`, proves the exact decomposition

    balance = contribution + occupiedBalanceResidual balance contribution

and rewrites the material threshold as

    -pair < contribution + residual.

It also proves that, for arbitrary `pair` and `contribution`, some residual can
fail that inequality. Therefore a positive occupied-background chi gradient is
not itself a proof of inward electron motion: the remaining native bond/current
term must be derived and bounded for an admissible coupled packet. No theorem
currently identifies the abstract residual with `Electron.Wave.balanceTerm`.
The additional theorem
`nonnegative_residual_does_not_close_outward_pair` makes the threshold precise
in the regime already covered by `Electron.Wave.pairOutward`: when the extracted
pair term is negative, nonnegativity of the remaining residual is still not
enough; it must be strictly larger than the pair-term magnitude. This is a
formal obstruction, not a sign claim about the actual packet's residual.
`weak_threshold_of_positive_combined_slope` is the corresponding analytic
bridge: once the actual packet proves a positive weak-source slope for the
complete sum `pairTerm + balanceTerm`, Lean obtains the strict threshold for
all sufficiently small positive source strengths. The packet-specific
derivatives of the remainder and remaining C19 links are still required.
`Electron.WeakThreshold.weak_packet_threshold_from_balance_derivative` now
specializes that bridge to the actual electron `pairTerm` and `balanceTerm`:
the existing `transferLimit` supplies the pair slope, while a zero-source
balance value and a genuine derivative certificate are explicit remaining
premises. This is a verified interface to the missing packet calculation, not
an assumption that the premises hold.
The existing `Electron.Extract` source depends on a separate generated
`ProofParts`/lensing build and is therefore not imported into this standalone
library; registering it would make the Newton build depend on that entire
certificate tree. This is an integration boundary to resolve in a dedicated
port, not a failed background and not a reason to alter the v40.5 action.

## Native current algebra

`LeanNewtonDerivation.MaterialCurrent` adds the first reusable transport
observable directly on the v40.5 native fields. It defines

    W_i = chi_i wedge psi_i

and the directed C19 bond readout

    J_(i -> j) = -(2 w_ij / chi0^2) Im(<W_i, W_j>).

Lean proves that reversing a bond reverses this current exactly, and that the
current is zero when the two endpoint area fields differ by a real multiple
(in particular, when they are equal). These are algebraic identities from the
native complex fields and C19 bond weight; they are not an imposed motion rule.
They are the required local ingredients for a later continuity and
center-of-charge theorem. `LeanNewtonDerivation.Continuity` now supplies that
finite-lattice algebraic bridge conditionally: assuming the local charge
balance equation and the antisymmetric bond current, it proves total-charge
conservation and the exact first-moment increment

    firstMoment(next) - firstMoment(previous)
      = bondCurrentMoment / 2.

The factor one-half is the directed-bond endpoint pairing. These theorems do
not yet derive the local balance equation from the full v40.5 centered update,
identify the electron `balanceTerm` with this native current, or prove a net
inward acceleration. They are therefore a proved transport identity, not a
Newton closure.

`LeanNewtonDerivation.CenteredBalance` goes one step closer to the native
update. For a complex C3 channel whose centered acceleration is the sum of a
phase-covariant local term and the directed C19 spatial term, Lean proves the
exact half-step local balance law. Its charge is

    q^(m+1/2)_i = Im(<psi^m_i, psi^(m+1)_i>) / dt,

and its bond current is

    J_(i -> j) = -2 w_ij Im(<psi^m_i, psi^m_j>).

The theorem also proves that the first moment decreases exactly when the
directed current moment is negative. This is a channel-level centered-update
result. The full nonlinear v40.5 area force has not yet been shown to satisfy
this Laplacian-plus-phase-covariant decomposition, and no inward sign is
therefore claimed.

## Background-criterion screening

`LeanNewtonDerivation.BackgroundCriterion` adds the first exact background
screening result. On a two-site C19 geometry in which every directed stencil
step crosses the sites, chi is the real unit `basis 0` and psi is `basis 1` on
one site and `I • basis 1` on the other. The native area fields then differ by
a quarter-turn phase. Lean evaluates the complete directed C19 current moment
and proves

    directedCurrentMoment = -96 / 361 < 0.

With the declared coordinate orientation this is the required inward sign.
This is exact v40.5 native-current algebra, not a fitted force, external
potential, or simulation.

The same file varies the complete v40.5 action in a local Psi scaling direction
and proves the first variation is nonzero. Equivalently, the candidate's
native acceleration at release is nonzero. This state is therefore a moving-
background seed, not an equilibrium background. The next required result is
to choose a compatible previous layer/velocity (or a larger periodic
phase-gradient family) and prove that the negative current moment persists
under the full action-derived centered update. The current theorem does not
establish sustained attraction or Newtonian gravity.

The same module now constructs `twoSiteTurningPrevious h` by applying the
native inverse centered map to the candidate. Lean proves that one free
v40.5 update returns exactly to the phase-twisted state, so the inward moment
persists for that first centered interval with a compatible previous layer.
This is a turning-point history, not a multi-step stability theorem: the next
interval still requires a persistence or mode-dispersion proof.

The candidate is now generalized to `twoSitePhaseState z`. Lean proves the
exact family law

    directedCurrentMoment = -(96/361) * Im(z).

Thus every member with positive relative phase (`Im(z) > 0`) has the inward
sign, not only the quarter-turn `z = I`. This is the correct mode criterion
for a rotating background. It remains conditional until the full v40.5 update
is shown to keep the evolving state inside this phase family with positive
relative imaginary part.

That closure test now has an exact negative result for the simplest release:
`two_site_phase_family_not_closed_one_step` proves that, with the candidate
used as both committed layers and `h = 1`, the next freely updated state is
not any member of the fixed-amplitude family. The reason is the already-proved
nonzero false-site transverse Ψ acceleration, while every family member keeps
that component equal to one. The inward current formula therefore remains a
valid instantaneous/kinematic criterion, but it is not a multi-step dynamical
solution. No sustained attraction or Newtonian closure is claimed from this
counterexample; the next search must use a different amplitude/velocity or
rotating normal mode rather than hold this family fixed.

The exact χ response identifies the missing coordinates: Lean also proves
`two_site_phase_twist_chi_imaginary_response_differs`. The two sites acquire
different imaginary χ accelerations under the full action. Therefore any
closed mode must allow a site-dependent complex χ response (or an equivalent
rotating eigenmode); equal real χ at both sites cannot be the complete mode.

The corresponding four-complex-coordinate parameterization is explicit as
`twoSiteScalarState a b c d`. Its native current is exactly

    directedCurrentMoment = -(96/361) * Im(conj(c*a) * d*b).

Thus the inward-sign condition for the enlarged mode is
`Im(conj(c*a) * d*b) > 0`. This is an action readout identity, not yet a
closure theorem: A separate action-level support theorem,
`two_site_scalar_acceleration_support`, is now proved: the acceleration has no
Psi components 0/2 and no chi components 1/2 for every choice of `a b c d`.
Thus the four-coordinate ansatz has no vector-component leakage under the full
v40.5 force. This is the first half of closure, not a claim that the centered
update has yet been packaged as a four-coefficient recurrence: that recurrence
is now exposed by `two_site_scalar_update_coefficient_recurrence`: each of the
four next scalar coefficients is exactly the centered Verlet combination of
the two prior coefficients plus the corresponding action-derived acceleration.
The sustained inward-current sign remains open; the recurrence is not being
silently treated as a sign-preservation theorem.

Lean also proves `two_site_scalar_positive_overlap_not_unconditional`: the
sign cannot be an unconditional invariant of the recurrence. At `h = 0`, the
positive-overlap current layer `(a,b,c,d)=(1,I,1,1)` with a compatible
previous coefficient `b₀=3I` produces `b₂=-I`, reversing the overlap sign.
This is a centered-update counterexample, not a v40.5 force modification. A
real persistence theorem therefore needs a restriction on the previous layer,
step size, or a separately derived invariant mode. The conditional theorem
`two_site_scalar_positive_overlap_of_margin` now proves the exact sufficient
one-step certificate: a positive current overlap remains positive when the
action-derived recurrence changes it by less than that positive margin.
`two_site_scalar_overlap_change_bound` bounds that overlap change by the norms
of the four coefficient changes and the endpoint amplitudes, so the margin
test can be checked against the actual recurrence rather than a guessed force.
`two_site_scalar_positive_overlap_on_finite_history` lifts the same certificate
by induction across any finite history. These results are conditional bounds;
they do not yet prove that a v40.5 release supplies the required margin at every
step. The general theorem `two_site_scalar_positive_overlap_of_uniform_margin`
now packages the missing implication: if coefficient norms are bounded by `M`,
each step moves by at most `eps`, and `N * 4 * M^3 * eps` is below the initial
overlap, positivity follows across the entire finite horizon. It exposes the
remaining physical hypotheses rather than assuming them. One concrete
zero-velocity release is now certified at `h = 1/100`:
`two_site_scalar_explicit_zero_velocity_step_positive` proves the exact
action-derived next overlap remains positive, and
`two_site_scalar_explicit_zero_velocity_step_inward` converts it to a negative
current moment. The same exact release now has a second-step certificate via
`two_site_scalar_explicit_zero_velocity_two_step_positive` and
`two_site_scalar_explicit_zero_velocity_two_step_inward`. These are finite
two-step results; they are not a sustained or universal Newtonian-motion
theorem. A third exact update is now certified by
`two_site_scalar_explicit_zero_velocity_three_step_positive` and
`two_site_scalar_explicit_zero_velocity_three_step_inward`; the general
finite-horizon margin and preparation-independent Newtonian response remain
open. The new theorem `centered_scalar_norm_bounds` derives the finite-horizon
coefficient norm and displacement bounds required by that margin certificate
from the exact centered recurrence, initial bounds, and a supplied action
acceleration bound. It is an analytic induction, not a simulation. The new
`ActionBound.lean` module proves the exact four-coordinate v40.5 scalar force
formulas and `two_site_scalar_action_acceleration_bound`, an explicit
instantaneous norm bound under coefficient hypotheses `||a||,||b||,||c||,||d||
<= M`. This supplies the candidate acceleration bound for the finite-horizon
recurrence, but does not prove that `M` remains bounded in time and therefore
does not by itself close sustained Newtonian attraction or universality.
`TemporalBound.lean` now supplies the corresponding finite-horizon induction:
`two_site_scalar_temporal_norm_bound` proves that all four coupled coefficient
histories remain inside `X + n*(D+n*h^2*A)` whenever that explicit budget is
below `M` through the horizon. The result is conditional on that scalar
inequality and still does not establish the inverse-square material response.

`CenterAcceleration.lean` now proves the exact finite-lattice center-of-charge
bridge. Given local current balance, antisymmetric bond current, nonzero common
excess charge, and two adjacent centered steps,
`center_of_charge_acceleration_eq_current_variation` identifies the center's
second difference with the change in bond-current moment divided by
`2*Q*dt^2`. Its companion theorem also exposes the adjacent total-charge
conservation equalities. This is a native measurement identity, not a force
law; Newtonian closure still requires deriving the packet response and showing
that it matches the independent inverse-square clock gradient with a universal
positive coefficient.

`NewtonComparison.lean` now proves the final conditional comparison: if the
native measured center acceleration is a positive constant multiple of the
independent clock slope, then its short-baseline limit is attractive and
inverse-square. The missing result is therefore isolated precisely: derive
that response equality, including a preparation-independent positive
coefficient, from the freely evolving v40.5 packet rather than assuming it.
The lower-level theorem `center_acceleration_of_native_current_response`
expresses the exact missing action-level premise: a specified change in the
directed bond-current moment yields the center acceleration response. The
remaining work is to derive that premise for a localized free packet; the
existing collective flux theorem is not silently treated as center motion.

`NewtonObstruction.lean` is the corresponding red-team boundary. It proves
that the current-balance and reverse-bond assumptions alone admit a zero
current history with zero center acceleration, even when the independent
clock-response formula is strictly attractive. Thus those kinematic identities
cannot prove Newton by themselves. A genuine closure must add and derive the
packet-specific current-moment response from the v40.5 update; the theorem is
not a replacement for that derivation.

`NativeResponseWitness.lean` adds the finite constructive result that can be
proved without that missing identification: the inverse-prepared v40.5
centered update has a committed state with strictly inward native area-current
moment and nonzero native acceleration. This is an action-level existence
witness, not a center-of-charge theorem, an inverse-square limit, or a
preparation-independent free-fall result.

As a supporting consequence of the existing centered-update reversibility theorem,
`two_site_action_update_current_moment_variation_zero` records the witness limitation.
For that compatible turning-point history, the inward native moment is exactly
unchanged across the update. Therefore the witness supplies a current but no
current variation, which is the precise obstruction to reading it as a
center-of-charge acceleration.

`ActionCenterBridge.lean` now supplies the missing action-level bridge. It
derives the phase-charge first-moment increment directly from the exact v40.5
centered-update continuity law, and derives the centered center acceleration as
the variation of the action's outward-flux moment divided by the conserved
charge and timestep. No pair-current or force law is assumed. This closes the
native action-to-center readout identity; the source-dependent inverse-square
response remains a separate obligation.

`SourceResponseObstruction.lean` proves why that obligation cannot be skipped:
two native states can have identical chi-only clock data while their action
outward moments differ (zero versus strictly inward). Therefore the existing
clock-gradient theorem cannot determine material acceleration until a coupled
Psi--chi packet-response relation is derived from the action.

`PacketResponse.lean` supplies that relation for the explicit two-site phase
family: its action moment is exactly `-(96/361)` times the relative Psi phase.
When that phase is the clock-slope response, the moment converges to a positive
constant times `1/r^2`. This is a conditional packet-response result; deriving
that phase locking from a freely prepared v40.5 packet remains the final
physical-response obligation.

[Support independent mathematical research](https://emergentphysicslab.com/sponsor)

### Independent Newtonian-kernel endpoint

`LeanNewtonDerivation.IndependentNewtonianTarget` compares the actual native
calibrated point-source derivative and ordered two-point contrast to the
independent three-dimensional Newtonian kernel in TauCeti, pinned at
`8da081f38942c3b2b4930ac863f772106d6ef9d8`. The explicit positive source
and unit-axis refinement witness prevent a vacuous zero-source match.
The second limit still gives the inward inverse-square clock slope.
The comparison does **not** turn the separate, conditional material-motion
response into an unconditional Newtonian particle acceleration theorem.
No action coefficient or original proof declaration has changed.
