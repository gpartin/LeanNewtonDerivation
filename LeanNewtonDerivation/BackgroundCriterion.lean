import LeanNewtonDerivation.MaterialCurrent
import C19Core.Force
import C19Core.Step

noncomputable section

namespace LeanNewton

open BigOperators
open LeanDirac

/-!
# A concrete phase-twisted background candidate

This is an exact algebraic screening candidate, not a claimed solution of the
v40.5 equations.  The two-site geometry makes every C19 step cross the two
sites.  The chi field is fixed and real while the psi field differs by a phase
of `I`; consequently the native area current has a definite directed moment.
The theorem below establishes the sign before any dynamical admissibility test.
-/

def twoSiteGeometry : C19Lattice Bool where
  neighbor := fun site _ => !site
  neighbor_reverse := by
    intro site direction
    simp

def twoSiteCoordinate : Bool → ℝ := fun site => if site then 1 else 0

def twoSiteState : State Bool where
  chi := fun _ => basis 0
  psi := fun site => if site then Complex.I • basis 1 else basis 1

def twoSitePsiScaleDirection : State Bool where
  chi := 0
  psi := fun site => if site then c3Zero else basis 1

def directedCurrentMoment (geometry : C19Lattice Bool)
    (state : State Bool) (coordinate : Bool → ℝ) : ℝ :=
  ∑ site, ∑ direction : C19Neighbor,
    (coordinate (geometry.neighbor site direction) - coordinate site) *
      nativeBondCurrent (c19Bond geometry (site, direction)) state

theorem two_site_area_false :
    areaField twoSiteState false = basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteState, wedge, basis]

theorem two_site_area_true :
    areaField twoSiteState true = Complex.I • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteState, wedge, basis, smul_eq_mul]

theorem two_site_native_current_false (direction : C19Neighbor) :
    nativeBondCurrent (c19Bond twoSiteGeometry (false, direction)) twoSiteState =
      -(2 * c19Weight direction / chi0 ^ 2) := by
  unfold nativeBondCurrent
  change -(2 * c19Weight direction / chi0 ^ 2) *
      (inner (areaField twoSiteState false)
        (areaField twoSiteState true)).im =
    -(2 * c19Weight direction / chi0 ^ 2)
  rw [two_site_area_false, two_site_area_true]
  simp [LeanDirac.inner, basis]

theorem two_site_native_current_true (direction : C19Neighbor) :
    nativeBondCurrent (c19Bond twoSiteGeometry (true, direction)) twoSiteState =
      2 * c19Weight direction / chi0 ^ 2 := by
  unfold nativeBondCurrent
  change -(2 * c19Weight direction / chi0 ^ 2) *
      (inner (areaField twoSiteState true)
        (areaField twoSiteState false)).im =
    2 * c19Weight direction / chi0 ^ 2
  rw [two_site_area_true, two_site_area_false]
  simp [LeanDirac.inner, basis]

theorem two_site_phase_twist_native_moment :
    directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate =
      -(96 : ℝ) / 361 := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction)) twoSiteState) =
    -(96 : ℝ) / 361
  rw [Fintype.sum_bool]
  simp [Bool.not_true, Bool.not_false]
  simp_rw [two_site_native_current_false, two_site_native_current_true]
  norm_num [chi0, c19Weight, Fin.sum_univ_succ]

theorem two_site_phase_twist_native_moment_inward :
    directedCurrentMoment twoSiteGeometry twoSiteState twoSiteCoordinate < 0 := by
  rw [two_site_phase_twist_native_moment]
  norm_num

theorem two_site_phase_twist_not_stationary :
    substratePotentialFirstVariation 19 twoSiteState
      twoSitePsiScaleDirection (c19Bond twoSiteGeometry) ≠ 0 := by
  norm_num [substratePotentialFirstVariation, substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, exteriorAreaBondFirstVariation,
    substrateChiSpringBondFirstVariation, bondAreaDifference,
    bondAreaFirstVariation, wedgeFirstVariation, wedgeSecondVariation,
    chiBondDifference, chiBondFirstVariation, c3RealPair, c3Zero,
    twoSiteState, twoSitePsiScaleDirection, twoSiteGeometry, c19Bond,
    c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference,
    wedge, basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
    Fin.sum_univ_succ,
    Complex.normSq]

theorem two_site_phase_twist_v40_5_acceleration_nonzero :
    (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 ≠ 0 := by
  intro hzero
  have hreal := congrArg Complex.re hzero
  have hvariation :
      substratePotentialFirstVariation 19 twoSiteState
        twoSitePsiScaleDirection (c19Bond twoSiteGeometry) = 0 := by
    simp [LeanGauge.acceleration, LeanGauge.force] at hreal
    have hdir :
        ({ psi := LeanGauge.probe false 1 1, chi := 0 } : State Bool) =
          twoSitePsiScaleDirection := by
      congr 1
      · funext site component
        cases site <;> fin_cases component <;>
          simp [LeanGauge.probe, c3Zero, basis]
    rw [hdir] at hreal
    exact hreal
  exact two_site_phase_twist_not_stationary hvariation

/-!
The next construction embeds the candidate in a genuinely compatible pair of
centered-update layers.  It is the native turning-point history: the previous
layer is obtained by applying the inverse centered map to the candidate, so no
external force or post-step correction is introduced.
-/

def twoSiteTurningPrevious (h : ℝ) : State Bool :=
  LeanGauge.advance h (c19Bond twoSiteGeometry) twoSiteState twoSiteState

theorem two_site_turning_step_returns_candidate (h : ℝ) :
    LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteTurningPrevious h) twoSiteState = twoSiteState := by
  exact LeanGauge.advance_reverse h (c19Bond twoSiteGeometry)
    twoSiteState twoSiteState

theorem two_site_turning_current_moment_persists (h : ℝ) :
    directedCurrentMoment twoSiteGeometry
      (LeanGauge.advance h (c19Bond twoSiteGeometry)
        (twoSiteTurningPrevious h) twoSiteState)
      twoSiteCoordinate = -(96 : ℝ) / 361 := by
  rw [two_site_turning_step_returns_candidate]
  exact two_site_phase_twist_native_moment

/-!
The phase-twisted seed belongs to a one-parameter family.  This separates the
geometric current sign from the particular quarter-turn value and gives the
mode condition needed for a later rotating-background proof.
-/

def twoSitePhaseState (z : ℂ) : State Bool where
  chi := fun _ => basis 0
  psi := fun site => if site then z • basis 1 else basis 1

/-!
The smallest enlargement that can represent the observed action response has
four complex scalar coordinates: one Ψ coefficient and one χ coefficient at
each site, with the fixed transverse directions retained only as a symmetry
ansatz.  This is a mode parameterization, not yet a claim that the ansatz is
closed under the update.
-/

def twoSiteScalarState (a b c d : ℂ) : State Bool where
  chi := fun site => if site then d • basis 0 else c • basis 0
  psi := fun site => if site then b • basis 1 else a • basis 1

theorem two_site_scalar_area_false (a b c d : ℂ) :
    areaField (twoSiteScalarState a b c d) false = (c * a) • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteScalarState, wedge, basis, smul_eq_mul]

theorem two_site_scalar_area_true (a b c d : ℂ) :
    areaField (twoSiteScalarState a b c d) true = (d * b) • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSiteScalarState, wedge, basis, smul_eq_mul]

theorem two_site_scalar_moment_formula (a b c d : ℂ) :
    directedCurrentMoment twoSiteGeometry (twoSiteScalarState a b c d)
      twoSiteCoordinate =
      -(96 : ℝ) / 361 * (star (c * a) * (d * b)).im := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction))
        (twoSiteScalarState a b c d)) = _
  rw [Fintype.sum_bool]
  simp [twoSiteGeometry, two_site_scalar_area_false,
    two_site_scalar_area_true, nativeBondCurrent, c19Bond, LeanDirac.inner,
    basis, chi0, c19Weight, Fin.sum_univ_succ]
  ring

theorem two_site_scalar_moment_inward_of_positive_imag
    (a b c d : ℂ) (hphase : 0 < (star (c * a) * (d * b)).im) :
    directedCurrentMoment twoSiteGeometry (twoSiteScalarState a b c d)
      twoSiteCoordinate < 0 := by
  rw [two_site_scalar_moment_formula]
  nlinarith

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
set_option linter.unusedSimpArgs false in
theorem two_site_scalar_acceleration_support (a b c d : ℂ) :
    ∀ site : Bool,
      (LeanGauge.acceleration (twoSiteScalarState a b c d)
        (c19Bond twoSiteGeometry)).psi site 0 = 0 ∧
      (LeanGauge.acceleration (twoSiteScalarState a b c d)
        (c19Bond twoSiteGeometry)).psi site 2 = 0 ∧
      (LeanGauge.acceleration (twoSiteScalarState a b c d)
        (c19Bond twoSiteGeometry)).chi site 1 = 0 ∧
      (LeanGauge.acceleration (twoSiteScalarState a b c d)
        (c19Bond twoSiteGeometry)).chi site 2 = 0 := by
  intro site
  cases site <;>
    simp (config := { maxSteps := 1000000 })
      [LeanGauge.acceleration, LeanGauge.force, LeanGauge.probe,
       substratePotentialFirstVariation, substrateSitePotentialFirstVariation,
       substrateRadialWellFirstVariation, exteriorAreaBondFirstVariation,
       substrateChiSpringBondFirstVariation, bondAreaDifference,
       bondAreaFirstVariation, wedgeFirstVariation, wedgeSecondVariation,
       chiBondDifference, chiBondFirstVariation, c3RealPair, c3Zero,
       twoSiteScalarState, twoSiteGeometry, c19Bond, c19Weight, stateLine,
       c3Line, c3Add, c3ScaleReal, difference, wedge, basis, density, chi0,
       Fintype.sum_bool, Fintype.sum_prod_type, Fin.sum_univ_succ,
       Complex.normSq] <;> apply Complex.ext <;> norm_num

/-!
The scalar coefficient recurrence is recorded directly from the native
centered update.  These definitions do not replace the action acceleration;
they expose its four surviving coordinates for later sign analysis.
-/

def twoSiteScalarNextA (h : ℝ)
    (a₀ _b₀ _c₀ _d₀ a₁ b₁ c₁ d₁ : ℂ) : ℂ :=
  2 * a₁ - a₀ + (h : ℂ)^2 *
    (LeanGauge.acceleration (twoSiteScalarState a₁ b₁ c₁ d₁)
      (c19Bond twoSiteGeometry)).psi false 1

def twoSiteScalarNextB (h : ℝ)
    (_a₀ b₀ _c₀ _d₀ a₁ b₁ c₁ d₁ : ℂ) : ℂ :=
  2 * b₁ - b₀ + (h : ℂ)^2 *
    (LeanGauge.acceleration (twoSiteScalarState a₁ b₁ c₁ d₁)
      (c19Bond twoSiteGeometry)).psi true 1

def twoSiteScalarNextC (h : ℝ)
    (_a₀ _b₀ c₀ _d₀ a₁ b₁ c₁ d₁ : ℂ) : ℂ :=
  2 * c₁ - c₀ + (h : ℂ)^2 *
    (LeanGauge.acceleration (twoSiteScalarState a₁ b₁ c₁ d₁)
      (c19Bond twoSiteGeometry)).chi false 0

def twoSiteScalarNextD (h : ℝ)
    (_a₀ _b₀ _c₀ d₀ a₁ b₁ c₁ d₁ : ℂ) : ℂ :=
  2 * d₁ - d₀ + (h : ℂ)^2 *
    (LeanGauge.acceleration (twoSiteScalarState a₁ b₁ c₁ d₁)
      (c19Bond twoSiteGeometry)).chi true 0

set_option maxHeartbeats 1000000 in
theorem two_site_scalar_update_coefficient_recurrence
    (h : ℝ) (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℂ) :
    (LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteScalarState a₀ b₀ c₀ d₀)
      (twoSiteScalarState a₁ b₁ c₁ d₁)).psi false 1 =
        twoSiteScalarNextA h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ ∧
    (LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteScalarState a₀ b₀ c₀ d₀)
      (twoSiteScalarState a₁ b₁ c₁ d₁)).psi true 1 =
        twoSiteScalarNextB h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ ∧
    (LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteScalarState a₀ b₀ c₀ d₀)
      (twoSiteScalarState a₁ b₁ c₁ d₁)).chi false 0 =
        twoSiteScalarNextC h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ ∧
    (LeanGauge.advance h (c19Bond twoSiteGeometry)
      (twoSiteScalarState a₀ b₀ c₀ d₀)
      (twoSiteScalarState a₁ b₁ c₁ d₁)).chi true 0 =
        twoSiteScalarNextD h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ := by
  simp only [LeanGauge.advance, twoSiteScalarState, twoSiteScalarNextA,
    twoSiteScalarNextB, twoSiteScalarNextC, twoSiteScalarNextD]
  repeat' constructor
  all_goals simp [basis]

/-!
The recurrence itself converts a bound on the native acceleration into finite-
horizon bounds on both the coefficient displacement and coefficient norm.  This
is the missing quantitative link needed before the overlap-margin certificate
can be instantiated: the action still has to supply the acceleration bound
`A`, while this theorem supplies the propagation of that bound through the
centered update.
-/

set_option maxHeartbeats 1000000 in
theorem centered_scalar_norm_bounds
    (h : ℝ) (x acc : ℕ → ℂ) (A X D : ℝ)
    (hh : 0 ≤ h) (hA : 0 ≤ A)
    (hrec : ∀ n, x (n + 2) =
      2 * x (n + 1) - x n + (h : ℂ)^2 * acc n)
    (hacc : ∀ n, ‖acc n‖ ≤ A)
    (hx0 : ‖x 0‖ ≤ X)
    (hdelta0 : ‖x 1 - x 0‖ ≤ D) :
    ∀ n, ‖x (n + 1) - x n‖ ≤ D + (n : ℝ) * h^2 * A ∧
      ‖x n‖ ≤ X + (n : ℝ) * (D + (n : ℝ) * h^2 * A) := by
  have hpow : 0 ≤ h ^ 2 := sq_nonneg h
  have hcomplex : ∀ n, ‖(h : ℂ)^2 * acc n‖ ≤ h^2 * A := by
    intro n
    calc
      ‖(h : ℂ)^2 * acc n‖ = ‖(h : ℂ)^2‖ * ‖acc n‖ := norm_mul _ _
      _ = h^2 * ‖acc n‖ := by
        have hhNorm : ‖(h : ℂ)‖ = h := RCLike.norm_of_nonneg hh
        rw [norm_pow, hhNorm]
      _ ≤ h^2 * A := mul_le_mul_of_nonneg_left (hacc n) hpow
  intro n
  induction n with
  | zero =>
      constructor
      · simpa using hdelta0
      · simpa using hx0
  | succ n ih =>
      have hdelta :
          ‖x (n + 2) - x (n + 1)‖ ≤ D + (n + 1 : ℝ) * h^2 * A := by
        have heq : x (n + 2) - x (n + 1) =
            (x (n + 1) - x n) + (h : ℂ)^2 * acc n := by
          rw [hrec n]
          ring
        rw [heq]
        calc
          ‖(x (n + 1) - x n) + (h : ℂ)^2 * acc n‖ ≤
              ‖x (n + 1) - x n‖ + ‖(h : ℂ)^2 * acc n‖ := norm_add_le _ _
          _ ≤ (D + (n : ℝ) * h^2 * A) + h^2 * A :=
            add_le_add ih.1 (hcomplex n)
          _ ≤ D + (n + 1 : ℝ) * h^2 * A := by
            ring_nf
            linarith
      constructor
      · simpa [Nat.add_assoc] using hdelta
      · have hstate :
            ‖x n‖ ≤ X + (n : ℝ) * (D + (n : ℝ) * h^2 * A) := ih.2
        have heq : x (n + 1) = x n + (x (n + 1) - x n) := by ring
        rw [heq]
        calc
          ‖x n + (x (n + 1) - x n)‖ ≤
              ‖x n‖ + ‖x (n + 1) - x n‖ := norm_add_le _ _
          _ ≤ X + (n : ℝ) * (D + (n : ℝ) * h^2 * A) +
              (D + (n : ℝ) * h^2 * A) :=
            add_le_add hstate ih.1
          _ ≤ X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by
            have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
            have hq : 0 ≤ h^2 * A := mul_nonneg hpow hA
            nlinarith [hn, hq]
          _ = X + ((n + 1 : ℕ) : ℝ) *
              (D + ((n + 1 : ℕ) : ℝ) * h^2 * A) := by
            norm_num [Nat.cast_add, Nat.cast_one]

theorem two_site_scalar_positive_overlap_not_unconditional :
    ¬ (∀ (h : ℝ) (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℂ),
      0 < (star (c₁ * a₁) * (d₁ * b₁)).im →
      0 < (star (twoSiteScalarNextC h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ *
          twoSiteScalarNextA h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁) *
        (twoSiteScalarNextD h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ *
          twoSiteScalarNextB h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁)).im) := by
  intro hpersist
  have hbad := hpersist 0 1 (3 * Complex.I) 1 1 1 Complex.I 1 1 (by
    norm_num)
  norm_num [twoSiteScalarNextA, twoSiteScalarNextB,
    twoSiteScalarNextC, twoSiteScalarNextD] at hbad

/-!
The counterexample above is deliberately unrestricted in its previous layer.
For a physically generated release, the useful statement is a certified
finite-step margin condition: if the action-derived centered recurrence changes
the overlap by less than its current positive margin, the inward-current sign
cannot flip on that step.  This is a sufficient certificate, not an assumption
that all releases satisfy it.
-/

def twoSiteScalarOverlapComplex (a b c d : ℂ) : ℂ :=
  star (c * a) * (d * b)

def twoSiteScalarOverlap (a b c d : ℂ) : ℝ :=
  (twoSiteScalarOverlapComplex a b c d).im

def twoSiteScalarNextOverlap (h : ℝ)
    (a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ : ℂ) : ℝ :=
  twoSiteScalarOverlap
    (twoSiteScalarNextA h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁)
    (twoSiteScalarNextB h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁)
    (twoSiteScalarNextC h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁)
    (twoSiteScalarNextD h a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁)

theorem two_site_scalar_overlap_change_bound
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    |twoSiteScalarOverlap a₂ b₂ c₂ d₂ - twoSiteScalarOverlap a₁ b₁ c₁ d₁| ≤
      (‖c₂‖ * ‖a₂-a₁‖ + ‖c₂-c₁‖ * ‖a₁‖) * (‖d₂‖ * ‖b₂‖) +
      ‖c₁‖ * ‖a₁‖ * (‖d₂‖ * ‖b₂-b₁‖ + ‖d₂-d₁‖ * ‖b₁‖) := by
  have hca : ‖star (c₂*a₂) - star (c₁*a₁)‖ ≤
      ‖c₂‖ * ‖a₂-a₁‖ + ‖c₂-c₁‖ * ‖a₁‖ := by
    rw [← star_sub, norm_star]
    calc
      ‖c₂ * a₂ - c₁ * a₁‖ = ‖c₂ * (a₂-a₁) + (c₂-c₁) * a₁‖ := by
        congr 1
        ring
      _ ≤ ‖c₂ * (a₂-a₁)‖ + ‖(c₂-c₁) * a₁‖ := norm_add_le _ _
      _ = ‖c₂‖ * ‖a₂-a₁‖ + ‖c₂-c₁‖ * ‖a₁‖ := by rw [norm_mul, norm_mul]
  have hdb : ‖d₂*b₂ - d₁*b₁‖ ≤
      ‖d₂‖ * ‖b₂-b₁‖ + ‖d₂-d₁‖ * ‖b₁‖ := by
    calc
      ‖d₂ * b₂ - d₁ * b₁‖ = ‖d₂ * (b₂-b₁) + (d₂-d₁) * b₁‖ := by
        congr 1
        ring
      _ ≤ ‖d₂ * (b₂-b₁)‖ + ‖(d₂-d₁) * b₁‖ := norm_add_le _ _
      _ = ‖d₂‖ * ‖b₂-b₁‖ + ‖d₂-d₁‖ * ‖b₁‖ := by rw [norm_mul, norm_mul]
  have hprod : twoSiteScalarOverlapComplex a₂ b₂ c₂ d₂ -
      twoSiteScalarOverlapComplex a₁ b₁ c₁ d₁ =
      (star (c₂*a₂) - star (c₁*a₁)) * (d₂*b₂) +
      star (c₁*a₁) * (d₂*b₂-d₁*b₁) := by
    simp only [twoSiteScalarOverlapComplex]
    ring
  calc
    |twoSiteScalarOverlap a₂ b₂ c₂ d₂ - twoSiteScalarOverlap a₁ b₁ c₁ d₁| =
        |(twoSiteScalarOverlapComplex a₂ b₂ c₂ d₂ -
          twoSiteScalarOverlapComplex a₁ b₁ c₁ d₁).im| := by
      simp only [twoSiteScalarOverlap, Complex.sub_im]
    _ ≤ ‖twoSiteScalarOverlapComplex a₂ b₂ c₂ d₂ -
        twoSiteScalarOverlapComplex a₁ b₁ c₁ d₁‖ := Complex.abs_im_le_norm _
    _ = ‖(star (c₂*a₂) - star (c₁*a₁)) * (d₂*b₂) +
        star (c₁*a₁) * (d₂*b₂-d₁*b₁)‖ := by rw [hprod]
    _ ≤ ‖(star (c₂*a₂) - star (c₁*a₁)) * (d₂*b₂)‖ +
        ‖star (c₁*a₁) * (d₂*b₂-d₁*b₁)‖ := norm_add_le _ _
    _ = ‖star (c₂*a₂) - star (c₁*a₁)‖ * (‖d₂‖ * ‖b₂‖) +
        (‖c₁‖ * ‖a₁‖) * ‖d₂*b₂-d₁*b₁‖ := by
      simp only [norm_mul, norm_star]
    _ ≤ (‖c₂‖ * ‖a₂-a₁‖ + ‖c₂-c₁‖ * ‖a₁‖) *
          (‖d₂‖ * ‖b₂‖) +
        ‖c₁‖ * ‖a₁‖ * (‖d₂‖ * ‖b₂-b₁‖ + ‖d₂-d₁‖ * ‖b₁‖) := by
      have hdb₂ : 0 ≤ ‖d₂‖ * ‖b₂‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hca₁ : 0 ≤ ‖c₁‖ * ‖a₁‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc
        _ ≤ (‖c₂‖ * ‖a₂-a₁‖ + ‖c₂-c₁‖ * ‖a₁‖) *
            (‖d₂‖ * ‖b₂‖) +
            (‖c₁‖ * ‖a₁‖) * ‖d₂*b₂-d₁*b₁‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right hca hdb₂)
            (le_refl _)
        _ ≤ _ := add_le_add
          (le_refl _)
          (mul_le_mul_of_nonneg_left hdb hca₁)

theorem two_site_scalar_positive_overlap_of_margin
    (current next : ℝ) (hphase : 0 < current)
    (hchange : |next - current| < current) : 0 < next := by
  have hlower := (abs_lt.mp hchange).1
  have hphase' : 0 < current := hphase
  linarith only [hphase', hlower]

theorem two_site_scalar_positive_overlap_on_finite_history
    (N : ℕ) (overlap : ℕ → ℝ)
    (h0 : 0 < overlap 0)
    (hstep : ∀ n < N, |overlap (n + 1) - overlap n| < overlap n) :
    ∀ n ≤ N, 0 < overlap n := by
  intro n hn
  induction n with
  | zero => exact h0
  | succ n ih =>
      have hlt : n < N := by omega
      have hlower := (abs_lt.mp (hstep n hlt)).1
      linarith

/-!
This packages the overlap bound into a reusable finite-horizon criterion.  If
all four scalar coefficients stay within `M`, every coefficient displacement
is at most `eps`, and the accumulated budget `N * 4 * M^3 * eps` is smaller
than the initial positive overlap, the full action-derived recurrence cannot
flip the current sign during the declared horizon.  The theorem supplies the
margin assumptions explicitly; it does not assert that an arbitrary release
automatically satisfies them.
-/

set_option maxHeartbeats 3000000 in
theorem two_site_scalar_positive_overlap_of_uniform_margin
    (N : ℕ) (a b c d : ℕ → ℂ) (M eps : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps)
    (hamp : ∀ n ≤ N,
      ‖a n‖ ≤ M ∧ ‖b n‖ ≤ M ∧ ‖c n‖ ≤ M ∧ ‖d n‖ ≤ M)
    (hstep : ∀ n < N,
      ‖a (n + 1) - a n‖ ≤ eps ∧
      ‖b (n + 1) - b n‖ ≤ eps ∧
      ‖c (n + 1) - c n‖ ≤ eps ∧
      ‖d (n + 1) - d n‖ ≤ eps)
    (h0 : 0 < twoSiteScalarOverlap (a 0) (b 0) (c 0) (d 0))
    (hbudget : (N : ℝ) * (4 * M ^ 3 * eps) <
      twoSiteScalarOverlap (a 0) (b 0) (c 0) (d 0)) :
    ∀ n ≤ N, 0 < twoSiteScalarOverlap (a n) (b n) (c n) (d n) := by
  let overlap : ℕ → ℝ := fun n =>
    twoSiteScalarOverlap (a n) (b n) (c n) (d n)
  let C : ℝ := 4 * M ^ 3 * eps
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hchange : ∀ n < N, |overlap (n + 1) - overlap n| ≤ C := by
    intro n hn
    have hn0 : n ≤ N := by omega
    have hn1 : n + 1 ≤ N := by omega
    rcases hamp n hn0 with ⟨ha0, hb0, hc0, hd0⟩
    rcases hamp (n + 1) hn1 with ⟨ha1, hb1, hc1, hd1⟩
    rcases hstep n hn with ⟨hda, hdbDiff, hdc, hdd⟩
    have hbound := two_site_scalar_overlap_change_bound
      (a n) (b n) (c n) (d n)
      (a (n + 1)) (b (n + 1)) (c (n + 1)) (d (n + 1))
    have hca : ‖c (n + 1)‖ * ‖a (n + 1) - a n‖ ≤ M * eps := by
      exact mul_le_mul hc1 hda (norm_nonneg _) hM
    have hca' : ‖c (n + 1) - c n‖ * ‖a n‖ ≤ eps * M := by
      exact mul_le_mul hdc ha0 (norm_nonneg _) heps
    have hdbBound : ‖d (n + 1)‖ * ‖b (n + 1)‖ ≤ M * M := by
      exact mul_le_mul hd1 hb1 (norm_nonneg _) hM
    have hdbStep : ‖d (n + 1)‖ * ‖b (n + 1) - b n‖ ≤ M * eps := by
      exact mul_le_mul hd1 hdbDiff (norm_nonneg _) hM
    have hdd' : ‖d (n + 1) - d n‖ * ‖b n‖ ≤ eps * M := by
      exact mul_le_mul hdd hb0 (norm_nonneg _) heps
    have hca0 : ‖c n‖ * ‖a n‖ ≤ M * M := by
      exact mul_le_mul hc0 ha0 (norm_nonneg _) hM
    have hupper :
        (‖c (n + 1)‖ * ‖a (n + 1) - a n‖ +
          ‖c (n + 1) - c n‖ * ‖a n‖) *
            (‖d (n + 1)‖ * ‖b (n + 1)‖) +
          ‖c n‖ * ‖a n‖ *
            (‖d (n + 1)‖ * ‖b (n + 1) - b n‖ +
              ‖d (n + 1) - d n‖ * ‖b n‖) ≤ C := by
      have hsum₁ :
          ‖c (n + 1)‖ * ‖a (n + 1) - a n‖ +
            ‖c (n + 1) - c n‖ * ‖a n‖ ≤ M * eps + eps * M :=
        add_le_add hca hca'
      have hsum₂ :
          ‖d (n + 1)‖ * ‖b (n + 1) - b n‖ +
            ‖d (n + 1) - d n‖ * ‖b n‖ ≤ M * eps + eps * M :=
        add_le_add hdbStep hdd'
      have hterm₁ :
          (‖c (n + 1)‖ * ‖a (n + 1) - a n‖ +
            ‖c (n + 1) - c n‖ * ‖a n‖) *
              (‖d (n + 1)‖ * ‖b (n + 1)‖) ≤
            (M * eps + eps * M) * (M * M) := by
        calc
          _ ≤ (M * eps + eps * M) *
              (‖d (n + 1)‖ * ‖b (n + 1)‖) :=
            mul_le_mul_of_nonneg_right hsum₁
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (M * eps + eps * M) * (M * M) :=
            mul_le_mul_of_nonneg_left hdbBound (by positivity)
      have hterm₂ :
          ‖c n‖ * ‖a n‖ *
            (‖d (n + 1)‖ * ‖b (n + 1) - b n‖ +
              ‖d (n + 1) - d n‖ * ‖b n‖) ≤
            (M * M) * (M * eps + eps * M) := by
        calc
          _ ≤ (M * M) *
              (‖d (n + 1)‖ * ‖b (n + 1) - b n‖ +
                ‖d (n + 1) - d n‖ * ‖b n‖) :=
            mul_le_mul_of_nonneg_right hca0 (by positivity)
          _ ≤ (M * M) * (M * eps + eps * M) :=
            mul_le_mul_of_nonneg_left hsum₂ (by positivity)
      calc
        _ ≤ (M * eps + eps * M) * (M * M) +
              (M * M) * (M * eps + eps * M) := add_le_add hterm₁ hterm₂
        _ = C := by dsimp [C]; ring
    dsimp [overlap, C]
    exact hbound.trans hupper
  have hlower : ∀ n ≤ N, overlap n ≥ overlap 0 - (n : ℝ) * C := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
        have hlt : n < N := by omega
        have hdown : overlap (n + 1) ≥ overlap n - C := by
          have h := (abs_le.mp (hchange n hlt)).1
          linarith
        rw [Nat.cast_succ]
        have hi := ih (by omega)
        linarith
  have hstep_margin : ∀ n < N, |overlap (n + 1) - overlap n| < overlap n := by
    intro n hn
    have hn0 : n ≤ N := by omega
    have hlower_n := hlower n hn0
    have hcast : (n + 1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hn)
    have hscaled : (n + 1 : ℝ) * C ≤ (N : ℝ) * C := by
      exact mul_le_mul_of_nonneg_right hcast hC
    have hleft : C < overlap 0 - (n : ℝ) * C := by
      nlinarith [hbudget, hscaled]
    exact lt_of_le_of_lt (hchange n hn) (lt_of_lt_of_le hleft hlower_n)
  exact two_site_scalar_positive_overlap_on_finite_history N overlap h0 hstep_margin

/-!
This is one concrete action-derived release certificate.  The current and
previous scalar layers are both `(a,b,c,d) = (1,I,1,1)`, so the release starts
with zero centered velocity but nonzero v40.5 acceleration.  At the explicit
step `h = 1/100`, the exact recurrence remains inside the positive-overlap
margin.  It is a one-step result, not an infinite-time stability claim.
-/

set_option maxHeartbeats 1000000 in
theorem two_site_scalar_explicit_zero_velocity_step_positive :
    0 < twoSiteScalarNextOverlap (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1 := by
  have hphase : 0 < twoSiteScalarOverlap 1 Complex.I 1 1 := by
    norm_num [twoSiteScalarOverlap, twoSiteScalarOverlapComplex]
  have hchange :
      |twoSiteScalarNextOverlap (1/100 : ℝ)
          1 Complex.I 1 1 1 Complex.I 1 1 -
        twoSiteScalarOverlap 1 Complex.I 1 1| <
        twoSiteScalarOverlap 1 Complex.I 1 1 := by
    norm_num [twoSiteScalarNextOverlap, twoSiteScalarOverlap,
      twoSiteScalarOverlapComplex, twoSiteScalarNextA, twoSiteScalarNextB,
      twoSiteScalarNextC, twoSiteScalarNextD, LeanGauge.acceleration,
      LeanGauge.force, LeanGauge.probe, substratePotentialFirstVariation,
      substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
      bondAreaDifference, bondAreaFirstVariation, wedgeFirstVariation,
      wedgeSecondVariation, chiBondDifference, chiBondFirstVariation,
      c3RealPair, c3Zero, twoSiteScalarState, twoSiteGeometry, c19Bond,
      c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference, wedge,
      basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Complex.normSq, Complex.mul_re, Complex.mul_im]
  exact two_site_scalar_positive_overlap_of_margin _ _ hphase hchange

theorem two_site_scalar_explicit_zero_velocity_step_inward :
    directedCurrentMoment twoSiteGeometry
      (twoSiteScalarState
        (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
        (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
        (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
        (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1))
      twoSiteCoordinate < 0 := by
  rw [two_site_scalar_moment_formula]
  change -(96 : ℝ) / 361 *
      twoSiteScalarNextOverlap (1/100 : ℝ)
        1 Complex.I 1 1 1 Complex.I 1 1 < 0
  have h := two_site_scalar_explicit_zero_velocity_step_positive
  nlinarith

/-!
The same fixed release can be followed for a second exact centered update.
The first-step coefficients are fed back as the current layer, while the
original coefficients remain the previous layer.  This is still a finite
certificate for one prepared release; it is not a claim that the margin is an
invariant of all later states.
-/

set_option maxHeartbeats 5000000 in
theorem two_site_scalar_explicit_zero_velocity_two_step_positive :
    let a₁ := twoSiteScalarNextA (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let b₁ := twoSiteScalarNextB (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let c₁ := twoSiteScalarNextC (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let d₁ := twoSiteScalarNextD (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    0 < twoSiteScalarOverlap
      (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
      (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
      (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
      (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁) := by
  dsimp
  norm_num (config := { maxSteps := 1000000 })
    [twoSiteScalarOverlap, twoSiteScalarOverlapComplex,
      twoSiteScalarNextA, twoSiteScalarNextB, twoSiteScalarNextC,
      twoSiteScalarNextD, LeanGauge.acceleration, LeanGauge.force,
      LeanGauge.probe, substratePotentialFirstVariation,
      substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
      bondAreaDifference, bondAreaFirstVariation, wedgeFirstVariation,
      wedgeSecondVariation, chiBondDifference, chiBondFirstVariation,
      c3RealPair, c3Zero, twoSiteScalarState, twoSiteGeometry, c19Bond,
      c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference, wedge,
      basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Complex.normSq, Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem two_site_scalar_explicit_zero_velocity_two_step_inward :
    let a₁ := twoSiteScalarNextA (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let b₁ := twoSiteScalarNextB (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let c₁ := twoSiteScalarNextC (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let d₁ := twoSiteScalarNextD (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    directedCurrentMoment twoSiteGeometry
      (twoSiteScalarState
        (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
        (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
        (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁)
        (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁))
      twoSiteCoordinate < 0 := by
  dsimp
  rw [two_site_scalar_moment_formula]
  change -(96 : ℝ) / 361 *
      twoSiteScalarOverlap
        (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1
          (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1))
        (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1
          (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1))
        (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1
          (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1))
        (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1
          (twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)
          (twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 1 Complex.I 1 1)) < 0
  have h := two_site_scalar_explicit_zero_velocity_two_step_positive
  nlinarith

/-!
The same exact recurrence remains in the inward sector for a third update.
This is another finite arithmetic certificate for the fixed release, not a
uniform-in-time stability result.
-/

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 200000 in
theorem two_site_scalar_explicit_zero_velocity_three_step_positive :
    let a₁ := twoSiteScalarNextA (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let b₁ := twoSiteScalarNextB (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let c₁ := twoSiteScalarNextC (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let d₁ := twoSiteScalarNextD (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let a₂ := twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let b₂ := twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let c₂ := twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let d₂ := twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    0 < twoSiteScalarOverlap
      (twoSiteScalarNextA (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
      (twoSiteScalarNextB (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
      (twoSiteScalarNextC (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
      (twoSiteScalarNextD (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂) := by
  dsimp
  norm_num (config := { maxSteps := 2000000 })
    [twoSiteScalarOverlap, twoSiteScalarOverlapComplex,
      twoSiteScalarNextA, twoSiteScalarNextB, twoSiteScalarNextC,
      twoSiteScalarNextD, LeanGauge.acceleration, LeanGauge.force,
      LeanGauge.probe, substratePotentialFirstVariation,
      substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
      exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
      bondAreaDifference, bondAreaFirstVariation, wedgeFirstVariation,
      wedgeSecondVariation, chiBondDifference, chiBondFirstVariation,
      c3RealPair, c3Zero, twoSiteScalarState, twoSiteGeometry, c19Bond,
      c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference, wedge,
      basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
      Fin.sum_univ_succ, Complex.normSq, Complex.mul_re, Complex.mul_im]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 200000 in
theorem two_site_scalar_explicit_zero_velocity_three_step_inward :
    let a₁ := twoSiteScalarNextA (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let b₁ := twoSiteScalarNextB (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let c₁ := twoSiteScalarNextC (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let d₁ := twoSiteScalarNextD (1/100 : ℝ)
      1 Complex.I 1 1 1 Complex.I 1 1
    let a₂ := twoSiteScalarNextA (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let b₂ := twoSiteScalarNextB (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let c₂ := twoSiteScalarNextC (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    let d₂ := twoSiteScalarNextD (1/100 : ℝ) 1 Complex.I 1 1 a₁ b₁ c₁ d₁
    directedCurrentMoment twoSiteGeometry
      (twoSiteScalarState
        (twoSiteScalarNextA (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
        (twoSiteScalarNextB (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
        (twoSiteScalarNextC (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂)
        (twoSiteScalarNextD (1/100 : ℝ) a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂))
      twoSiteCoordinate < 0 := by
  dsimp
  rw [two_site_scalar_moment_formula]
  have h := two_site_scalar_explicit_zero_velocity_three_step_positive
  dsimp at h
  unfold twoSiteScalarOverlap twoSiteScalarOverlapComplex at h
  nlinarith

theorem two_site_phase_area_false (z : ℂ) :
    areaField (twoSitePhaseState z) false = basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSitePhaseState, wedge, basis]

theorem two_site_phase_area_true (z : ℂ) :
    areaField (twoSitePhaseState z) true = z • basis 0 := by
  funext component
  fin_cases component <;>
    simp [areaField, twoSitePhaseState, wedge, basis, smul_eq_mul]

theorem two_site_phase_moment_formula (z : ℂ) :
    directedCurrentMoment twoSiteGeometry (twoSitePhaseState z)
      twoSiteCoordinate = -(96 : ℝ) / 361 * z.im := by
  unfold directedCurrentMoment
  change (∑ site : Bool, ∑ direction : C19Neighbor,
    ((if !site then 1 else 0) - (if site then 1 else 0)) *
      nativeBondCurrent (c19Bond twoSiteGeometry (site, direction))
        (twoSitePhaseState z)) = _
  rw [Fintype.sum_bool]
  simp [twoSiteGeometry, two_site_phase_area_false,
    two_site_phase_area_true, nativeBondCurrent, c19Bond, LeanDirac.inner,
    basis, chi0, c19Weight, Fin.sum_univ_succ]
  ring

theorem two_site_phase_moment_inward_of_positive_imag (z : ℂ)
    (hz : 0 < z.im) :
    directedCurrentMoment twoSiteGeometry (twoSitePhaseState z)
      twoSiteCoordinate < 0 := by
  rw [two_site_phase_moment_formula]
  nlinarith

/-!
The fixed-amplitude phase family is not closed by the full centered update at
the simplest release.  With the candidate used above as both committed layers,
the false-site transverse Ψ acceleration is nonzero, while every member of the
phase family has the same false-site Ψ component.  Thus one free v40.5 update
leaves the family; the inward-current sign theorem is a kinematic result, not a
multi-step solution theorem.
-/

theorem two_site_phase_family_not_closed_one_step :
    ∀ z : ℂ,
      LeanGauge.advance 1 (c19Bond twoSiteGeometry) twoSiteState twoSiteState ≠
        twoSitePhaseState z := by
  intro z hEq
  have hcomp := congrArg (fun s : State Bool => s.psi false 1) hEq
  have hcomp' :
      2 * twoSiteState.psi false 1 - twoSiteState.psi false 1 +
          (1 : ℂ)^2 *
            (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 =
        (twoSitePhaseState z).psi false 1 := by
    simpa [LeanGauge.advance] using hcomp
  have hcurr : twoSiteState.psi false 1 = (1 : ℂ) := by
    simp [twoSiteState, basis]
  have hnext : (twoSitePhaseState z).psi false 1 = (1 : ℂ) := by
    simp [twoSitePhaseState, basis]
  rw [hcurr, hnext] at hcomp'
  have hzero :
      (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).psi false 1 = 0 := by
    have hsub := congrArg (fun w : ℂ => w - 1) hcomp'
    norm_num [sub_eq_add_neg, add_assoc, add_comm] at hsub
    exact hsub
  exact two_site_phase_twist_v40_5_acceleration_nonzero hzero

set_option maxHeartbeats 2000000 in
theorem two_site_phase_twist_chi_imaginary_response_differs :
    (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).chi false 0 ≠
      (LeanGauge.acceleration twoSiteState (c19Bond twoSiteGeometry)).chi true 0 := by
  intro hzero
  have himag := congrArg Complex.im hzero
  norm_num [LeanGauge.acceleration, LeanGauge.force, LeanGauge.probe,
    substratePotentialFirstVariation, substrateSitePotentialFirstVariation,
    substrateRadialWellFirstVariation, exteriorAreaBondFirstVariation,
    substrateChiSpringBondFirstVariation, bondAreaDifference,
    bondAreaFirstVariation, wedgeFirstVariation, wedgeSecondVariation,
    chiBondDifference, chiBondFirstVariation, c3RealPair, c3Zero,
    twoSiteState, twoSiteGeometry, c19Bond, c19Weight, stateLine,
    c3Line, c3Add, c3ScaleReal, difference, wedge, basis, density, chi0,
    Fintype.sum_bool, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Complex.normSq] at himag


end LeanNewton
end
