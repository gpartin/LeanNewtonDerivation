import LeanNewtonDerivation.BackgroundCriterion

noncomputable section
namespace LeanNewton
open BigOperators LeanDirac

/-! Exact four-coordinate formulas and an instantaneous norm bound for the
full v40.5 action on the two-site scalar channel.  The bound is conditional on
the four current coefficient norms being at most `M`; it is not a temporal
invariant. -/

def twoSiteScalarAccA (a b c d : ℂ) : ℂ :=
  (LeanGauge.acceleration (twoSiteScalarState a b c d)
    (c19Bond twoSiteGeometry)).psi false 1

def twoSiteScalarAccB (a b c d : ℂ) : ℂ :=
  (LeanGauge.acceleration (twoSiteScalarState a b c d)
    (c19Bond twoSiteGeometry)).psi true 1

def twoSiteScalarAccC (a b c d : ℂ) : ℂ :=
  (LeanGauge.acceleration (twoSiteScalarState a b c d)
    (c19Bond twoSiteGeometry)).chi false 0

def twoSiteScalarAccD (a b c d : ℂ) : ℂ :=
  (LeanGauge.acceleration (twoSiteScalarState a b c d)
    (c19Bond twoSiteGeometry)).chi true 0

macro "unfold_two_site_force" : tactic => `(tactic|
  simp (config := { maxSteps := 1000000 }) [LeanGauge.acceleration, LeanGauge.force,
    LeanGauge.probe, substratePotentialFirstVariation,
    substrateSitePotentialFirstVariation, substrateRadialWellFirstVariation,
    exteriorAreaBondFirstVariation, substrateChiSpringBondFirstVariation,
    bondAreaDifference, bondAreaFirstVariation, wedgeFirstVariation,
    wedgeSecondVariation, chiBondDifference, chiBondFirstVariation,
    c3RealPair, c3Zero, twoSiteScalarState, twoSiteGeometry, c19Bond,
    c19Weight, stateLine, c3Line, c3Add, c3ScaleReal, difference, wedge,
    basis, density, chi0, Fintype.sum_bool, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Complex.normSq, Complex.star_def])

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_accA_formula (a b c d : ℂ) :
    twoSiteScalarAccA a b c d =
      -(Complex.normSq c + Complex.normSq a) * a +
      (48 / (361 : ℝ)) * (d * b - c * a) * star c := by
  unfold twoSiteScalarAccA
  unfold_two_site_force
  apply Complex.ext <;> norm_num <;> push_cast <;> ring

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_accB_formula (a b c d : ℂ) :
    twoSiteScalarAccB a b c d =
      -(Complex.normSq d + Complex.normSq b) * b +
      (48 / (361 : ℝ)) * (c * a - d * b) * star d := by
  unfold twoSiteScalarAccB
  unfold_two_site_force
  apply Complex.ext <;> norm_num <;> push_cast <;> ring

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_accC_formula (a b c d : ℂ) :
    twoSiteScalarAccC a b c d =
      -(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c -
      Complex.normSq a * c +
      (48 / (361 : ℝ)) * (d * b - c * a) * star a -
      48 * (c - d) := by
  unfold twoSiteScalarAccC
  unfold_two_site_force
  apply Complex.ext <;> norm_num <;> push_cast <;> norm_cast <;> ring

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_accD_formula (a b c d : ℂ) :
    twoSiteScalarAccD a b c d =
      -(3 / (19 : ℝ)^8) * (Complex.normSq d - 361)^5 * d -
      Complex.normSq b * d +
      (48 / (361 : ℝ)) * (c * a - d * b) * star b -
      48 * (d - c) := by
  unfold twoSiteScalarAccD
  unfold_two_site_force
  apply Complex.ext <;> norm_num <;> push_cast <;> norm_cast <;> ring

def twoSiteScalarPsiAccelerationBound (M : ℝ) : ℝ :=
  2 * M^3 + (96 / 361) * M^3

def twoSiteScalarChiAccelerationBound (M : ℝ) : ℝ :=
  (3 / (19 : ℝ)^8) * (M^2 + 361)^5 * M +
    M^3 + (96 / 361) * M^3 + 96 * M

lemma two_site_normSq_le_sq_of_norm_le {z : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) :
    Complex.normSq z ≤ M^2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg z) hM).2 hz

lemma two_site_norm_mul_le_sq_of_norm_le {z w : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖z * w‖ ≤ M^2 := by
  rw [norm_mul]
  calc
    ‖z‖ * ‖w‖ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg w)
    _ ≤ M * M := mul_le_mul_of_nonneg_left hw hM
    _ = M^2 := by ring

lemma two_site_norm_delta_mul_le_two_sq {a b c d : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖d * b - c * a‖ ≤ 2 * M^2 := by
  calc
    ‖d * b - c * a‖ ≤ ‖d * b‖ + ‖c * a‖ := norm_sub_le _ _
    _ ≤ M^2 + M^2 := add_le_add
      (two_site_norm_mul_le_sq_of_norm_le hM hd hb)
      (two_site_norm_mul_le_sq_of_norm_le hM hc ha)
    _ = 2 * M^2 := by ring

lemma two_site_psi_acceleration_bound_of_formula {a b c d : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖-(Complex.normSq c + Complex.normSq a) * a +
        (48 / (361 : ℝ)) * (d * b - c * a) * star c‖ ≤
      twoSiteScalarPsiAccelerationBound M := by
  have hca := two_site_normSq_le_sq_of_norm_le hM ha
  have hcc := two_site_normSq_le_sq_of_norm_le hM hc
  have hdelta := two_site_norm_delta_mul_le_two_sq hM ha hb hc hd
  have hlocal : ‖-(Complex.normSq c + Complex.normSq a) * a‖ ≤ 2 * M^3 := by
    rw [norm_mul, norm_neg, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (add_nonneg
        (Complex.normSq_nonneg c) (Complex.normSq_nonneg a))]
    calc
      (Complex.normSq c + Complex.normSq a) * ‖a‖ ≤
          (M^2 + M^2) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (add_le_add hcc hca) (norm_nonneg a)
      _ ≤ (M^2 + M^2) * M := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 2 * M^3 := by ring
  have harea :
      ‖(48 / (361 : ℝ)) * (d * b - c * a) * star c‖ ≤ (96 / 361) * M^3 := by
    rw [norm_mul, norm_mul, norm_star]
    norm_num [norm_div]
    calc
      (48 / 361) * ‖d * b - c * a‖ * ‖c‖ ≤
          (48 / 361) * ((2 * M^2) * ‖c‖) := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdelta (norm_nonneg c))
            (by norm_num : (0 : ℝ) ≤ 48 / 361))
      _ ≤ (48 / 361) * ((2 * M^2) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hc (by positivity)) (by norm_num)
      _ = (96 / 361) * M^3 := by ring
  calc
    ‖-(Complex.normSq c + Complex.normSq a) * a +
        (48 / (361 : ℝ)) * (d * b - c * a) * star c‖ ≤
        ‖-(Complex.normSq c + Complex.normSq a) * a‖ +
          ‖(48 / (361 : ℝ)) * (d * b - c * a) * star c‖ := norm_add_le _ _
    _ ≤ 2 * M^3 + (96 / 361) * M^3 := add_le_add hlocal harea
    _ = twoSiteScalarPsiAccelerationBound M := rfl

lemma two_site_chi_acceleration_bound_of_formula {a b c d : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c -
        Complex.normSq a * c +
        (48 / (361 : ℝ)) * (d * b - c * a) * star a -
        48 * (c - d)‖ ≤ twoSiteScalarChiAccelerationBound M := by
  have hca := two_site_normSq_le_sq_of_norm_le hM ha
  have hcc := two_site_normSq_le_sq_of_norm_le hM hc
  have hdelta := two_site_norm_delta_mul_le_two_sq hM ha hb hc hd
  have hradial_abs : |Complex.normSq c - 361| ≤ M^2 + 361 := by
    calc
      |Complex.normSq c - 361| ≤ |Complex.normSq c| + |(361 : ℝ)| :=
        by simpa using (abs_sub_le (Complex.normSq c) (0 : ℝ) (361 : ℝ))
      _ = Complex.normSq c + 361 := by
        rw [abs_of_nonneg (Complex.normSq_nonneg c)]
        norm_num
      _ ≤ M^2 + 361 := add_le_add hcc (le_refl _)
  have hradial_pow : |Complex.normSq c - 361|^5 ≤ (M^2 + 361)^5 :=
    pow_le_pow_left₀ (abs_nonneg _) hradial_abs 5
  have hradial :
      ‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c‖ ≤
        (3 / (19 : ℝ)^8) * (M^2 + 361)^5 * M := by
    rw [norm_mul, norm_mul, norm_neg]
    norm_num [norm_div]
    have hcast : ‖(Complex.normSq c : ℂ) - 361‖ =
        |Complex.normSq c - 361| := by
      have h361 : (361 : ℂ) = ((361 : ℝ) : ℂ) := by norm_num
      rw [h361]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hcast]
    calc
      (3 / 16983563041) * |Complex.normSq c - 361|^5 * ‖c‖ ≤
          (3 / 16983563041) * ((M^2 + 361)^5) * ‖c‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hradial_pow (by norm_num)) (norm_nonneg c)
      _ ≤ (3 / 16983563041) * ((M^2 + 361)^5) * M :=
        mul_le_mul_of_nonneg_left hc (by positivity)
  have hlocal : ‖Complex.normSq a * c‖ ≤ M^3 := by
    have hk : ‖(Complex.normSq a : ℂ)‖ = Complex.normSq a := by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Complex.normSq_nonneg a)]
    rw [norm_mul, hk]
    calc
      Complex.normSq a * ‖c‖ ≤ M^2 * ‖c‖ :=
        mul_le_mul_of_nonneg_right hca (norm_nonneg c)
      _ ≤ M^2 * M := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = M^3 := by ring
  have harea :
      ‖(48 / (361 : ℝ)) * (d * b - c * a) * star a‖ ≤ (96 / 361) * M^3 := by
    rw [norm_mul, norm_mul, norm_star]
    norm_num [norm_div]
    calc
      (48 / 361) * ‖d * b - c * a‖ * ‖a‖ ≤
          (48 / 361) * ((2 * M^2) * ‖a‖) := by
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdelta (norm_nonneg a))
            (by norm_num : (0 : ℝ) ≤ 48 / 361))
      _ ≤ (48 / 361) * ((2 * M^2) * M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ha (by positivity)) (by norm_num)
      _ = (96 / 361) * M^3 := by ring
  have hspring : ‖48 * (c - d)‖ ≤ 96 * M := by
    rw [norm_mul]
    calc
      ‖(48 : ℂ)‖ * ‖c - d‖ = 48 * ‖c - d‖ := by norm_num
      _ ≤ 48 * (‖c‖ + ‖d‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ ≤ 96 * M := by nlinarith [hc, hd]
  calc
    ‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c -
        Complex.normSq a * c +
        (48 / (361 : ℝ)) * (d * b - c * a) * star a -
        48 * (c - d)‖ ≤
      ‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c‖ +
        ‖Complex.normSq a * c‖ +
        ‖(48 / (361 : ℝ)) * (d * b - c * a) * star a‖ +
        ‖48 * (c - d)‖ := by
      calc
        _ ≤ ‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c -
            Complex.normSq a * c +
            (48 / (361 : ℝ)) * (d * b - c * a) * star a‖ +
            ‖48 * (c - d)‖ := norm_sub_le _ _
        _ ≤
          (‖-(3 / (19 : ℝ)^8) * (Complex.normSq c - 361)^5 * c -
            Complex.normSq a * c‖ +
            ‖(48 / (361 : ℝ)) * (d * b - c * a) * star a‖) +
            ‖48 * (c - d)‖ := by
          gcongr
          exact norm_add_le _ _
        _ ≤ _ := by
          gcongr
          exact norm_sub_le _ _
    _ ≤ (3 / (19 : ℝ)^8) * (M^2 + 361)^5 * M +
          M^3 + (96 / 361) * M^3 + 96 * M := by
      nlinarith [hradial, hlocal, harea, hspring]
    _ = twoSiteScalarChiAccelerationBound M := rfl

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_action_acceleration_bound
    (M : ℝ) (hM : 0 ≤ M)
    (a b c d : ℂ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hc : ‖c‖ ≤ M) (hd : ‖d‖ ≤ M) :
    ‖twoSiteScalarAccA a b c d‖ ≤ twoSiteScalarPsiAccelerationBound M ∧
    ‖twoSiteScalarAccB a b c d‖ ≤ twoSiteScalarPsiAccelerationBound M ∧
    ‖twoSiteScalarAccC a b c d‖ ≤ twoSiteScalarChiAccelerationBound M ∧
    ‖twoSiteScalarAccD a b c d‖ ≤ twoSiteScalarChiAccelerationBound M := by
  constructor
  · rw [two_site_scalar_accA_formula]
    exact two_site_psi_acceleration_bound_of_formula hM ha hb hc hd
  constructor
  · rw [two_site_scalar_accB_formula]
    exact two_site_psi_acceleration_bound_of_formula hM hb ha hd hc
  constructor
  · rw [two_site_scalar_accC_formula]
    exact two_site_chi_acceleration_bound_of_formula hM ha hb hc hd
  · rw [two_site_scalar_accD_formula]
    exact two_site_chi_acceleration_bound_of_formula hM hb ha hd hc

end LeanNewton
end
