import LeanNewtonDerivation.Gradient
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace LeanNewton
open LeanEinstein Stage1Native Stage1Native.SharedAction Filter Topology MeasureTheory Set
open private c19_rescaled_measurable c19_rescaled_slice_limit c19_rescaled_bound
  c19SliceMajorant c19_rescaled_slice_integrable c19_rescaled_slice_integral sliceEnvelope
  from LeanGravityDerivation.Stage2.C19GreenLimit

/-! One-link Green differences. Use a tangential frequency difference
on each of two neighboring slices. The Gravity helpers are private in
the pinned release. Batteries opens the existing declarations locally. -/

private def weight (t : ℝ) (p : ℝ × ℝ) :=
  (Real.cos p.2 - Real.cos ((1+t)*p.2))/t

private theorem weight_bound (t : ℝ) (p : ℝ × ℝ) :
    |weight t p| ≤ |p.2| := by
  by_cases ht : t = 0
  · simp [weight, ht]
  rw [weight, abs_div, div_le_iff₀ (abs_pos.mpr ht)]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [show p.2 - (1+t)*p.2 = -(p.2*t) by ring, abs_neg, abs_mul]

private theorem moment_bound :
    Integrable (fun p : ℝ × ℝ => |p.2| * (2*c19SliceMajorant p)) := by
  let a : ℝ := 1/(24*Real.pi)
  have ha : 0 < a := by unfold a; positivity
  have bound := (integrable_radial_exp_div_radius (a/2) (by positivity)).const_mul
    (4*Real.pi * (2/a))
  apply bound.mono'
  · apply Measurable.aestronglyMeasurable
    unfold c19SliceMajorant transverseRadius
    fun_prop
  filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
  let r := transverseRadius p
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hy : |p.2| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith : p.2^2 ≤ p.1^2+p.2^2)
  have e : |p.2| ≤ (2/a)*Real.exp (a/2*r) := by
    apply hy.trans
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith [Real.add_one_le_exp (a/2*r)]
  change ‖|p.2| * (2*(2*Real.pi*(Real.exp (-a*r)/r)))‖ ≤
    4*Real.pi*(2/a)*(Real.exp (-(a/2)*r)/r)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right e (by positivity :
    0 ≤ 2*(2*Real.pi*(Real.exp (-a*r)/r)))).trans
  rw [show -(a/2)*r = a/2*r + -a*r by ring, Real.exp_add]
  exact le_of_eq (by ring)

private theorem residual_limit (t : ℕ → ℝ) :
    Tendsto (fun n => ∫ p, weight (t n) p * (c19RescaledSlice n p - poissonSlice p))
      atTop (𝓝 0) := by
  have meas : ∀ n, AEStronglyMeasurable (fun p =>
      weight (t n) p * (c19RescaledSlice n p - poissonSlice p)) volume := by
    intro n
    have hw : Measurable (weight (t n)) := by unfold weight; fun_prop
    have hp : Measurable poissonSlice := by unfold poissonSlice transverseRadius; fun_prop
    exact (hw.mul ((c19_rescaled_measurable n).sub hp)).aestronglyMeasurable
  have bound : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖weight (t n) p * (c19RescaledSlice n p - poissonSlice p)‖ ≤
        |p.2| * (2*c19SliceMajorant p) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
    have b := le_of_tendsto (c19_rescaled_slice_limit p hp).abs
      ((eventually_gt_atTop (0:ℕ)).mono fun k hk => c19_rescaled_bound k hk p hp)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (weight_bound _ _) ((abs_sub _ _).trans
      (by linarith [c19_rescaled_bound n hn p hp])) (abs_nonneg _) (abs_nonneg _)
  have lim : ∀ᵐ p : ℝ × ℝ ∂volume, Tendsto (fun n =>
      weight (t n) p * (c19RescaledSlice n p - poissonSlice p)) atTop (𝓝 0) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
    apply squeeze_zero_norm' (a := fun n => |p.2| * |c19RescaledSlice n p - poissonSlice p|)
    · exact Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (weight_bound _ _) (abs_nonneg _)
    simpa using (((c19_rescaled_slice_limit p hp).sub_const (poissonSlice p)).abs.const_mul |p.2|)
  simpa using tendsto_integral_filter_of_dominated_convergence
    _ (Eventually.of_forall meas) bound moment_bound lim

private def profile (b : ℝ) := Real.pi / Real.sqrt (1 + b^2)

private theorem profile_limit :
    Tendsto (fun t : ℝ => (profile 1 - profile (1+t))/t)
      (𝓝[≠] 0) (𝓝 (Real.pi / (2 * Real.sqrt 2))) := by
  have sq : HasDerivAt (fun x : ℝ => 1 + x^2) 2 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).pow 2).const_add 1
  have h : HasDerivAt profile (-(Real.pi / (2 * Real.sqrt 2))) 1 := by
    convert (hasDerivAt_const (1:ℝ) Real.pi).div (sq.sqrt (by norm_num))
      (by norm_num) using 1
    · rfl
    · norm_num
      ring
  convert h.tendsto_slope_zero.neg using 2
  · simp only [smul_eq_mul]; ring
  · ring

private def factor := ((2*Real.pi)^2)⁻¹

private def ray (m n : ℕ) : CubicSite := ![0, (m:ℤ), -(n:ℤ)]

private theorem swap_ray (m n : ℕ) :
    c19SliceKernel (ray m n) = c19SliceKernel (ray n m) := by
  rw [← c19_slice_kernel_swap 1 (ray m n)]
  have h : c19SwapSite 1 (ray m n) = ![0, -(n:ℤ), (m:ℤ)] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  simp [ray, c19SliceKernel, c19ShiftedSliceKernel, c19ShiftedSliceWave,
    c19ShiftedFrequencySlice, latticeSliceGreen, Real.cos_neg]

private theorem fourier (m n : ℕ) (hn : 0 < n) :
    (n:ℝ) * c19SliceKernel (ray m n) =
      factor * ∫ p, Real.cos ((m:ℝ)/n * p.2) * c19RescaledSlice n p := by
  rw [c19_rescaled_slice_integral (ray m n) n hn (by simp [ray])]
  simp [sliceEnvelope, ray, factor]

private theorem cosine_int (b : ℝ) (f : ℝ × ℝ → ℝ) (hf : Integrable f) :
    Integrable (fun p => Real.cos (b*p.2)*f p) := by
  have h : Continuous (fun p : ℝ × ℝ => Real.cos (b*p.2)) := by fun_prop
  apply hf.norm.mono' (h.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall fun p => by
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem error_identity (m n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : (m:ℝ)/n = 1+t) :
    factor * ((profile 1 - profile (1+t))/t +
      ∫ p, weight t p * (c19RescaledSlice n p - poissonSlice p)) =
      ((n:ℝ)*c19SliceKernel (ray n n) - (n:ℝ)*c19SliceKernel (ray m n))/t := by
  have hP : Integrable poissonSlice := by
    refine ((integrable_radial_exp_div_radius 1 (by norm_num)).const_mul
      (1/2:ℝ)).congr (Eventually.of_forall fun p => ?_)
    dsimp only [poissonSlice]
    rw [neg_one_mul]
    ring
  have form (b : ℝ) : (∫ p : ℝ × ℝ, Real.cos (b*p.2)*poissonSlice p) = profile b := by
    simpa [profile] using c19_poisson_cosine_transform 0 b
  have h := c19_rescaled_slice_integrable n hn
  have id (p : ℝ × ℝ) :
      weight t p * (c19RescaledSlice n p - poissonSlice p) =
      ((Real.cos (1*p.2)*c19RescaledSlice n p - Real.cos ((1+t)*p.2)*c19RescaledSlice n p)
      - (Real.cos (1*p.2)*poissonSlice p - Real.cos ((1+t)*p.2)*poissonSlice p))/t := by
    simp only [weight, one_mul]
    ring
  simp_rw [id]
  have subInt (f : ℝ × ℝ → ℝ) (hf : Integrable f) : Integrable (fun p =>
      Real.cos (1*p.2)*f p - Real.cos ((1+t)*p.2)*f p) :=
    (cosine_int 1 f hf).sub (cosine_int (1+t) f hf)
  rw [integral_div, integral_sub (subInt _ h) (subInt _ hP),
    integral_sub (cosine_int 1 _ h) (cosine_int _ _ h),
    integral_sub (cosine_int 1 _ hP) (cosine_int _ _ hP), form, form,
    fourier n n hn, fourier m n hn, ht, div_self (by positivity : (n:ℝ) ≠ 0)]
  ring

private def halfSlope : ℝ := factor*(Real.pi / (2*Real.sqrt 2))

private theorem adjacent_limit (m : ℕ → ℕ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝[≠] 0))
    (step : ∀ n : ℕ, 0 < n → (m n:ℝ)/n = 1+t n) :
    Tendsto (fun n : ℕ => ((n:ℝ)*c19SliceKernel (ray n n) -
      (n:ℝ)*c19SliceKernel (ray (m n) n))/t n) atTop (𝓝 halfSlope) := by
  have h := ((profile_limit.comp ht).add (residual_limit t)).const_mul factor
  rw [add_zero] at h
  exact h.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn =>
    error_identity (m n) n hn (step n hn))

/-- Diagonal sites. Incrementing n moves out by one C19 edge, length √2. -/
def diagonal (n : ℕ) : CubicSite := ![0, (n:ℤ), -(n:ℤ)]

private theorem plus_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (c19SliceKernel (ray n n) - c19SliceKernel (ray (n+1) n))) atTop (𝓝 halfSlope) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun n hn => show (n:ℝ)⁻¹ ≠ 0 by positivity⟩
  have step : ∀ n : ℕ, 0 < n → ((n+1:ℕ):ℝ)/n = 1+(n:ℝ)⁻¹ := by
    intro n hn
    push_cast
    field_simp
  exact (adjacent_limit (fun n => n+1) _ h step).congr fun n => by rw [div_inv_eq_mul]; ring

private theorem minus_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)^2 *
      (c19SliceKernel (ray n (n+1)) - c19SliceKernel (ray (n+1) (n+1))))
      atTop (𝓝 halfSlope) := by
  have hzero : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => -(n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hzero.neg,
      (eventually_gt_atTop 0).mono fun n hn => show -(n:ℝ)⁻¹ ≠ 0 from neg_ne_zero.mpr (by positivity)⟩
  have step : ∀ n : ℕ, 0 < n → ((n-1:ℕ):ℝ)/n = 1+ -(n:ℝ)⁻¹ := by
    intro n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
    ring
  have shift : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  apply ((adjacent_limit (fun n => n-1) _ h step).comp shift).congr
  intro n
  simp only [Function.comp_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_neg, div_inv_eq_mul]
  ring

/-- Pointwise far-field limit for consecutive sites. No averaging over releases. -/
theorem diagonal_gradient :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+1))))
      atTop (𝓝 (1 / (4*Real.pi*Real.sqrt 2))) := by
  have scale : Tendsto (fun n : ℕ => ((n:ℝ)/((n:ℝ)+1))^2) atTop (𝓝 1) := by
    have small : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right
        (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
    have f := (small.const_sub 1).pow 2
    rw [sub_zero, one_pow] at f
    apply f.congr
    intro n
    field_simp
    ring
  have z := plus_limit.add (scale.mul minus_limit)
  rw [one_mul, show halfSlope + halfSlope = 1/(4*Real.pi*Real.sqrt 2) by
    unfold halfSlope factor; field_simp; ring] at z
  apply z.congr
  intro n
  rw [swap_ray (n+1) n]
  change _ = (n:ℝ)^2 * (c19SliceKernel (ray n n) - c19SliceKernel (ray (n+1) (n+1)))
  field_simp
  ring

open LeanEinstein.Stage2
open scoped LeanEinstein.Stage2

/-- The unit source is calibrated by the derivative of native energy.
The signal is the measured relative clock deficit, on consecutive sites. -/
theorem adjacent_clock (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 *
      (deriv (fun s => relativeDent s k (diagonal n)) 0 -
       deriv (fun s => relativeDent s k (diagonal (n+1))) 0))
      atTop (𝓝 (coupling * sourceMass / Real.sqrt 2)) := by
  have d := (measured_point_response k).2.1
  have e : coupling * sourceMass / Real.sqrt 2 =
      1 / (4*Real.pi*Real.sqrt 2) / χref := by
    have hD := background_interior.2.1
    unfold coupling sourceMass
    field_simp
  rw [e]
  apply (diagonal_gradient.div_const χref).congr
  intro n
  rw [(d _).deriv, (d _).deriv]
  ring

/-- Transfer rule for an acceleration actually measured in diagonal links per
native time squared. One link has length √2 and the inner radius is n√2.
This lemma requires the full response law, including the normalization. -/
theorem transfer (A : ℕ → ℝ → ℝ) (F : ℝ) (k : ℕ)
    (law : ∀ n : ℕ, 0 < n → HasDerivAt (A n)
      (F * (deriv (fun s => relativeDent s k (diagonal n)) 0 -
            deriv (fun s => relativeDent s k (diagonal (n+1))) 0)) 0) :
    Tendsto (fun n : ℕ => ((n:ℝ)*Real.sqrt 2)^2 * (Real.sqrt 2 * deriv (A n) 0))
      atTop (𝓝 (2*F*coupling*sourceMass)) := by
  have p := (adjacent_clock k).const_mul ((Real.sqrt 2)^2*Real.sqrt 2*F)
  rw [show (Real.sqrt 2)^2*Real.sqrt 2*F*(coupling*sourceMass/Real.sqrt 2) =
    2*F*coupling*sourceMass by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; field_simp] at p
  apply p.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [(law n hn).deriv]
  ring

end LeanNewton
end
