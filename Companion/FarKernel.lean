import Companion.MaterialCurrent
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace LeanNewton.Far
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LeanNewton.Weak LeanNewton.Weak.Drift LeanNewton.Weak.Drift.Certificate
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 700000

open MeasureTheory
open private c19_rescaled_measurable c19_rescaled_slice_limit c19_rescaled_bound
  c19SliceMajorant c19_rescaled_slice_integrable c19_rescaled_slice_integral sliceEnvelope
  from LeanGravityDerivation.Stage2.C19GreenLimit
open private moment_bound cosine_int from LeanNewtonDerivation.Adjacent

private def F (x b : ℝ) (n : ℕ) (p : ℝ × ℝ) :=
  Real.cos (x/n*p.1) * Real.cos ((1+b/n)*p.2) * c19RescaledSlice n p

private theorem intF (x b : ℝ) (n : ℕ) (hn : 0 < n) : Integrable (F x b n) := by
  have h := cosine_int (1+b/n) _ (c19_rescaled_slice_integrable n hn)
  have c : Continuous (fun p : ℝ × ℝ => Real.cos (x/n*p.1)) := by fun_prop
  apply h.norm.mono'
  · unfold F
    simpa only [Pi.mul_def,mul_assoc] using c.aestronglyMeasurable.mul h.aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    simp only [F,Real.norm_eq_abs,mul_assoc,abs_mul]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)

private theorem dif (b : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*(Real.cos p.2 - Real.cos ((1+b/n)*p.2)))
      atTop (𝓝 (Real.sin p.2 * (b*p.2))) := by
  have d : HasDerivAt (fun t : ℝ => Real.cos p.2 - Real.cos ((1+b*t)*p.2))
      (Real.sin p.2 * (b*p.2)) 0 := by
    simpa using! (((((hasDerivAt_id' (0:ℝ)).const_mul b).const_add 1).mul_const p.2).cos.const_sub (Real.cos p.2))
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun n hn => show (n:ℝ)⁻¹ ≠ 0 by positivity⟩
  simpa [smul_eq_mul,div_eq_mul_inv,Function.comp_def] using
    (hasDerivAt_iff_tendsto_slope_zero.mp d).comp h

private def pt (n : ℕ) (x b : ℤ) : CubicSite := ![x,(n:ℤ)+b,-(n:ℤ)]

private theorem rep (n : ℕ) (x b : ℤ) (hn : 0 < n) :
    (n:ℝ)*c19SliceKernel (pt n x b) = ((2*Real.pi)^2)⁻¹ * ∫ p, F x b n p := by
  rw [c19_rescaled_slice_integral _ n hn (by simp [pt])]
  simp [sliceEnvelope,pt,F,add_div,div_self (show (n:ℝ) ≠ 0 by positivity)]

def HasFar (f : ℕ → ℝ) := ∃ l : ℝ, Tendsto (fun n : ℕ => (n:ℝ)^2*f n) atTop (𝓝 l)

private theorem baseDiff (x b : ℤ) :
    HasFar (fun n => c19SliceKernel (pt n x 0) - c19SliceKernel (pt n x b)) := by
  let g := fun (n : ℕ) (p : ℝ × ℝ) => (n:ℝ)*(F x 0 n p - F x b n p)
  have eq (n p) : g n p = Real.cos ((x:ℝ)/n*p.1) *
      ((n:ℝ)*(Real.cos p.2 - Real.cos ((1+(b:ℝ)/n)*p.2))) * c19RescaledSlice n p := by
    simp only [g,F,zero_div,add_zero,one_mul]
    ring
  have bound : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × ℝ ∂volume,
      ‖g n p‖ ≤ |(b:ℝ)| * (|p.2| * (2*c19SliceMajorant p)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
    have r := c19_rescaled_bound n hn p hp
    have t := Real.abs_cos_sub_cos_le p.2 ((1+(b:ℝ)/n)*p.2)
    rw [show p.2 - (1+(b:ℝ)/n)*p.2 = -((b:ℝ)*p.2/n) by ring,abs_neg,abs_div,abs_mul] at t
    have d := (le_div_iff₀ (abs_pos.mpr (show (n:ℝ) ≠ 0 by positivity))).mp t
    rw [eq,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul]
    have q := mul_le_of_le_one_left (mul_nonneg (abs_nonneg (n:ℝ)) (abs_nonneg
      (Real.cos p.2 - Real.cos ((1+(b:ℝ)/n)*p.2)))) (Real.abs_cos_le_one ((x:ℝ)/n*p.1))
    rw [mul_comm] at d
    rw [← mul_assoc (|(b:ℝ)|) |p.2|]
    exact mul_le_mul (q.trans d) (by linarith [abs_nonneg (c19RescaledSlice n p)])
      (abs_nonneg _) (by positivity)
  have meas : ∀ᶠ n in atTop, AEStronglyMeasurable (g n) volume := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (((intF x 0 n hn).sub (intF x b n hn)).const_mul (n:ℝ)).aestronglyMeasurable
  have lim : ∀ᵐ p : ℝ × ℝ ∂volume, Tendsto (fun n => g n p) atTop
      (𝓝 (Real.sin p.2 * ((b:ℝ)*p.2) * poissonSlice p)) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ × ℝ)] with p hp
    simp_rw [eq]
    have t : Tendsto (fun n : ℕ => (x:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using ((((Real.continuous_cos.tendsto _).comp (t.mul_const p.1)).mul (dif b p)).mul (c19_rescaled_slice_limit p hp))
  have L := tendsto_integral_filter_of_dominated_convergence _ meas bound
    (moment_bound.const_mul |(b:ℝ)|) lim
  refine ⟨_,(L.const_mul (((2*Real.pi)^2)⁻¹)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [g,integral_const_mul,integral_sub (intF x 0 n hn) (intF x b n hn)]
  have u := rep n x 0 hn
  simp only [Int.cast_zero] at u
  linear_combination -(n:ℝ)*u + (n:ℝ)*rep n x b hn


theorem HasFar.sub {f g : ℕ → ℝ} (hf : HasFar f) (hg : HasFar g) :
    HasFar (fun n => f n - g n) := by
  obtain ⟨u,a⟩ := hf
  obtain ⟨v,b⟩ := hg
  exact ⟨u-v,by simpa only [mul_sub] using a.sub b⟩

theorem HasFar.offset {f : ℕ → ℝ} (hf : HasFar f) (d : ℤ) :
    HasFar (fun n => f ((n:ℤ)+d).toNat) := by
  let m (n : ℕ) := ((n:ℤ)+d).toNat
  obtain ⟨u,a⟩ := hf
  have mt : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_gt_atTop (k+d.natAbs)] with n hn
    unfold m; omega
  have b : Tendsto (fun n => (d:ℝ)/(m n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp mt)
  have h := ((b.const_sub 1).pow 2).mul (a.comp mt)
  rw [sub_zero,one_pow,one_mul] at h
  refine ⟨u,h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop d.natAbs] with n hn
  have eq : (m n:ℝ) = n + (d:ℝ) := by
    have e : (m n:ℤ) = (n:ℤ)+d := by unfold m; omega
    exact_mod_cast e
  have nz : (m n:ℝ) ≠ 0 := by exact_mod_cast (show m n ≠ 0 by unfold m; omega)
  change (1-(d:ℝ)/m n)^2 * ((m n:ℝ)^2 * f (m n)) = (n:ℝ)^2 * f (m n)
  field_simp
  rw [eq]
  ring

private def site (n : ℕ) (x y z : ℤ) : CubicSite := ![x,(n:ℤ)+y,-((n:ℤ)+z)]

private theorem rowDiff (x b c d : ℤ) :
    HasFar (fun n => c19SliceKernel (site n x b d) - c19SliceKernel (site n x c d)) := by
  obtain ⟨u,h⟩ := ((baseDiff x (c-d)).sub (baseDiff x (b-d))).offset d
  refine ⟨u,h.congr' ?_⟩
  filter_upwards [eventually_gt_atTop d.natAbs] with n hn
  have k (b : ℤ) : pt ((n:ℤ)+d).toNat x (b-d) = site n x b d := by
    funext j
    fin_cases j <;> simp [pt,site] <;> omega
  rw [k,k]
  ring

private theorem swap (n : ℕ) (x b d : ℤ) :
    c19SliceKernel (site n x b d) = c19SliceKernel (site n x d b) := by
  rw [← c19_slice_kernel_swap 1 (site n x b d)]
  have e : c19SwapSite 1 (site n x b d) = ![x,-((n:ℤ)+d),(n:ℤ)+b] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  simp [site,c19SliceKernel,c19ShiftedSliceKernel,c19ShiftedSliceWave,
    c19ShiftedFrequencySlice,latticeSliceGreen,-neg_add_rev]

theorem shiftedGap (p : P) : HasFar (fun n => gap n (loc n p)) := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,h⟩ := (rowDiff x y (z+1) (-z)).sub (rowDiff x (1-y) (-z) (z+1))
  refine ⟨u,h.congr fun n => ?_⟩
  have e (b c : ℤ) : loc n (x,b,c) = site n x b (-c) := by
    funext j; fin_cases j <;> simp [loc,home,diagonal,site]; omega
  unfold LeanNewton.Weak.gap
  change _ = (n:ℝ)^2 * (c19SliceKernel (loc n (x,y,z)) - c19SliceKernel (Weak.flip n (loc n (x,y,z))))
  rw [← loc_flip]
  change _ = (n:ℝ)^2 * (c19SliceKernel (loc n (x,y,z)) - c19SliceKernel (loc n (x,z+1,y-1)))
  dsimp only
  rw [e,e,show -(y-1) = 1-y by omega,swap n x (1-y) (z+1),swap n x (-z) (z+1)]
  ring

end LeanNewton.Far
end
