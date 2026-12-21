import Companion.Constants
import Companion.Total
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def skew (x y : ℂ) := (star x*y).im
def cost (n : ℕ) (i : CubicSite) (x : ℂ) :=
  ∑ d, c19Weight d*rel i (nb i d)*skew x (imageAt n (nb i d))
theorem core_image (n : ℕ) {i : CubicSite} (m : i ∈ pair n) : imageAt n i = inner 1 := by
  rw [imageAt,ite_eq_left m]
  change inner (count n i) = _
  change i ∈ ({far n,home n} : Patch) at m
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl
  · rw [show far n = flip n (home n) from rfl,count_flip,count_home]
  rw [count_home]
theorem cost_scale (n : ℕ) (i : CubicSite) (a : ℝ) (x : ℂ) :
    cost n i (a*x) = a*cost n i x := by
  simp only [cost,skew,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Complex.mul_im,Complex.mul_re]
  ring
theorem cost_add (n : ℕ) (i : CubicSite) (x y : ℂ) :
    cost n i (x+y) = cost n i x+cost n i y := by
  simp [cost,skew,add_mul,mul_add,Finset.sum_add_distrib]

theorem hub_core {z w : ℂ} (hz : Box z 0.94 1.01 (-0.39) (-0.32))
    (hw : Box w (-3.8) (-3.4) (-8.6) (-8.1)) : skew z w ≤ -8.6 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  dyadic_interval [prec := 60]

theorem hub_edge {z w : ℂ} (hz : Box z 0.94 1.01 (-0.39) (-0.32))
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : |skew z w| ≤ 0.022 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_le]
  dyadic_interval [prec := 60]

theorem left_core {z w : ℂ} (hz : Box z 0.0028 0.0035 0.0038 0.0047)
    (hw : Box w (-3.8) (-3.4) (-8.6) (-8.1)) : |skew z w| ≤ 0.018 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_le]
  dyadic_interval [prec := 60]

theorem left_edge {z w : ℂ} (hz : Box z 0.0028 0.0035 0.0038 0.0047)
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : |skew z w| ≤ 0.00057 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_le]
  dyadic_interval [prec := 60]

theorem right_core {z w : ℂ} (hz : Box z 0.0014 0.0022 (-0.0029) (-0.0020))
    (hw : Box w (-3.8) (-3.4) (-8.6) (-8.1)) : |skew z w| ≤ 0.031 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_le]
  dyadic_interval [prec := 60]

theorem right_edge {z w : ℂ} (hz : Box z 0.0014 0.0022 (-0.0029) (-0.0020))
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : |skew z w| ≤ 0.00035 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_le]
  dyadic_interval [prec := 60]

theorem estimate (n : ℕ) (i : CubicSite) (x : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ k ∈ Set.Icc 0 4, |skew x (outerUnit k)| ≤ a) :
    |cost n i x - nbr (fun j => mask n j*(rel i j*skew x (inner 1))) i| ≤ 20*(4*a) := by
  rw [← total_jump i,cost,nbr,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro d _
  let j := nb i d
  have pos := (Flyby.Modes.wPos d).le
  by_cases m : j ∈ pair n
  · rw [core_image _ m,show mask n j = 1 by simp [mask,tag,m]]
    rw [one_mul,← mul_assoc,sub_self,abs_zero]
    positivity
  have e : skew x (imageAt n j) = count n j*skew x (outerUnit (count n j)) := by
    rw [imageAt,ite_eq_right m]
    simp [skew,count,Complex.mul_im,Complex.mul_re]
    ring
  have u := hit_bounds n j
  have v := mul_le_mul u.2 (h _ u) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 4)
  rw [e,show mask n j = 0 by simp [mask,tag,m],zero_mul,mul_zero,sub_zero,abs_mul,
    abs_mul,abs_of_nonneg pos,abs_mul,abs_of_nonneg (show 0 ≤ count n j from u.1)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end LeanNewton.Weak
end
