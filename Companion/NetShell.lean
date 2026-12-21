import Companion.NetLinks
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

private theorem balanced (i : CubicSite) :
    (∑ d, c19Weight d*rel i (nb i d)) = 0 := by
  have k (d) : rel i (nb i d) = ((c19Coord 1 d:ℝ)-c19Coord 2 d) := by
    simp [rel,lateral,stepAt]; ring
  simp only [k]
  norm_num [Fin.sum_univ_succ,c19Weight,c19Coord,Fin.succ]

/-- Center the exterior interval before taking absolute values. The
constant drops out because opposite bonds have opposite signed jumps. -/
theorem centered (n : ℕ) (i : CubicSite) (x : ℂ) (l u : ℝ)
    (hl : l ≤ 0) (hu : 0 ≤ u)
    (h : ∀ k ∈ Set.Icc 0 4, skew x (outerUnit k) ∈ Set.Icc l u) :
    |cost n i x - nbr (fun j => mask n j*(rel i j*skew x (inner 1))) i| ≤ 40*(u-l) := by
  have b (j : CubicSite) :
      |skew x (imageAt n j) - mask n j * skew x (inner 1) - 2*(u+l)| ≤ 2*(u-l) := by
    rw [abs_le]
    by_cases m : j ∈ pair n
    · rw [core_image _ m,show mask n j = 1 by simp [mask,tag,m],one_mul]
      constructor <;> linarith
    have e : skew x (imageAt n j) = count n j*skew x (outerUnit (count n j)) := by
      rw [imageAt,ite_eq_right m]
      simp [skew,count,Complex.mul_im,Complex.mul_re]
      ring
    have k : count n j ∈ Set.Icc 0 4 := hit_bounds n j
    rw [e,show mask n j = 0 by simp [mask,tag,m],zero_mul]
    have p := mul_le_mul_of_nonneg_left (h _ k).1 k.1
    have q := mul_le_mul_of_nonneg_left (h _ k).2 k.1
    constructor
    · linarith only [p,mul_le_mul_of_nonpos_right k.2 hl]
    · linarith only [q,mul_le_mul_of_nonneg_right k.2 hu]
  rw [show 40*(u-l) = 20*(2*(u-l)) by ring,← total_jump i, Finset.sum_mul]
  conv => lhs; arg 1; rw [← sub_zero (_ - _),← zero_mul (2*(u+l)),← balanced i]
  rw [cost,nbr,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro d _
  have p := (Flyby.Modes.wPos d).le
  have t := mul_le_mul_of_nonneg_left (b (nb i d))
    (mul_nonneg p (abs_nonneg (rel i (nb i d))))
  rw [← abs_of_nonneg p, ← abs_mul, ← abs_mul] at t
  rw [abs_mul (c19Weight d) (rel i (nb i d)),abs_of_nonneg p] at t
  convert t using 2
  ring

theorem left_sign {z w : ℂ} (hz : Box z 0.0028 0.0035 0.0038 0.0047)
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : 0 ≤ skew z w := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  dyadic_interval [prec := 60]

theorem right_sign {z w : ℂ} (hz : Box z 0.0014 0.0022 (-0.0029) (-0.0020))
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : skew z w ≤ 0 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  dyadic_interval [prec := 60]

theorem hub_sign {z w : ℂ} (hz : Box z 0.94 1.01 (-0.39) (-0.32))
    (hw : Box w (-0.1) (-0.09) 0.02 0.025) : skew z w ≤ 0 := by
  obtain ⟨p,q⟩ := hz
  obtain ⟨r,t⟩ := hw
  simp only [skew,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  dyadic_interval [prec := 60]

end LeanNewton.Weak
end
