import Companion.Calibration

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

/-- Incident weight of the two central sites as seen from i. -/
def tag (A : Patch) (j : CubicSite) : ℝ := if j ∈ A then 1 else 0
def hits (A : Patch) (i : CubicSite) := ∑ d, c19Weight d * tag A (nb i d)

private theorem one_weight (i j : CubicSite) :
    (∑ d, c19Weight d*(if nb i d = j then (1:ℝ) else 0)) ≤ 2 := by
  by_cases p : ∃ d, nb i d = j
  · obtain ⟨d,rfl⟩ := p
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
    · simp only [ite_true,mul_one]
      unfold c19Weight
      split <;> norm_num
    · intro b _ ne
      rw [ite_eq_right (show nb i b ≠ nb i d from fun h => ne (uniqueStep i h)),mul_zero]
  · push Not at p
    simp [p]

private theorem edge_weight (d : C19Neighbor) : 1 ≤ c19Weight d := by
  unfold c19Weight
  split <;> norm_num

theorem hit_bounds (n : ℕ) (i : CubicSite) : hits (pair n) i ∈ Set.Icc 0 4 := by
  let j := diagonal n
  let k := outward j
  have e := (radialLink j).1.ne
  have z (l : CubicSite) : tag (pair n) l =
      (if l = k then 1 else 0) + (if l = j then 1 else 0) := by
    change tag {outward j,j} l = _
    by_cases m : l = outward j
    · simp [tag,k,m,e]
    · simp [tag,k,m]
  constructor
  · exact Finset.sum_nonneg fun d _ => mul_nonneg (le_trans zero_le_one (edge_weight d))
      (by unfold tag; split <;> norm_num)
  simp only [hits,z,mul_add,Finset.sum_add_distrib]
  linarith only [one_weight i k,one_weight i j]

theorem hit_pos (n : ℕ) {i : CubicSite} (hi : i ∈ shell n) : 1 ≤ hits (pair n) i := by
  obtain ⟨inE,out⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp inE).resolve_left out)
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
  unfold hits
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => c19Weight b*tag (pair n) (nb (nb j d) b))
    (fun b _ => mul_nonneg (le_trans zero_le_one (edge_weight b))
      (by unfold tag; split <;> norm_num)) (Finset.mem_univ (c19Reverse d)))
  rw [reverseSite,tag,ite_eq_left hj,mul_one]
  exact edge_weight _

def imageAt (n : ℕ) (i : CubicSite) :=
  if i ∈ pair n then inner (hits (pair n) i)
  else (hits (pair n) i:ℂ)*outerUnit (hits (pair n) i)

theorem projected (n : ℕ) (i : CubicSite) :
    wave χref (1/361) (3/19^8) LeanMetric.alpha carrier (Real.sqrt bath) offset
      (tag (pair n) i) (hits (pair n) i) = imageAt n i := by
  unfold tag imageAt
  split
  · rfl
  · exact wing_scale _ _ _ _ _ _ _ _

theorem inward_sum (n : ℕ) {i : CubicSite} (hi : i ∈ shell n) :
    0 < ∑ d, c19Weight d * (star (imageAt n i) * imageAt n (nb i d)).im := by
  let k := hits (pair n) i
  have hk : 1 ≤ k := hit_pos n hi
  have pv := (calibrated_bounds k (hit_bounds n i)).2
  have step (j : CubicSite) :
      k * (0.48*tag (pair n) j-0.014) ≤ (star (imageAt n i)*imageAt n j).im := by
    have hj := hit_bounds n j
    obtain ⟨c,u⟩ := calibrated_bounds _ hj
    have est := link_bound _ _ _ hj pv u _ c (j ∈ pair n)
    rw [imageAt,ite_eq_right (Finset.mem_sdiff.mp hi).2,star_mul,
      show star (hits (pair n) i:ℂ) = (k:ℂ) by simp [k],mul_comm _ (k:ℂ),mul_assoc,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left est (le_trans zero_le_one hk)
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum (s := Finset.univ) fun d _ =>
    mul_le_mul_of_nonneg_left (step (nb i d)) (le_trans zero_le_one (edge_weight d)))
  have eq (w z : ℝ) : w*(k*(0.48*z-0.014)) = k*(0.48*(w*z)-0.014*w) := by ring
  simp only [eq,← Finset.mul_sum,Finset.sum_sub_distrib,Flyby.Carrier.total]
  change 0 < k*(0.48*k-0.014*24)
  exact mul_pos (by linarith) (by linarith)

end LeanNewton.Weak
end
