import Companion.GreenBudget
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

theorem in_region {n : ℕ} {i : CubicSite} (m : i ∈ expand (pair n)) : i ∈ region n :=
  reachMono (pair n) (show 1 ≤ 3 by decide) m

theorem out_count {n : ℕ} {i : CubicSite} (m : i ∉ expand (pair n)) : count n i = 0 := by
  simp [count,hits,tag,around m]
theorem clear_image {n : ℕ} {i : CubicSite} (m : i ∉ expand (pair n)) : imageAt n i = 0 := by
  rw [imageAt,ite_eq_right (smaller m),show hits (pair n) i = 0 from out_count m]
  simp

theorem weighted (n : ℕ) (f : CubicSite → ℝ) :
    (∑ i ∈ region n, count n i*f i) = nbr f (home n)+nbr f (far n) := by
  let g : Flyby.Bond := fun i d => c19Weight d * mask n (nb i d)*f i
  have e := Flyby.Modes.reverseWhole (region n) g
    (fun i d h => by
      have y : nb i d ∉ pair n := fun p => h (in_region (Finset.mem_union_left _ p))
      simp [g,mask,tag,y])
    (fun i d h => by
      have y : i ∉ expand (pair n) := fun p => h (in_region p)
      simp [g,mask,tag,around y])
  have step (i) : (∑ d, g (nb i d) (c19Reverse d)) = mask n i*nbr f i := by
    simp only [g,reverseSite,weightBack,nbr,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros; ring
  have eq (i) : count n i*f i = ∑ d, g i d := by
    change (∑ d, c19Weight d * mask n (nb i d))*f i = _
    rw [Finset.sum_mul]
  simp only [step] at e
  simp only [eq,e]
  rw [← Finset.sum_subset (show pair n ⊆ region n from
    fun i hi => in_region (Finset.mem_union_left _ hi)) (by intros i _ h; simp [mask,tag,h])]
  change (∑ i ∈ ({far n,home n} : Patch), mask n i * nbr f i) = _
  rw [Finset.sum_pair (radialLink (home n)).1.ne,mask_home,
    show mask n (far n) = 1 from (mask_flip n _).trans (mask_home n)]
  ring

theorem sum_bound (n : ℕ) (hn : 0 < n) (f : CubicSite → ℝ)
    (h : ∀ i, f i ≤ -13*G n*mask n i +
      count n i*(0.21*|gap n i|+0.29*G n)) :
    (∑ i ∈ region n, f i) < 0 := by
  let v := fun i => 0.21*|gap n i|+0.29*G n
  have u : nbr v (home n) = 0.21*(26*G n)+0.29*G n*24 := by
    rw [← budget n hn]
    unfold nbr v
    rw [Finset.mul_sum,← Flyby.Carrier.total,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros; ring
  have y : nbr v (far n) = nbr v (home n) := by
    change nbr v (flip n (home n)) = _
    simp only [nbr_flip,v,gap_flip,abs_neg]
  have w : (∑ i ∈ region n, mask n i) = 2 := by
    rw [← Finset.sum_subset (show pair n ⊆ region n from
      fun i hi => in_region (Finset.mem_union_left _ hi)) (by intros i _ hh; simp [mask,tag,hh])]
    change (∑ i ∈ ({far n,home n} : Patch), mask n i) = _
    rw [Finset.sum_pair (radialLink (home n)).1.ne,mask_home,
      show mask n (far n) = 1 from (mask_flip n _).trans (mask_home n)]
    norm_num
  apply lt_of_le_of_lt (Finset.sum_le_sum (s:=region n) fun i _ => h i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,w,weighted n v,y,u]
  linarith [gap_pos n hn]

theorem jump_bound (i : CubicSite) (d : C19Neighbor) : |rel i (nb i d)| ≤ 2 := by
  have r := (show ∀ d : C19Neighbor, -2 ≤ c19Coord 1 d-c19Coord 2 d ∧
    c19Coord 1 d-c19Coord 2 d ≤ 2 by decide) d
  unfold rel lateral
  rw [← Int.cast_sub,abs_le]
  simp only [stepAt]
  have y : -2 ≤ i 1+c19Coord 1 d-(i 2+c19Coord 2 d)-(i 1-i 2) ∧ i 1+c19Coord 1 d-(i 2+c19Coord 2 d)-(i 1-i 2) ≤ 2 := by omega
  exact_mod_cast y

theorem total_jump (i : CubicSite) :
    (∑ d, c19Weight d*|rel i (nb i d)|) = 20 := by
  have k (d) : rel i (nb i d) = ((c19Coord 1 d:ℝ)-c19Coord 2 d) := by
    simp [rel,lateral,stepAt]; ring
  simp only [k]
  norm_num [Fin.sum_univ_succ,c19Weight,c19Coord,Fin.succ]

end LeanNewton.Weak
end
