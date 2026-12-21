import Companion.NetShell
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
attribute [local irreducible] dc changeAt wingA outerUnit inner

theorem central_cost (n : ℕ) : cost n (home n) (changeAt 1 1 1 25) ≤ -16.32 := by
  obtain ⟨u,_,z,_⟩ := constants 1 (by norm_num [Set.mem_Icc])
  have v := centered n (home n) _ (-0.022) 0 (by norm_num) (by norm_num)
    (fun k hk => ⟨(abs_le.mp (hub_edge z (constants k hk).2.1)).1,hub_sign z (constants k hk).2.1⟩)
  rw [only_far] at v
  have y : rel (home n) (far n) = 2 := by
    simp [rel,lateral,far,outward,mirror]; ring
  rw [y] at v
  linarith only [(abs_le.mp v).2,hub_core z u]


private theorem centered_cost (n : ℕ) (i : CubicSite) (x : ℂ) (a l u : ℝ)
    (hl : l ≤ 0) (hu : 0 ≤ u) (v : |skew x (inner 1)| ≤ a)
    (w : ∀ k ∈ Set.Icc 0 4, skew x (outerUnit k) ∈ Set.Icc l u) :
    |cost n i x| ≤ 2*a+40*(u-l) := by
  have t := (pair_bound n i _).trans (mul_le_mul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 2))
  have h := centered n i x l u hl hu w
  rw [abs_le] at t h ⊢
  constructor <;> linarith

theorem site_bound (n : ℕ) (hn : 0 < n) (i : CubicSite) :
    term n i ≤ -16.32*G n*mask n i + count n i*(0.059*|gap n i|+0.076*G n) := by
  have g := gap_pos n hn
  have k : count n i ∈ Set.Icc 0 4 := hit_bounds n i
  have t := k.1
  by_cases m : i ∈ pair n
  · have h : term n (home n) ≤ -16.32*G n := by
      rw [term,reflected_grad,mask_home,count_home,sector_home]
      have e : changeAt 1 1 (gap n (home n)) (25*G n) =
          (G n:ℂ)*changeAt 1 1 1 25 := by
        rw [change_split,change_split 1 1 1 25]
        simp only [G,Complex.ofReal_mul,Complex.ofReal_one]
        ring
      rw [e,cost_scale,mul_comm (-16.32)]
      exact mul_le_mul_of_nonneg_left (central_cost n) g.le
    rw [show mask n i = 1 by simp [mask,tag,m],mul_one]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    change i ∈ ({flip n (home n),home n} : Patch) at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact (odd_eq n (home n)).trans_le h
    exact h
  obtain ⟨u,_,_,p,q⟩ := constants _ k
  have cp := centered_cost n i _ 0.018 0 0.00057 (by norm_num) (by norm_num) (left_core p u)
    (fun l hl => ⟨left_sign p (constants l hl).2.1,(abs_le.mp (left_edge p (constants l hl).2.1)).2⟩)
  have cq := centered_cost n i _ 0.031 (-0.00035) 0 (by norm_num) (by norm_num) (right_core q u)
    (fun l hl => ⟨(abs_le.mp (right_edge q (constants l hl).2.1)).1,right_sign q (constants l hl).2.1⟩)
  rw [term,reflected_grad,show mask n i = 0 by simp [mask,tag,m],mul_zero,zero_add,
    change_split,wing_change,cost_add,cost_scale,cost_scale,cost_scale]
  have v := mul_le_mul_of_nonneg_left (show |cost n i (wingA (count n i))| ≤ 0.059 by linarith only [cp])
    (mul_nonneg (abs_nonneg (gap n i)) t)
  have w := mul_le_mul (sector_abs n hn i m)
    (show |cost n i (changeAt 0 (count n i) 0 1)| ≤ 0.076 by linarith only [cq])
    (abs_nonneg _) (mul_nonneg t g.le)
  have a := le_abs_self (gap n i*(count n i*cost n i (wingA (count n i))))
  have b := le_abs_self (sector n i*cost n i (changeAt 0 (count n i) 0 1))
  rw [abs_mul,abs_mul,abs_of_nonneg t] at a
  rw [abs_mul] at b
  linarith only [v,w,a,b]

theorem net_bound (n : ℕ) (hn : 0 < n)
    : (∑ i ∈ region n, term n i) ≤ -25.924*G n := by
  let v := fun i => 0.059*|gap n i|+0.076*G n
  have u : nbr v (home n) = 0.059*(26*G n)+0.076*G n*24 := by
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
  apply le_trans (Finset.sum_le_sum (s:=region n) fun i _ => site_bound n hn i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,w,weighted n v,y,u]
  exact le_of_eq (by ring)


end LeanNewton.Weak
end
