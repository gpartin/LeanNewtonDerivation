import Companion.Even
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 280000
attribute [local irreducible] dc changeAt wingA outerUnit inner

theorem center_neg (n : ℕ) : cost n (home n) (changeAt 1 1 1 25) ≤ -13 := by
  obtain ⟨u,_,z,_⟩ := constants 1 (by norm_num [Set.mem_Icc])
  have v := estimate n (home n) _ 0.022 (by norm_num)
    (fun k hk => hub_edge z (constants k hk).2.1)
  rw [only_far] at v
  have y : rel (home n) (far n) = 2 := by
    simp [rel,lateral,far,outward,mirror]; ring
  rw [y] at v
  linarith only [(abs_le.mp v).2,hub_core z u]

theorem charge_bound (n : ℕ) (i : CubicSite) (x : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : |skew x (inner 1)| ≤ a) (w : ∀ k ∈ Set.Icc 0 4, |skew x (outerUnit k)| ≤ b) :
    |cost n i x| ≤ 8*a+80*b := by
  have u := estimate n i x b hb w
  have e : |nbr (fun j => mask n j*(rel i j*skew x (inner 1))) i| ≤ count n i*(2*a) := by
    change |∑ d, c19Weight d*(mask n (nb i d)*(rel i (nb i d)*skew x (inner 1)))| ≤
      (∑ d, c19Weight d*mask n (nb i d))*(2*a)
    rw [Finset.sum_mul]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro d _
    have p := (Flyby.Modes.wPos d).le
    have q : 0 ≤ mask n (nb i d) := by unfold mask tag; split <;> norm_num
    rw [← mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg p q),abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (jump_bound i d) v (abs_nonneg _) (by norm_num))
      (mul_nonneg p q)
  have t := e.trans (mul_le_mul_of_nonneg_right (show count n i ≤ 4 from (hit_bounds n i).2)
    (by positivity))
  rw [abs_le] at u t ⊢
  constructor <;> linarith

theorem sector_abs (n : ℕ) (hn : 0 < n) (i : CubicSite) (m : i ∉ pair n) :
    |sector n i| ≤ count n i*G n := by
  rw [sector_eq,show mask n i = 0 by simp [mask,tag,m],mul_zero,zero_mul,zero_sub,abs_neg]
  change |∑ d, c19Weight d*(mask n (nb i d)*gap n (nb i d))| ≤
    (∑ d, c19Weight d*mask n (nb i d))*G n
  rw [Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro d _
  by_cases y : nb i d ∈ pair n
  · have v : |gap n (nb i d)| = G n := by
      change nb i d ∈ ({flip n (home n),home n} : Patch) at y
      rcases Finset.mem_insert.mp y with l|l
      · rw [l,gap_flip,abs_neg]; exact abs_of_pos (gap_pos n hn)
      rw [Finset.mem_singleton.mp l]; exact abs_of_pos (gap_pos n hn)
    rw [show mask n (nb i d) = 1 by simp [mask,tag,y],one_mul,mul_one,abs_mul,
      abs_of_pos (Flyby.Modes.wPos d),v]
  simp [mask,tag,y]

theorem price (n : ℕ) (hn : 0 < n) (i : CubicSite) :
    term n i ≤ -13*G n*mask n i + count n i*(0.21*|gap n i|+0.29*G n) := by
  have g := gap_pos n hn
  have k : count n i ∈ Set.Icc 0 4 := hit_bounds n i
  have t := k.1
  by_cases m : i ∈ pair n
  · have h : term n (home n) ≤ -13*G n := by
      rw [term,reflected_grad,mask_home,count_home,sector_home]
      have e : changeAt 1 1 (gap n (home n)) (25*G n) =
          (G n:ℂ)*changeAt 1 1 1 25 := by
        rw [change_split,change_split 1 1 1 25]
        simp only [G,Complex.ofReal_mul,Complex.ofReal_one]
        ring
      rw [e,cost_scale,mul_comm (-13)]
      exact mul_le_mul_of_nonneg_left (center_neg n) g.le
    rw [show mask n i = 1 by simp [mask,tag,m],mul_one]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    change i ∈ ({flip n (home n),home n} : Patch) at m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact (odd_eq n (home n)).trans_le h
    exact h
  obtain ⟨u,_,_,p,q⟩ := constants _ k
  have cp := charge_bound n i _ 0.018 0.00057 (by norm_num) (by norm_num) (left_core p u)
    (fun l hl => left_edge p (constants l hl).2.1)
  have cq := charge_bound n i _ 0.031 0.00035 (by norm_num) (by norm_num) (right_core q u)
    (fun l hl => right_edge q (constants l hl).2.1)
  rw [term,reflected_grad,show mask n i = 0 by simp [mask,tag,m],mul_zero,zero_add,
    change_split,wing_change,cost_add,cost_scale,cost_scale,cost_scale]
  have v := mul_le_mul_of_nonneg_left (show |cost n i (wingA (count n i))| ≤ 0.21 by linarith only [cp])
    (mul_nonneg (abs_nonneg (gap n i)) t)
  have w := mul_le_mul (sector_abs n hn i m)
    (show |cost n i (changeAt 0 (count n i) 0 1)| ≤ 0.29 by linarith only [cq])
    (abs_nonneg _) (mul_nonneg t g.le)
  have a := le_abs_self (gap n i*(count n i*cost n i (wingA (count n i))))
  have b := le_abs_self (sector n i*cost n i (changeAt 0 (count n i) 0 1))
  rw [abs_mul,abs_mul,abs_of_nonneg t] at a
  rw [abs_mul] at b
  linarith only [v,w,a,b]

end LeanNewton.Weak
end
