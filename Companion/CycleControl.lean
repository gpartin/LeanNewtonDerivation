import Companion.CycleLaw
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles

/- A logical control only. No claim that this sequence solves v40.5. -/
def testPath (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else if k = 2 then 1 else if k = 3 then -1/2 else
    if k = 4 then 5 else if k = 5 then 3 else if k = 6 then 4 else 2 + 1/(k:ℝ)

private theorem small_tail {k : ℕ} (l : 7 ≤ k) :
    testPath k = 2 + 1/(k:ℝ) ∧ 2 < testPath k ∧ testPath k < 3 := by
  have w : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have z : (0:ℝ) < k := zero_lt_one.trans w
  have up := one_div_lt_one_div_of_lt zero_lt_one w
  rw [div_one] at up
  simp only [testPath,ite_eq_right (show ¬ k ≤ 1 by omega),ite_eq_right (show k ≠ 2 by omega),
    ite_eq_right (show k ≠ 3 by omega),ite_eq_right (show k ≠ 4 by omega),ite_eq_right (show k ≠ 5 by omega),
    ite_eq_right (show k ≠ 6 by omega)]
  exact ⟨trivial,lt_add_of_pos_right _ (by positivity),by linarith only [up]⟩

theorem signs_do_not_suffice :
    testPath 1 = testPath 0 ∧ testPath 2 - testPath 0 = 1 ∧
    testPath 3 = -1/2 ∧
    (∀ k ≥ 4, 2 < testPath k - testPath 0) ∧
    (∀ k ≥ 2, ∀ i < k, testPath k ≠ testPath i) ∧
    (∀ k : ℕ, ((k:ℝ)+1)*0.09 < ∑ i ∈ Finset.range (k+1), testPath (i+2)) ∧
    ¬ Advances testPath := by
  have later (k : ℕ) (hk : 4 ≤ k) : 2 < testPath k := by
    by_cases l : 7 ≤ k
    · exact (small_tail l).2.1
    push Not at l
    interval_cases k <;> norm_num [testPath]
  refine ⟨by norm_num [testPath],by norm_num [testPath],by norm_num [testPath],?_,?_,?_,?_⟩
  · intro k hk
    rw [show testPath 0 = 0 by norm_num [testPath],sub_zero]
    exact later k hk
  · intro k hk i hi
    by_cases w : 7 ≤ k
    · obtain ⟨eq,lo,up⟩ := small_tail w
      by_cases t : 7 ≤ i
      · have g : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
        rw [eq,(small_tail t).1]
        have lt := one_div_lt_one_div_of_lt g (show (i:ℝ) < k by exact_mod_cast hi)
        exact ne_of_lt (by linarith only [lt])
      push Not at t
      interval_cases i <;> norm_num [show testPath 0 = 0 by norm_num [testPath],
        show testPath 1 = 0 by norm_num [testPath],show testPath 2 = 1 by norm_num [testPath],
        show testPath 3 = -1/2 by norm_num [testPath],show testPath 4 = 5 by norm_num [testPath],
        show testPath 5 = 3 by norm_num [testPath],show testPath 6 = 4 by norm_num [testPath]] <;>
        linarith only [lo,up]
    push Not at w
    interval_cases k <;> interval_cases i <;> norm_num [testPath]
  · intro k
    match k with
    | 0 => norm_num [testPath,Finset.sum_range_succ]
    | k+1 =>
      induction k with
      | zero => norm_num [testPath,Finset.sum_range_succ]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        push_cast at ih ⊢
        linarith only [ih,later (k+1+1+2) (by omega)]
  · intro a
    have bad := a 4 6 (by
      refine ⟨?_,?_,by decide,?_⟩
      · norm_num [Turn,testPath]
      · norm_num [Turn,testPath]
      intro i l r
      interval_cases i
      norm_num [Turn,testPath])
    norm_num [testPath] at bad

end Cycles
end LeanNewton.Weak.Drift
end
