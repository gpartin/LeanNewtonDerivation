import Companion.OddLinear
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def atom (x y : C) (p : P) : J :=
  ⟨x,fun i => if i = p then y else if i = rf p then y.neg else lit 0⟩

theorem rf_twice (p : P) : rf (rf p) = p := by simp [rf]

theorem reps_lt (i : P) (hi : i ∈ reps) : i.2.1 ≤ i.2.2 := by
  obtain ⟨e,h,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  have b := List.all_eq_true.mp checked.2 e h
  exact (of_decide_eq_true b).1

theorem membership (p : P) (m : p ∈ radiusTwo) : p ∈ reps ∨ rf p ∈ reps ∨ rf p = p := by
  rcases of_decide_eq_true (List.all_eq_true.mp checked_sites.2.2.2.1 p m) with e|e
  · rcases List.mem_append.mp e with b|b
    · exact Or.inl (List.mem_toFinset.mpr b)
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp b
    exact Or.inr (Or.inl (by rw [rf_twice]; exact List.mem_toFinset.mpr h))
  exact Or.inr (Or.inr e)

theorem atoms (n : ℕ) (p : P) (m : p ∈ radiusTwo) {a b : C} {x y : ℂ}
    (h : a.ok x) (t : b.ok y) :
    (atom a b p).ok n ⟨x,(ker (loc n p):ℂ)*y⟩ ⟨x,(ker (flip n (loc n p)):ℂ)*y⟩ := by
  let f (i : P) := if i = p then y else if i = rf p then -y else 0
  refine ⟨rfl,h,f,fun i => ?_,?_⟩
  · unfold f
    by_cases k : i = p
    · simpa only [atom,ite_eq_left k] using t
    by_cases r : i = rf p
    · simpa only [atom,ite_eq_right k,ite_eq_left r] using t.neg
    simpa only [atom,ite_eq_right k,ite_eq_right r] using zero_ok
  have g : combine n f = y * ↑(gap n (loc n p)) := by
    rcases membership p m with b|b|b
    · unfold combine
      rw [Finset.sum_eq_single_of_mem p b]
      · simp [f]
      intro i hi ne
      have z : i ≠ rf p := by
        rintro rfl
        have u := reps_lt _ hi
        have v := reps_lt _ b
        simp only [rf] at u
        omega
      simp [f,ne,z]
    · have z : p ∉ reps := by
        intro c
        have u := reps_lt _ b
        have v := reps_lt _ c
        simp only [rf] at u
        omega
      unfold combine
      rw [Finset.sum_eq_single_of_mem _ b]
      · have ne : rf p ≠ p := by intro e; exact z (e ▸ b)
        simp [f,ne,loc_flip,gap_flip]
      intro i hi ne
      have zz : i ≠ p := fun k => z (k ▸ hi)
      simp [f,ne,zz]
    have z : p ∉ reps := by
      intro c
      have u := reps_lt _ c
      have eq := congrArg (fun q : P => q.2.1) b
      simp [rf] at eq
      omega
    have e : flip n (loc n p) = loc n p := (loc_flip n p).symm.trans (congrArg (loc n) b)
    have r := gap_flip n (loc n p)
    rw [e] at r
    rw [show gap n (loc n p) = 0 by linarith]
    simp only [Complex.ofReal_zero,mul_zero,combine]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i ≠ p := fun k => z (k ▸ hi)
    simp [f,b,ne]
  rw [g]
  change y * ↑(ker (loc n p)-ker (flip n (loc n p)) : ℝ) = _
  rw [Complex.ofReal_sub]
  ring

theorem near_mem (n : ℕ) (p : P) : p ∈ radiusTwo ↔ loc n p ∈ reach (pair n) 2 := by
  rw [← radius_map,List.mem_toFinset,List.mem_map]
  simp [(loc_inj n).eq_iff]

theorem mirrored_mem (n : ℕ) (p : P) (m : p ∈ radiusTwo) :
    flip n (loc n p) ∈ reach (pair n) 2 := by
  have h : LightDeflection.Dynamic.reflected (mid (home n)) (reach (pair n) 2) =
      reach (pair n) 2 := supportMirror (home n) 1
  rw [← h]
  exact Finset.mem_image.mpr ⟨_,(near_mem n p).mp m,rfl⟩

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
