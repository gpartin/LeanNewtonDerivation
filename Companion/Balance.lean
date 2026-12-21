import Companion.ClockBias
import Companion.NoReturn

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1500000

/-- Signed position relative to release, summed over a finite set of
committed layers. All the causal support enters each position. -/
def offsets (n : ℕ) (a s : ℝ) (S : Finset ℕ) :=
  ∑ j ∈ S, (track n a s j - track n a s 0)

theorem by_current (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (S : Finset ℕ) :
    offsets n a s S = (1/19)*(∑ j ∈ S, total n s j a) / After.load n s := by
  simp only [offsets,cumulative n a h,total,← Finset.sum_div,← Finset.mul_sum]

/-- The highest degree in the last reading is absent from every earlier
one. This excludes exact cancellation as a polynomial identity. -/
theorem finite_balance (n : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < base n s) (l : 0 < After.load n s) (k : ℕ)
    (S : Finset ℕ) (lt : ∀ j ∈ S, j ≤ k+1) :
    {a | offsets n a s (insert (k+2) S) = 0}.Finite := by
  obtain ⟨p,c,Y,w,v,b⟩ := accumulate n h u k
  have earlier : Top (fun a => ∑ j ∈ S, (total n s j a:ℂ)) (c+p+(c+p)) 0 := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Top.zero (c+p+(c+p))
    | @insert j S hj ih =>
      have z := (b j (lt j (Finset.mem_insert_self j S))).add
        (ih fun i hi => lt i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert hj,zero_add] using z
  have nz : (fixedDrift n Y:ℂ) + 0 ≠ 0 := by
    rw [add_zero]
    exact_mod_cast w.pos.ne'
  apply ((v.add earlier).roots nz).subset
  intro a ha
  have nh : k+2 ∉ S := fun ha => by have := lt _ ha; omega
  change offsets n a s _ = 0 at ha
  rw [by_current n a h,Finset.sum_insert nh,div_eq_zero_iff] at ha
  have e := (mul_eq_zero.mp (ha.resolve_right l.ne')).resolve_left (by norm_num)
  simpa only [Set.mem_ofPred_eq,Complex.ofReal_zero,Complex.ofReal_add,Complex.ofReal_sum] using
    congrArg Complex.ofReal e

/-- One exceptional set for every finite collection of positions.
The result says nothing about the sign or a limiting time average. -/
theorem no_balance (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ E : Set ℝ, E.Countable ∧
      ∀ a ∉ E, ∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0 := by
  filter_upwards [prepared n hn] with s good
  obtain ⟨h,_,_,l,u⟩ := good
  let bad (S : Finset ℕ) := {a | (∃ j ∈ S, 2 ≤ j) ∧ offsets n a s S = 0}
  have small (S : Finset ℕ) : (bad S).Countable := by
    by_cases e : ∃ j ∈ S, 2 ≤ j
    · obtain ⟨j,hj,le⟩ := e
      have ne : S.Nonempty := ⟨j,hj⟩
      let k := S.max' ne - 2
      have mx : k+2 = S.max' ne := by
        have := Finset.le_max' S j hj
        unfold k
        omega
      have mem : k+2 ∈ S := mx.symm ▸ S.max'_mem ne
      have lt (i : ℕ) (hi : i ∈ S.erase (k+2)) : i ≤ k+1 := by
        obtain ⟨a,b⟩ := Finset.mem_erase.mp hi
        have := Finset.le_max' S i b
        omega
      have f := finite_balance n h u l k _ lt
      rw [Finset.insert_erase mem] at f
      exact f.countable.mono fun _ r => r.2
    simp [bad,e]
  refine ⟨⋃ S, bad S, Set.countable_iUnion small,?_⟩
  exact fun a ha S t z => ha (Set.mem_iUnion.mpr ⟨S,t,z⟩)

end LeanNewton.Weak.Drift
end
