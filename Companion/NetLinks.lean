import Companion.Reversal
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

private theorem bond_bound (i : CubicSite) (d : C19Neighbor) :
    |c19Weight d * rel i (nb i d)| ≤ 2 := by
  have k : rel i (nb i d) = ((c19Coord 1 d:ℝ)-c19Coord 2 d) := by
    simp [rel,lateral,stepAt]; ring
  have h := (show ∀ b : C19Neighbor,
    |(if b.val < 6 then 2 else 1 : ℤ)*(c19Coord 1 b-c19Coord 2 b)| ≤ 2 by decide) d
  rw [k,c19Weight]
  split <;> rename_i p <;> simp only [p,↓reduceIte] at h <;> exact_mod_cast h

private def towards (i j : CubicSite) :=
  ∑ d, c19Weight d * ((if nb i d = j then (1:ℝ) else 0) * rel i (nb i d))

private theorem single_link (i j : CubicSite) :
    towards i j = 0 ∨ (|towards i j| ≤ 2 ∧ |rel i j| ≤ 2 ∧
      (0 ≤ rel i j → 0 ≤ towards i j) ∧ (rel i j ≤ 0 → towards i j ≤ 0)) := by
  by_cases p : ∃ d, nb i d = j
  · obtain ⟨d,rfl⟩ := p
    right
    unfold towards
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d)]
    · simp only [ite_true,one_mul]
      exact ⟨bond_bound i d,jump_bound i d,mul_nonneg (Flyby.Modes.wPos d).le,
        mul_nonpos_of_nonneg_of_nonpos (Flyby.Modes.wPos d).le⟩
    · intro b _ ne
      rw [ite_eq_right (show nb i b ≠ nb i d from fun h => ne (uniqueStep i h)),zero_mul,mul_zero]
  push Not at p
  left
  simp [towards,p]

/-- A site adjacent to both endpoints sees opposite projected signs. -/
theorem pair_bound (n : ℕ) (i : CubicSite) (v : ℝ) :
    |nbr (fun j => mask n j*(rel i j*v)) i| ≤ 2*|v| := by
  have e := (radialLink (home n)).1.ne
  have z (l : CubicSite) : mask n l =
      (if l = far n then 1 else 0) + (if l = home n then 1 else 0) := by
    change tag {outward (home n),home n} l = _
    by_cases m : l = outward (home n)
    · simp [tag,far,m,e]
    · simp [tag,far,m]
  have eq : nbr (fun j => mask n j*(rel i j*v)) i =
      (towards i (far n)+towards i (home n))*v := by
    simp only [nbr,z,towards,add_mul,Finset.sum_mul,mul_add,Finset.sum_add_distrib,mul_assoc]
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have dif : rel i (far n) = rel i (home n)+2 := by
    simp [rel,lateral,far,outward,mirror]; ring
  rcases single_link i (far n) with f|⟨f,r,p,_⟩ <;>
    rcases single_link i (home n) with h|⟨h,t,_,q⟩
  · norm_num [f,h]
  · simpa [f] using h
  · simpa [h] using f
  have pos := p (by linarith [(abs_le.mp t).1])
  have neg := q (by linarith [(abs_le.mp r).2])
  rw [abs_le] at h f ⊢
  constructor <;> linarith

end LeanNewton.Weak
end
