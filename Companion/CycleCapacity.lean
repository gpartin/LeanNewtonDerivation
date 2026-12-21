import Companion.CycleRelease
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles

/-- Charge conservation bounds the signed center relative to the original
pair even when the exterior charge has mixed signs. -/
theorem pair_capacity (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (k : ℕ) (inner : 0 < weight n a s 0 (diagonal n))
    (outer : 0 < weight n a s k (outward (diagonal n))) :
    (track n a s k - track n a s 0 - 1) * After.load n s < escape n a s k := by
  have total : (∑ i ∈ reach (pair n) k, weight n a s k i) = After.load n s := by
    have e := bodyConserved (dressed_pair n a h) (n:=k) (le_refl _)
    simp only [LightDeflection.Matter.moment,one_mul] at e
    change (∑ i ∈ reach (pair n) k, weight n a s k i) = ∑ i ∈ pair n, weight n a s 0 i at e
    rw [initial n a s] at e
    simpa only [After.load,amount,LightDeflection.Matter.moment,one_mul,weight,q] using e
  have sub : pair n ⊆ reach (pair n) k := reachMono (pair n) (Nat.zero_le k)
  have balance : (∑ i ∈ outside n k, weight n a s k i) +
      (weight n a s k (outward (diagonal n)) + weight n a s k (diagonal n)) =
      After.load n s := by
    have eq : (∑ i ∈ outside n k, weight n a s k i) +
        (∑ i ∈ pair n, weight n a s k i) = After.load n s :=
      (Finset.sum_sdiff sub).trans total
    rwa [pair,LightDeflection.Release.pairSet,Finset.sum_pair (radialLink (diagonal n)).1.ne] at eq
  have ext : tailAt n a s k - (∑ i ∈ outside n k, weight n a s k i) ≤ escape n a s k := by
    unfold tailAt escape
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [add_mul,one_mul,add_comm]
    exact sub_le_iff_le_add.mpr (by
      linarith only [le_abs_self (arm n i * weight n a s k i),
        abs_mul (arm n i) (weight n a s k i),neg_le_abs (weight n a s k i)])
  rw [sub_mul,one_mul,track_split n h u a,gainAt]
  linarith only [ext,inner,outer,balance]

/-- Even infinitely many advancing peaks would not guarantee a
nonvanishing step. Either increments tend to zero or the signed chart
leaves every bounded region. -/
theorem alternatives {x : ℕ → ℝ} (wins : Advances x) (p : ℕ → ℕ)
    (turns : ∀ k, Consecutive x (p k) (p (k+1))) :
    Tendsto (fun k => x (p (k+1)) - x (p k)) atTop (𝓝 0) ∨
      Tendsto (fun k => x (p k)) atTop atTop := by
  have mono : Monotone (fun k => x (p k)) :=
    monotone_nat_of_le_succ fun k => (wins _ _ (turns k)).le
  by_cases bounded : BddAbove (Set.range (fun k => x (p k)))
  · left
    have lim := tendsto_atTop_ciSup mono bounded
    simpa only [Function.comp_def,sub_self] using ((lim.comp (tendsto_add_atTop_nat 1)).sub lim)
  right
  apply mono.tendsto_atTop_atTop
  intro b
  obtain ⟨_,⟨k,rfl⟩,lt⟩ := not_bddAbove_iff.mp bounded b
  exact ⟨k,lt.le⟩

theorem confined_gains_vanish (n : ℕ) {s a ε : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (wins : Advances (track n a s)) (p : ℕ → ℕ)
    (turns : ∀ k, Consecutive (track n a s) (p k) (p (k+1)))
    (stay : ∀ k, Confined n (p k) s a ε) :
    Tendsto (fun k => track n a s (p (k+1)) - track n a s (p k)) atTop (𝓝 0) := by
  rcases alternatives wins p turns with ok|far
  · exact ok
  obtain ⟨k,lo⟩ := (far.eventually (eventually_ge_atTop (track n a s 0 + 1 + ε))).exists
  obtain ⟨ok,leak,_⟩ := stay k (p k) le_rfl
  have inner := (stay k 0 (Nat.zero_le _)).1 (diagonal n)
    (by simp [pair,LightDeflection.Release.pairSet])
  have outer := ok (outward (diagonal n)) (by simp [pair,LightDeflection.Release.pairSet])
  have b := (mul_lt_mul_iff_left₀ u).mp ((pair_capacity n h u a (p k) inner outer).trans leak)
  exact (by linarith only [b,lo] : False).elim

end Cycles
end LeanNewton.Weak.Drift
end
