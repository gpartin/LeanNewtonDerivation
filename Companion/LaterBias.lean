import Companion.Balance

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1300000

def exposure (n : ℕ) (a s : ℝ) (T : Finset ℕ) :=
  ∑ j ∈ T, tick n a s j * (track n a s j - track n a s 0)

def timeMean (n : ℕ) (a s : ℝ) :=
  exposure n a s {2,3,4} / (tick n a s 2 + tick n a s 3 + tick n a s 4)

theorem nonnegative_tick (n : ℕ) (a s : ℝ) (k : ℕ) : 0 ≤ tick n a s k := by
  change 0 ≤ After.reading ((q n a s k).chi (detector n))
  unfold After.reading
  positivity

/-- A reversal of the cumulative mean requires the later offsets to
erase the whole surplus from the first three moving endpoints. -/
theorem reversal_cost (n : ℕ) (a s : ℝ)
    (h : track n a s 0 - track n a s 3 < 0.8 * (track n a s 2 - track n a s 0))
    (g : 2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0)
    (T : Finset ℕ) (later : ∀ i ∈ T, 5 ≤ i)
    (r : offsets n a s ({2,3,4} ∪ T) ≤ 0) :
    2.2 * (track n a s 2 - track n a s 0) < -offsets n a s T := by
  have d : Disjoint ({2,3,4} : Finset ℕ) T := by
    apply Finset.disjoint_left.mpr
    intro j hj hx
    have := later j hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    omega
  unfold offsets at r ⊢
  rw [Finset.sum_union d] at r
  simp only [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)), Finset.sum_singleton] at r
  linarith only [h,g,r]

theorem clock_extension (n : ℕ) (a s : ℝ)
    (t : 0 < tick n a s 2) (v : 0 < tick n a s 3)
    (d : 0 < track n a s 2 - track n a s 0)
    (m : 0.09 * (track n a s 2 - track n a s 0) < timeOffset n a s)
    (g : 2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0) :
    0.09 * (track n a s 2 - track n a s 0) < timeMean n a s := by
  have z := nonnegative_tick n a s 4
  have k : 0.09 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0 :=
    by linarith only [d,g]
  unfold timeOffset at m
  dsimp only at m
  rw [lt_div_iff₀ (add_pos t v)] at m
  unfold timeMean exposure
  rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg (add_pos t v) z)]
  simp only [Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4}:Finset ℕ)),
    Finset.sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)), Finset.sum_singleton]
  linarith only [m,mul_le_mul_of_nonneg_left k.le z]

end LeanNewton.Weak.Drift
end
