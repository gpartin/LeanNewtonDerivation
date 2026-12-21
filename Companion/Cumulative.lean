import Companion.Reversal
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/-- The complete signed flow for one interval in the inward chart.
The expanding summation domain follows the support theorem. -/
def projectedFlow (n : ℕ) (a s : ℝ) (k : ℕ) :=
  LightDeflection.Matter.drift (reach (pair n) (k+1)) inwardChart (q n a s (k+1))

theorem cumulative (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (N : ℕ) :
    track n a s N - track n a s 0 =
      (1/19)*(∑ k ∈ Finset.range N, projectedFlow n a s k) / After.load n s := by
  induction N with
  | zero => simp
  | succ k ih =>
    have v : track n a s (k+1) - track n a s k =
        (1/19)*projectedFlow n a s k / After.load n s :=
      bodyVelocity (pairDressed (pair n) (driveAt (diagonal n) 0) a h)
        (reachMono (pair n) (le_refl (k+1))) inwardChart
    rw [Finset.sum_range_succ,mul_add,add_div,← ih,← v]
    ring

/-- A control on the very same launch with the source removed. -/
theorem unforced_stationary (n : ℕ) (a : ℝ) (N : ℕ) :
    track n a 0 N = track n a 0 0 := by
  have zero (k : ℕ) : projectedFlow n a 0 k = 0 := by
    have e := restZero (diagonal n) a k
    change LightDeflection.Matter.drift (reach (pair n) (k+1))
      LightDeflection.Release.axis (q n a 0 (k+1)) = 0 at e
    conv => rhs; rw [← zero_div (2:ℝ),← e]
    simp only [projectedFlow,LightDeflection.Matter.drift,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    unfold inwardChart LightDeflection.Release.axis
    ring
  apply sub_eq_zero.mp
  rw [cumulative n a environment.self_of_nhds.1]
  simp [zero]

end LeanNewton.Weak
end
