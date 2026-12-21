import Companion.RateSupport
import Companion.FoldSecond
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

def directed (n k : ℕ) (i : CubicSite) (d : C19Neighbor) : ℝ :=
  c19Weight d * rel i (nb i d) *
    skew (deriv (component n k i 1) 0) (component n k (nb i d) 1 0)

/-- Both product rule terms contribute equally after summation.
The k=3 instance has radius two about the original pair. -/
theorem native_sum (n k : ℕ) :
    layerRate n k = 2 * ∑ i ∈ reach (pair n) (k-1), ∑ d, directed n k i d := by
  let D := reach (pair n) (k-1)
  have l (i d) (m : i ∉ D) : directed n k i d = 0 := by
    simp [directed,dead_outside n k i m,skew]
  have r (i d) (m : nb i d ∉ D) : directed n k i d = 0 := by
    simp [directed,dead_outside n k _ m,skew]
  have split (i : CubicSite) (d : C19Neighbor) :
      c19Weight d * rel i (nb i d) *
        (bondRate n k i (nb i d) 1 + bondRate n k i (nb i d) 2) =
      directed n k i d + directed n k (nb i d) (c19Reverse d) := by
    simp [directed,bondRate,dead_channel,reverseSite,weightBack,rel,skew,Complex.mul_im]
    ring
  unfold layerRate
  simp only [split,Finset.sum_add_distrib]
  have inc : D ⊆ reach (pair n) (k+1) := reachMono (pair n) (by omega : k-1 ≤ k+1)
  rw [← Finset.sum_subset inc (f:=fun i => ∑ d, directed n k i d)
      (fun i _ m => Finset.sum_eq_zero (fun d _ => l i d m)),
    ← Finset.sum_subset inc (f:=fun i => ∑ d, directed n k (nb i d) (c19Reverse d))
      (fun i _ m => Finset.sum_eq_zero (fun d _ => r _ _ (by rwa [reverseSite]))),
    ← Flyby.Modes.reverseWhole D (directed n k) r l,two_mul]

theorem reading_of_last (n : ℕ) (hn : 3 ≤ n)
    (last : column n Entry.lo4 bounds ≤
      10^20 * (2 * ∑ i ∈ reach (pair n) 2, ∑ d, directed n 3 i d))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧
      track n a s 0 < track n a s 2 ∧ track n a s 3 < track n a s 0 ∧
      2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0 := by
  exact reading n hn ⟨second_bound n (by omega),by rw [native_sum]; exact last⟩ ε he

end Drift.Certificate
end LeanNewton.Weak
end
