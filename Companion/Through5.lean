import Companion.BatchJoin
import Companion.Batch3A
import Companion.Batch3B
import Companion.Batch3C
import Companion.Batch3D
import Companion.Batch3E
import Companion.Batch3F
import Companion.Batch3G
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem checks3 : checkCols 3 = true := by join_checked 3

theorem bias_layer5 (n : ℕ) (far : 3 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < D ∧ X 3 < X 0 ∧
      (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
      (∀ k ≤ 3, 2 ≤ k → 2 * D < X (k+2) - X 0) ∧
      (∀ k ≤ 3, 0 < elapsed n a s k ∧ 0.09 * D < running n a s k) := by
  refine bias_through n 3 (by omega) far ?_ ε he
  intro j lo hi
  interval_cases j
  · exact checks3

end Drift.Certificate.Cert
end LeanNewton.Weak
end
