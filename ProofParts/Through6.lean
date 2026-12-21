import Companion.Through5
import Companion.Batch4A
import ProofParts.Chunk4From12To24
import ProofParts.Chunk4From24To36
import ProofParts.Chunk4From36To48
import ProofParts.Chunk4From48To60
import ProofParts.Chunk4From60To72
import ProofParts.Chunk4From72To84
import ProofParts.Chunk4From84To96
import ProofParts.Chunk4From96To108
import ProofParts.Chunk4From108To120
import ProofParts.Chunk4From120To132
import ProofParts.Chunk4From132To144
import ProofParts.Chunk4From144To156
import ProofParts.Chunk4From156To168
import ProofParts.Chunk4From168To180
import ProofParts.Chunk4From180To192
import ProofParts.Chunk4From192To204
import ProofParts.Chunk4From204To216
import ProofParts.Chunk4From216To228
import ProofParts.Chunk4From228To240
import ProofParts.Chunk4From240To252
import ProofParts.Chunk4From252To264
import ProofParts.Chunk4From264To276
import ProofParts.Chunk4From276To288
import ProofParts.Chunk4From288To300
import ProofParts.Chunk4From300To312
import ProofParts.Chunk4From312To313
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

theorem checks4 : checkCols 4 = true := by join_checked 4

theorem bias_layer6 (n : ℕ) (far : 4 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < D ∧ X 3 < X 0 ∧
      (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
      (∀ k ≤ 4, 2 ≤ k → 2 * D < X (k+2) - X 0) ∧
      (∀ k ≤ 4, 0 < elapsed n a s k ∧ 0.09 * D < running n a s k) := by
  refine bias_through n 4 (by omega) far ?_ ε he
  intro j lo hi
  interval_cases j
  · exact checks3
  · exact checks4
#print axioms bias_layer6
end Drift.Certificate.Cert
end LeanNewton.Weak
end
