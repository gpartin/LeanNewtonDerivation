import Companion.FirstMean
import Companion.SignedCache
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

/-- Same small source and amplitude for all five readings.
Localization is asserted only to the end of the first overshoot.
The positions are sampled at equal lattice intervals. -/
theorem window (h : checkAll = true) (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧ X 1 = X 0 ∧ 0 < D ∧
      D/20 < X 0 - X 3 ∧ X 0 - X 3 < 0.8 * D ∧
      2 * D < X 4 - X 0 ∧
      0.44 * D < (X 0 + X 1 + X 2 + X 3 + X 4)/5 - X 0 := by
  filter_upwards [reading n hn (transfer h n hn) ε he,
    first_mean n (by omega) ε he] with s a b
  filter_upwards [a,b] with u v w
  obtain ⟨f,r,e,_,_,last⟩ := v
  obtain ⟨_,_,_,_,_,_,_,rest,x,y,_,z,_⟩ := w
  exact ⟨f,r,e,rest,sub_pos.mpr x,y,z,last,by linarith only [last,z,rest]⟩

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
