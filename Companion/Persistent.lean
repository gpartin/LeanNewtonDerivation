import Companion.LaterBias
import Companion.KernelClosure

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1600000

/-- Unconditional fourth reading and mean through the reversal. The
localization predicates are still those for the first three layers. -/
theorem fourth_bias (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      X 1 = X 0 ∧ 0 < D ∧ D/20 < X 0 - X 3 ∧ X 0 - X 3 < 0.8 * D ∧
      2 * D < X 4 - X 0 ∧
      0.44 * D < (X 0 + X 1 + X 2 + X 3 + X 4)/5 - X 0 ∧
      0.09 * D < timeOffset n a s ∧ 0.09 * D < timeMean n a s := by
  filter_upwards [Cert.window Cert.kernel_checked n hn ε he,
    measured_bias n (by omega) ε he] with s x y
  filter_upwards [x,y] with a r w
  obtain ⟨f,b,c,t,d,v,u,g,m⟩ := r
  obtain ⟨_,_,p,_,j,k,_,_,_,i⟩ := w
  exact ⟨f,b,p,c,t,d,v,u,g,m,i,clock_extension n a s j k d i g⟩

/-- Select one arbitrarily weak probe for all finite observation windows.
The later-window theorem concerns exact cancellation of equal-layer
sums, independently of the clock-weighted early reading. -/
theorem same_probe (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < D ∧ X 3 < X 0 ∧ 2 * D < X 4 - X 0 ∧ 0.09 * D < timeMean n a s ∧
      (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
      (∀ T : Finset ℕ, (∀ j ∈ T, 5 ≤ j) →
        offsets n a s ({2,3,4} ∪ T) ≤ 0 → 2.2 * D < -offsets n a s T) := by
  filter_upwards [no_balance n (by omega),fourth_bias n hn ε he] with s r o
  obtain ⟨E,hE,h⟩ := r
  intro δ hd
  obtain ⟨v,hv,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp o
  have a0 : ¬ Set.Ioo 0 (min v δ) ⊆ E := fun p =>
    (not_le.mpr (lt_min (show 0 < v from hv) hd)) (Cardinal.Real.Ioo_countable_iff.mp (hE.mono p))
  obtain ⟨a,ha,ne⟩ := Set.not_subset.mp a0
  obtain ⟨p,t⟩ := ha
  obtain ⟨u,w⟩ := lt_min_iff.mp t
  obtain ⟨f,b,c,l,_,d,j,k,g,_,_,m⟩ := ok (show a ∈ Set.Ioo 0 v from ⟨p,u⟩)
  exact ⟨a,p,w,f,b,c,l,d,by linarith only [d,j],g,m,h a ne,reversal_cost n a s k g⟩

end LeanNewton.Weak.Drift
end
