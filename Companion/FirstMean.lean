import Companion.BiasFloor
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

open private per_source from Companion.Symmetry

theorem mean_flow (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < inward n s (a^2) + 1.8*base n s := by
  have p : 0 < n := by omega
  have j : DifferentiableAt ℝ (fun s => inward n s 0) 0 := by
    have w := smooth_stream n p
    unfold inward
    fun_prop
  obtain ⟨r,b⟩ := reference_zero n p
  have lim := (per_source _ j r).add
    ((per_source _ (smooth_base n p) b).const_mul 1.8)
  filter_upwards [lim.eventually (lt_mem_nhds (bias_slope n hn)),self_mem_nhdsWithin]
    with s v hs
  change 0 < inward n s 0 / s + 1.8 * (base n s / s) at v
  rw [← mul_div_assoc,← add_div,lt_div_iff₀ (show 0 < s from hs),zero_mul] at v
  have c : Continuous (fun a : ℝ => inward n s (a^2) + 1.8*base n s) :=
    ((inward_cont n s).comp (by fun_prop : Continuous (fun a : ℝ => a^2))).add continuous_const
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact c.continuousAt.eventually (lt_mem_nhds (by simpa using v))

/-- An inward mean position across release through the first overshoot.
The terminal displacement in the same window is strictly outward. -/
theorem first_mean (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      0 < After.load n s ∧ 0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      on_pair n a s ∧ nonnegative n a s ∧ leakage n s a < ε * After.load n s ∧
      track n a s 1 = track n a s 0 ∧
      track n a s 0 < track n a s 2 ∧
      (track n a s 2 - track n a s 0)/20 < track n a s 0 - track n a s 3 ∧
      track n a s 3 < track n a s 0 ∧
      track n a s 0 - track n a s 3 < 0.8 * (track n a s 2 - track n a s 0) ∧
      track n a s 0 < (track n a s 0 + track n a s 1 + track n a s 2 + track n a s 3) / 4 := by
  filter_upwards [overshoot n hn ε he,prepared n (by omega),mean_flow n hn] with s obs u neg
  obtain ⟨h,_,_,pos,_⟩ := u
  filter_upwards [obs,neg,self_mem_nhdsWithin] with a r b ha
  obtain ⟨free,l,t₂,t₃,core,nn,leak,rest,i,j,k⟩ := r
  have pa : 0 < a := ha
  let c := (1/19)*a^2 / After.load n s
  have pc : 0 < c := by unfold c; positivity
  have e : track n a s 2 - track n a s 0 = c * base n s := by
    rw [← rest,distance n a h 1 (by decide)]
    change (1/19)*flux n (q n a s 2)/After.load n s = _
    rw [first_flux n a h]
    unfold c
    ring
  have f : track n a s 3 - track n a s 2 = c * inward n s (a^2) := by
    rw [distance n a h 2 (by decide)]
    change (1/19)*flux n (q n a s 3)/After.load n s = _
    rw [inward_eq n a h]
    unfold c
    ring
  have v := mul_pos pc b
  refine ⟨free,l,t₂,t₃,core,nn,leak,rest,i,j,k,?_,?_⟩ <;> linarith only [e,f,v,rest,i]

end Drift.Certificate
end LeanNewton.Weak
end
