import Companion.FirstRate
import Companion.NetBound
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

open private per_source from Companion.Symmetry

theorem overshoot_rate (n : ℕ) (hn : 2 ≤ n) :
    deriv (fun s => inward n s 0) 0 + 1.05 * deriv (base n) 0 < 0 := by
  have p : 0 < n := by omega
  have h := HasDerivAt.fun_sum (u:=region n) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => oriented n hn i d
  change deriv (fun s => ∑ i ∈ region n, ∑ d,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d*stream n s 0 i (nb i d)) 0 +
    1.05 * deriv (base n) 0 < 0
  rw [h.deriv,pair_total]
  linarith only [net_bound n p,first_bound n p,gap_pos n p]

theorem overshoot_flow (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      inward n s (a^2) + 1.05*base n s < 0 := by
  have p : 0 < n := by omega
  have j : DifferentiableAt ℝ (fun s => inward n s 0) 0 := by
    have w := smooth_stream n p
    unfold inward
    fun_prop
  obtain ⟨r,b⟩ := reference_zero n p
  have lim := (per_source _ j r).add
    ((per_source _ (smooth_base n p) b).const_mul 1.05)
  filter_upwards [lim.eventually (gt_mem_nhds (overshoot_rate n hn)),self_mem_nhdsWithin]
    with s v hs
  change inward n s 0 / s + 1.05 * (base n s / s) < 0 at v
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (show 0 < s from hs),zero_mul] at v
  have c : Continuous (fun a : ℝ => inward n s (a^2) + 1.05*base n s) :=
    ((inward_cont n s).comp (by fun_prop : Continuous (fun a : ℝ => a^2))).add continuous_const
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact c.continuousAt.eventually (gt_mem_nhds (by simpa using v))

/-- The return goes past release by more than one twentieth of the
initial inward excursion, even for arbitrarily small allowed leakage. -/
theorem overshoot (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      0 < After.load n s ∧ 0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      on_pair n a s ∧ nonnegative n a s ∧ leakage n s a < ε * After.load n s ∧
      track n a s 1 = track n a s 0 ∧
      track n a s 0 < track n a s 2 ∧
      (track n a s 2 - track n a s 0)/20 < track n a s 0 - track n a s 3 ∧
      track n a s 3 < track n a s 0 := by
  filter_upwards [reversal n hn ε he,prepared n (by omega),overshoot_flow n hn] with s obs u neg
  obtain ⟨h,_,_,pos,d⟩ := u
  filter_upwards [obs,neg,self_mem_nhdsWithin] with a r b ha
  obtain ⟨_,_,free,rest,t₂,t₃,_,core,nn,_,_,_,leak,_⟩ := r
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
  have v := mul_neg_of_pos_of_neg pc b
  have i := sub_pos.mp (e.symm ▸ mul_pos pc d : 0 < track n a s 2 - track n a s 0)
  refine ⟨free,pos,t₂,t₃,core,nn,leak,rest,i,?_,?_⟩ <;> linarith only [v,e,f,i]

end LeanNewton.Weak
end
