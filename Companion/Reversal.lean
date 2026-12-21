import Companion.Direction
import Companion.Weights
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

theorem negative_derivative (n : ℕ) (hn : 2 ≤ n) :
    deriv (fun s => inward n s 0) 0 < 0 := by
  have h := HasDerivAt.fun_sum (u:=region n) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => oriented n hn i d
  change deriv (fun s => ∑ i ∈ region n, ∑ d,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d*stream n s 0 i (nb i d)) 0 < 0
  rw [h.deriv,pair_total]
  exact div_neg_of_neg_of_pos (sum_bound n (by omega) _ (price n (by omega))) (by norm_num)

open private per_source from Companion.Symmetry

/-- The clock correction cannot restore the inward sign. -/
theorem tilt_negative (n : ℕ) (hn : 2 ≤ n) : tilt n < 0 := by
  have p : 0 < n := by omega
  have u := per_source (base n) (smooth_base n p) (reference_zero n p).2
  have b : 0 ≤ deriv (base n) 0 := by
    apply ge_of_tendsto u
    filter_upwards [prepared n p,self_mem_nhdsWithin] with s e hs
    exact (div_pos e.2.2.2.2 (show 0 < s from hs)).le
  have v : 0 ≤ reading3 n 0 0 := by unfold reading3; positivity
  unfold tilt
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (negative_derivative n hn)
    (by norm_num : (0:ℝ) < 1/19)).trans_le (mul_nonneg b v))

theorem outward_current (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, inward n s (a^2) < 0 := by
  have p : 0 < n := by omega
  have j : DifferentiableAt ℝ (fun s => inward n s 0) 0 := by
    have w := smooth_stream n p
    unfold inward
    fun_prop
  have lim := per_source _ j (reference_zero n p).1
  filter_upwards [lim.eventually (gt_mem_nhds (negative_derivative n hn)),self_mem_nhdsWithin]
    with s v hs
  change inward n s 0 / s < 0 at v
  rw [div_lt_iff₀ (show 0 < s from hs),zero_mul] at v
  have c : Continuous (fun a : ℝ => inward n s (a^2)) :=
    (inward_cont n s).comp (by fun_prop : Continuous (fun a : ℝ => a^2))
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact c.continuousAt.eventually (gt_mem_nhds (by simpa using v))

set_option maxHeartbeats 380000
/-- A single unpushed trial. The second displacement is outward even when
the positive exterior excess is less than any specified fraction. -/
theorem reversal (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      speed n a s 2 < 0 ∧ speed n a s 2 < speed n a s 1 ∧
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      track n a s 1 = track n a s 0 ∧
      0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      0 < speed n a s 1 ∧
      on_pair n a s ∧ nonnegative n a s ∧
      (∀ i ∉ pair n, ∀ k ≤ 2, weight n a s k i = 0) ∧
      (∀ i ∉ expand (pair n), weight n a s 3 i = 0) ∧
      (∀ i ∈ shell n, 0 < weight n a s 3 i) ∧
      leakage n s a < ε * After.load n s ∧
      (speed n a s 1 < speed n a s 2 ↔ 0 < margin n s (a^2)) := by
  have p : 0 < n := by omega
  filter_upwards [localized n p ε he,prepared n p,outward_current n hn] with s obs u neg
  obtain ⟨h,_,_,pos,_⟩ := u
  filter_upwards [obs,neg,self_mem_nhdsWithin] with a r b ha
  have v := r.2.2.2.1
  have c := r.2.2.2.2.1
  have z : speed n a s 2 < 0 := by
    change (track n a s (2+1)-track n a s 2)/tick n a s 3 < 0
    rw [distance n a h 2 (by decide)]
    change (1/19)*(flux n (q n a s 3))/After.load n s/tick n a s 3 < 0
    rw [inward_eq n a h]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (show 0 < a from ha)) b)) pos) v
  exact ⟨z,z.trans c,r⟩

end LeanNewton.Weak
end
