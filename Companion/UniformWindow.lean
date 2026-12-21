import Companion.LongWindow

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1500000

/-- One nonzero probe for every observation time, or a common finite
deadline for losing the requested margin over the whole closed band.
The horizon-dependent choices on the right cannot shrink to zero. -/
theorem fixed_release_iff (n : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) {lo hi : ℝ} (b : 0 < lo)
    (t : ∀ a ∈ Set.Icc lo hi, 0 < tick n a s 2) (r : ℝ) :
    (∃ a ∈ Set.Icc lo hi, ∀ k, r * (track n a s 2 - track n a s 0) ≤ running n a s k) ↔
    ∀ N : ℕ, ∃ a ∈ Set.Icc lo hi, ∀ k ≤ N, 0 ≤ scoreAt n s r k a := by
  constructor
  · rintro ⟨a,ha,p⟩ N
    exact ⟨a,ha,fun k _ => (score_test n h u (b.trans_le ha.1) (t a ha) r k).1.mp (p k)⟩
  intro w
  choose x hx ex using w
  obtain ⟨a,ha,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨a,ha,fun k => (score_test n h u (b.trans_le ha.1) (t a ha) r k).1.mpr ?_⟩
  apply ge_of_tendsto ((score_cont n s r k).continuousAt.tendsto.comp lim)
  filter_upwards [eventually_ge_atTop k] with j hj
  exact ex (φ j) k (hj.trans (inc.id_le j))

/-- The first three prefixes are unconditional, including the outward
overshoot. All amplitudes in a positive interval have these properties. -/
theorem start_band (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ →
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < δ ∧
      (∀ a ∈ Set.Icc lo hi,
        let X := track n a s
        Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
        on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
        0 < tick n a s 2 ∧ X 0 < X 2 ∧ X 3 < X 0 ∧ X 0 < X 4 ∧
        ∀ k ≤ 2, 0.09 * (X 2 - X 0) < running n a s k) ∧
      (∀ r : ℝ,
       (∃ a ∈ Set.Icc lo hi, ∀ k, r * (track n a s 2 - track n a s 0) ≤ running n a s k) ↔
       ∀ N : ℕ, ∃ a ∈ Set.Icc lo hi, ∀ k ≤ N, 0 ≤ scoreAt n s r k a) := by
  filter_upwards [prepared n (by omega),fourth_bias n hn ε he,measured_bias n (by omega) ε he]
    with s data f m
  obtain ⟨h,_,_,u,_⟩ := data
  intro δ hd
  obtain ⟨v,hv,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (f.and m)
  obtain ⟨hi,hh,hh'⟩ := exists_between (lt_min (show 0 < v from hv) hd)
  obtain ⟨lo,hl,hl'⟩ := exists_between hh
  have inside (a) (ha : a ∈ Set.Icc lo hi) : a ∈ Set.Ioo 0 v :=
    ⟨hl.trans_le ha.1,ha.2.trans_lt (lt_min_iff.mp hh').1⟩
  refine ⟨lo,hi,hl,hl',(lt_min_iff.mp hh').2,?_,fun r =>
    fixed_release_iff n h u hl (fun a ha => (ok (inside a ha)).2.2.2.2.2.1) r⟩
  intro a ha
  obtain ⟨⟨free,b,p,l,_,d,rev,_,g,_,m1,m2⟩,_,_,_,_,t,_⟩ := ok (inside a ha)
  refine ⟨free,b,p,l,t,sub_pos.mp d,by linarith only [d,rev],by linarith only [d,g],?_⟩
  intro k hk
  interval_cases k
  · simp only [running,elapsed,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      mul_div_cancel_left₀ _ t.ne']
    linarith only [d]
  · simpa [running,elapsed,timeOffset,Finset.sum_range_succ] using m1
  · simp only [timeMean,exposure,Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4}:Finset ℕ)),
      Finset.sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)), Finset.sum_singleton] at m2
    simpa [running,elapsed,Finset.sum_range_succ,add_assoc] using m2

end LeanNewton.Weak.Drift
end
