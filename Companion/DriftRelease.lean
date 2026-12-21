import Companion.DriftLaw
import Companion.PeakRelease
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 250000
namespace Secular
attribute [local irreducible] weight track escape After.load tick tailAt elapsed

/-- Uniform motion requires an increasing exterior budget, unless
the original outer site loses positivity. No sign restriction on the tail. -/
theorem escape_required (n : ℕ) {a s v B : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (rest : track n a s 1 = track n a s 0)
    (inner : 0 < weight n a s 0 (diagonal n))
    (law : Corrected (flow n a s) (fun i => tick n a s (i+2)) v B)
    (k : ℕ) (outer : 0 < weight n a s (k+2) (outward (diagonal n))) :
    (v * elapsed n a s k - B - 1) * After.load n s < escape n a s (k+2) := by
  have m := (motion_rule n h u a v B).mpr law 0 (k+1) (Nat.zero_le _)
  change v * (time n a s (k+1) - time n a s 0) - B ≤ track n a s (k+2) - track n a s 1 at m
  rw [rest,show time n a s 0 = 0 by simp [time],sub_zero] at m
  rw [show elapsed n a s k = time n a s (k+1) by unfold elapsed time; exact rfl]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_right m 1) u.le)
    (Cycles.pair_capacity n h u a (k+2) inner outer)

/-- Under fixed-pair confinement the all-site signed center has zero
long-run speed, even with infinitely many strict inward record peaks. -/
theorem confined_zero (n : ℕ) {a s ε : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (t : 0 < tick n a s 2)
    (clock : Tendsto (elapsed n a s) atTop atTop)
    (stay : ∀ N, Confined n N s a ε) :
    Tendsto (fun k => (track n a s (k+2) - track n a s 0) / elapsed n a s k)
      atTop (𝓝 0) := by
  let D := weight n a s 0 (diagonal n)
  have inner : 0 < D := (stay 0 0 le_rfl).1 (diagonal n) (by simp [pair,LightDeflection.Release.pairSet])
  apply (tendsto_zero_iff_abs_tendsto_zero (fun k =>
    (track n a s (k+2) - track n a s 0) / elapsed n a s k)).mpr
  refine squeeze_zero (fun k => abs_nonneg ((track n a s (k+2) - track n a s 0) / elapsed n a s k)) (g := fun k =>
    (1 + ε + D / After.load n s) / elapsed n a s k) ?_ (tendsto_const_nhds.div_atTop clock)
  intro k
  have et := elapsed_pos n a s t k
  simp only [Function.comp_apply,abs_div,abs_of_pos et]
  refine div_le_div_of_nonneg_right ?_ et.le
  obtain ⟨ok,leak,_⟩ := stay (k+2) (k+2) le_rfl
  have innerK := ok (diagonal n) (by simp [pair,LightDeflection.Release.pairSet])
  have outer := ok (outward (diagonal n)) (by simp [pair,LightDeflection.Release.pairSet])
  have upper := Cycles.pair_capacity n h u a (k+2) inner outer
  have lower := (abs_le.mp (tail_budget n a s (k+2))).1
  have split := track_split n h u a (k+2)
  unfold gainAt at split
  have pos := div_pos inner u
  have hi := (mul_lt_mul_iff_left₀ u).mp (upper.trans leak)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ u).mp
    rw [neg_mul,add_mul,div_mul_cancel₀ _ u.ne']
    unfold D
    linarith only [split,innerK,lower,leak,u]
  · linarith only [hi,pos]

/-- There is no preparation-uniform positive lower bound on finite
clock-normalized drift, even for the actual joint releases with
proved early overshoot. The amplitude is fixed across all k ≤ K. -/
theorem arbitrarily_slow (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ K : ℕ, ∀ v δ : ℝ, 0 < v → 0 < δ →
        ∃ a : ℝ, 0 < a ∧ a < δ ∧ Joint n 4 N s a ε η ∧
          Cycles.Verdict (track n a s) (crossTerm n a s) ∧ track n a s 4 < track n a s 5 ∧
          ∀ k ≤ K, 0 < elapsed n a s k ∧
            |(track n a s (k+2) - track n a s 0) / elapsed n a s k| < v := by
  filter_upwards [eventually_gt_atTop (0:ℕ), Cycles.narrowed_release N he e] with n hn release
  filter_upwards [After.prepared n hn,release] with s env launch
  obtain ⟨h,_,t,u,_⟩ := env
  intro K v δ hv hd
  obtain ⟨r,hr,band⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (same_window n h u (K+2) _ (mul_pos hv t))
  obtain ⟨a,ha,lt,j,b,cl,_⟩ := launch (min δ r) (lt_min hd hr)
  refine ⟨a,ha,(lt_min_iff.mp lt).1,j,b,cl,?_⟩
  intro k hk
  have small := (band (show a ∈ Set.Ioo 0 r from ⟨ha,(lt_min_iff.mp lt).2⟩)
    (k+2) (Finset.mem_range.mpr (by omega))).1
  have bound : tick n 1 s 2 ≤ elapsed n a s k := by
    rw [← first_tick n a s h]
    unfold elapsed
    exact Finset.single_le_sum (f := fun i => tick n a s (i+2))
      (fun i _ => nonnegative_tick n a s _) (Finset.mem_range.mpr (show 0 < k+1 by omega))
  have et := t.trans_le bound
  refine ⟨et,?_⟩
  rw [abs_div,abs_of_pos et,div_lt_iff₀ et]
  exact small.trans_le (mul_le_mul_of_nonneg_left bound hv.le)

end Secular
end LeanNewton.Weak.Drift
end
