import Companion.UniformWindow

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1500000

open private regular_response weak_zero from Companion.Fourth
open private per_source from Companion.Symmetry

/-- Zero-source clock for the prepared pair, not a uniform spacing. -/
def prefixRate (n : ℕ) (r : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), weightAt n 0 0 i *
    (rateSum n (i+2) - r * rateSum n 2)

theorem clock_at_zero (n : ℕ) (hn : 0 < n) (i : ℕ) :
    ContinuousAt (fun s => weightAt n s 0 i) 0 := by
  have c (j : Fin 3) := ((regular_response n hn (i+1)).1 (detector n) j).continuousAt
  have b : ContinuousAt (fun s =>
      density (cut 0 ((responseState n s 0 (i+1)).chi (detector n)))) 0 := by
    simp [density,cut,Fin.sum_univ_succ]
    exact Complex.continuous_normSq.continuousAt.comp (c 2)
  simp only [weightAt,show (0:ℝ)^2 = 0 by norm_num,After.reading]
  fun_prop

/-- The source slope of the *clock-weighted* current test. No
derivative of the clock needs dividing by a possibly zero frequency.
The corresponding constant displacement vanishes at every layer. -/
theorem prefix_limit (n : ℕ) (hn : 0 < n) (u : 0 < After.load n 0)
    (r : ℝ) (k : ℕ) :
    Tendsto (fun s => scoreAt n s r k 0 / s) (𝓝[>] 0)
      (𝓝 (prefixRate n r k / 722)) := by
  have z (j : ℕ) : Tendsto (fun s => weakSum n s j 0 / s) (𝓝[>] 0)
      (𝓝 (rateSum n j / 722)) := by
    have d := sum_derivative n hn j
    rw [← d.deriv]
    exact per_source _ d.differentiableAt (weak_zero n j u)
  simp only [scoreAt,prefixRate,show (0:ℝ)^2 = 0 by norm_num,Finset.sum_div,
    mul_div_assoc,sub_div]
  exact tendsto_finsetSum _ fun i _ =>
    ((clock_at_zero n hn i).continuousWithinAt.tendsto).mul
      ((z (i+2)).sub (tendsto_const_nhds.mul (z 2)))

theorem zero_load_pos (n : ℕ) (hn : 0 < n) : 0 < After.load n 0 := by
  obtain ⟨e,_⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  rw [After.load,R.trial,LightDeflection.Release.trial,pair,LightDeflection.Release.pairSet,
    (chargePair e _ _).self_of_nhds]
  exact div_pos (add_pos (positiveDose hi).self_of_nhds (positiveDose hj).self_of_nhds)
    (by norm_num)

/-- A single negative prefix coefficient disproves the margin for
every sufficiently weak probe. Positive ones certify their own prefixes
only. Both directions concern the actual nonlinear evolution. -/
theorem prefix_sign (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (k : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      let D := track n a s 2 - track n a s 0
      (0 < prefixRate n r k → r * D < running n a s k) ∧
      (prefixRate n r k < 0 → running n a s k < r * D) := by
  have b : 0 < n := by omega
  have z := prefix_limit n b (zero_load_pos n b) r k
  have cross {x : ℝ} {f : ℝ → ℝ} (p : Tendsto f (𝓝[>] 0) (𝓝 x)) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), (0 < x → 0 < f s) ∧ (x < 0 → f s < 0) := by
    rcases lt_trichotomy 0 x with d|d|d
    · filter_upwards [p.eventually (lt_mem_nhds d)] with s hs
      exact ⟨fun _ => hs,fun h => False.elim (d.not_gt h)⟩
    · subst x; simp
    · filter_upwards [p.eventually (gt_mem_nhds d)] with s hs
      exact ⟨fun h => False.elim (d.not_gt h),fun _ => hs⟩
  filter_upwards [cross z,prepared n b,measured_bias n (by omega) 1 one_pos,
    self_mem_nhdsWithin] with s z0 data early hs
  obtain ⟨h,_,_,u,_⟩ := data
  have sp : 0 < s := hs
  have c : Tendsto (scoreAt n s r k) (𝓝[>] 0) (𝓝 (scoreAt n s r k 0)) :=
    (score_cont n s r k).continuousWithinAt.tendsto
  filter_upwards [cross c,early,self_mem_nhdsWithin] with a z1 ea ha
  have test := score_test n h u (show 0 < a from ha) ea.2.2.2.2.1 r k
  constructor
  · intro hp
    have pos := z0.1 (div_pos hp (by norm_num))
    exact test.2.mpr (z1.1 (by simpa using (lt_div_iff₀ sp).mp pos))
  · intro hp
    have neg := z0.2 (div_neg_of_neg_of_pos hp (by norm_num))
    exact lt_of_not_ge fun l =>
      (z1.2 (by simpa using (div_lt_iff₀ sp).mp neg)).not_ge (test.1.mp l)

end LeanNewton.Weak.Drift
end
