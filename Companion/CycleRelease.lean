import Companion.FirstCycle
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles

theorem trace_of_joint (n N : ℕ) {s a ε η : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (good : Joint n 4 N s a ε η)
    (unique : ∀ k j : ℕ, j ≤ k+1 → track n a s (k+2) ≠ track n a s j) :
    Trace (track n a s) (crossTerm n a s) (152 * After.load n s) ∧ Early (track n a s) := by
  obtain ⟨_,_,_,_,rest,d,drop,bound,up,_⟩ := good.1
  have distinct (r p : ℕ) (ge : 2 ≤ r) (lt : p < r) : track n a s r ≠ track n a s p := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' ge
    exact unique k p (by omega)
  refine ⟨⟨mul_pos (by norm_num) u,rest,sub_pos.mp d,distinct,live_step n h u a⟩,
    ?_,bound,up 2 (by decide) (by decide)⟩
  exact sub_pos.mp ((div_pos d (by norm_num)).trans drop)

/-- A current-only witness to a failed cycle requires a later, premature
reversal. No failure at the first two turns is possible. -/
theorem failure (x J : ℕ → ℝ) {L : ℝ} (t : Trace x J L) (e : Early x)
    (bad : ¬ Advances x) :
    (∃ p r, 4 ≤ p ∧ Consecutive x p r ∧ x r < x p) ∧
    (∃ k, 0 < J k ∧ J k < debt J k ∧ J (k+1) < 0) := by
  have fails := mt (criterion t).mpr bad
  unfold Continues at fails
  push Not at fails
  refine ⟨?_,fails⟩
  unfold Advances at bad
  push Not at bad
  obtain ⟨p,r,c,le⟩ := bad
  have small : x r < x p := lt_of_le_of_ne le (t.unique r p c.2.1.1 c.2.2.1)
  refine ⟨p,r,?_,c,small⟩
  have l := c.1.1
  by_contra! w
  interval_cases p
  · have ge : 4 ≤ r := by
      have z := c.2.2.1
      by_contra! lt
      obtain rfl : r = 3 := by omega
      exact (e.1.trans t.start).not_ge c.2.1.2.1.le
    have rise := (climb t e r ge c.2.2.2).1
    linarith only [t.start,e.2.2,rise,small]
  · exact (e.1.trans t.start).not_ge c.1.2.1.le

def Verdict (x J : ℕ → ℝ) : Prop :=
  Turn x 2 ∧ 0 < debt J 3 ∧ 1.5 * debt J 3 < J 3 ∧ debt J 4 = 0 ∧
  ((∀ i, 3 ≤ i → x i < x (i+1)) ∨
    ∃ r, Consecutive x 2 r ∧ 2 * (x 2 - x 0) < x r - x 0) ∧
  (Advances x ↔ Continues J) ∧
  (¬ Advances x → (∃ p r, 4 ≤ p ∧ Consecutive x p r ∧ x r < x p) ∧
    ∃ k, 0 < J k ∧ J k < debt J k ∧ J (k+1) < 0)

/-- All quantifiers refer to a single unchanged Newton history. -/
theorem cycle_release (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧ Joint n 4 N s a ε η ∧
        Verdict (track n a s) (crossTerm n a s) := by
  filter_upwards [eventually_gt_atTop (0:ℕ), common_six N he e] with n hn r
  filter_upwards [no_repeat n hn,r,LeanNewton.After.prepared n hn] with s excl joint env
  obtain ⟨E,hE,h⟩ := excl
  obtain ⟨v,hv,launch⟩ := joint
  intro δ hd
  have a0 : ¬ Set.Ioo 0 (min v δ) ⊆ E := fun p =>
    (not_le.mpr (lt_min hv hd)) (Cardinal.Real.Ioo_countable_iff.mp (hE.mono p))
  obtain ⟨a,⟨ha,lt⟩,ne⟩ := Set.not_subset.mp a0
  obtain ⟨low,w⟩ := lt_min_iff.mp lt
  have good := launch a ha low
  obtain ⟨t,early⟩ := trace_of_joint n N env.1 env.2.2.2.1 good (h a ne)
  obtain ⟨b,c,d⟩ := first_repayment t early
  exact ⟨a,ha,w,good,first_turn t early,b,c,d,next_turn t early,criterion t,
    failure _ _ t early⟩

end Cycles
end LeanNewton.Weak.Drift
end
