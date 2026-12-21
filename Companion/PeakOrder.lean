import Companion.CycleField
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

open private weak_zero from Companion.Fourth
open private per_source from Companion.Symmetry
open Certificate
open Cycles

namespace Cycles

/-- A local maximum reached before an earlier level is recovered.
The earlier reading need not itself be a turning point. -/
def Miss (x : ℕ → ℝ) (i k : ℕ) : Prop :=
  i ≤ k ∧ x k < x (k+1) ∧ x (k+1) < x i ∧ x (k+2) < x (k+1)

/-- Exact criterion without unique positions or an assumed succession of
turns. The running deficit keeps all earlier positions in the comparison. -/
theorem uncovered_iff {x J : ℕ → ℝ} {L : ℝ}
    (pos : 0 < L) (step : ∀ k, J k = L * (x (k+1) - x k)) :
    ¬ Continues J ↔ ∃ i k, Miss x i k := by
  have reach (k : ℕ) (v : ℝ) (hv : 0 ≤ v) :
      v < debt J k ↔ ∃ i ≤ k, v < L * (x i - x k) := by
    induction k generalizing v with
    | zero => simp [debt]
    | succ k ih =>
      rw [debt,lt_max_iff,or_iff_right hv.not_gt,lt_sub_iff_add_lt]
      by_cases t : 0 ≤ v + J k
      · rw [ih _ t]
        constructor
        · rintro ⟨i,hi,u⟩
          refine ⟨i,by omega,?_⟩
          rw [step] at u
          linarith only [u]
        rintro ⟨i,hi,u⟩
        rcases hi.eq_or_lt with rfl|lt
        · rw [sub_self,mul_zero] at u
          exact (hv.not_gt u).elim
        refine ⟨i,by omega,?_⟩
        rw [step]
        linarith only [u]
      have a : 0 ≤ debt J k := by cases k <;> simp [debt]
      have b := lt_of_not_ge t
      refine iff_of_true (b.trans_le a) ⟨k,by omega,?_⟩
      rw [step] at b
      linarith only [b]
  unfold Continues
  push Not
  constructor
  · rintro ⟨k,p,b,d⟩
    obtain ⟨i,hi,e⟩ := (reach k _ p.le).mp b
    rw [step] at p d
    rw [step] at e
    exact ⟨i,k,hi,sub_pos.mp (pos_of_mul_pos_right p pos.le),
      (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ pos).mp e),
      sub_neg.mp (neg_of_mul_neg_right d pos.le)⟩
  rintro ⟨i,k,hi,p,b,d⟩
  have rise : 0 < J k := by rw [step]; exact mul_pos pos (sub_pos.mpr p)
  refine ⟨k,rise,(reach k _ rise.le).mpr ⟨i,hi,?_⟩,?_⟩
  · rw [step]
    exact mul_lt_mul_of_pos_left ((sub_lt_sub_iff_right _).mpr b) pos
  · rw [step]; exact mul_neg_of_pos_of_neg pos (sub_neg.mpr d)

theorem actual_failure (n : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (a : ℝ) :
    ¬ Continues (crossTerm n a s) ↔ ∃ i k, Miss (track n a s) i k :=
  uncovered_iff (mul_pos (by norm_num : (0:ℝ) < 152) u) (live_step n h u a)

/-- Any strict ordering of two source slopes persists in actual nonlinear
measurements, with the source chosen first and the amplitude second. -/
theorem compare_weak (n : ℕ) (hn : 0 < n) (i j : ℕ) (gap : rateSum n i < rateSum n j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, track n a s i < track n a s j := by
  have slope (k : ℕ) : Tendsto (fun s => weakSum n s k 0 / s) (𝓝[>] 0)
      (𝓝 (rateSum n k / 722)) := by
    have d := sum_derivative n hn k
    rw [← d.deriv]
    exact per_source _ d.differentiableAt (weak_zero n k (zero_load_pos n hn))
  have cmp := (slope i).eventually_lt (slope j) (div_lt_div_of_pos_right gap (by norm_num))
  filter_upwards [cmp,self_mem_nhdsWithin,LeanNewton.After.prepared n hn] with s z hs env
  have p : 0 < s := hs
  have ord := (div_lt_div_iff_of_pos_right p).mp z
  have cont (k : ℕ) : Tendsto (fun a : ℝ => weakSum n s k (a^2)) (𝓝[>] 0)
      (𝓝 (weakSum n s k 0)) := by
    have c : Continuous (fun a : ℝ => weakSum n s k (a^2)) :=
      (sum_continuous n s k).comp (continuous_id.pow 2)
    simpa using (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  filter_upwards [(cont i).eventually_lt (cont j) ord,self_mem_nhdsWithin] with a rel ha
  apply (sub_lt_sub_iff_right (track n a s 0)).mp
  rw [factor_center n a env.1,factor_center n a env.1]
  have hp : 0 < a := ha
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left rel (by positivity)) env.2.2.2.1

theorem slope_refutation (n : ℕ) (hn : 0 < n) {i k : ℕ} (bad : Miss (rateSum n) i k) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Miss (track n a s) i k ∧ ¬ Continues (crossTerm n a s) := by
  obtain ⟨le,r,d,f⟩ := bad
  filter_upwards [LeanNewton.After.prepared n hn,compare_weak n hn _ _ r,
    compare_weak n hn _ _ d,compare_weak n hn _ _ f] with s env r' d' f'
  filter_upwards [r',d',f'] with a rise below drop
  have m : Miss (track n a s) i k := ⟨le,rise,below,drop⟩
  exact ⟨m,(actual_failure n env.1 env.2.2.2.1 a).mpr ⟨i,k,m⟩⟩

end Cycles
end LeanNewton.Weak.Drift
end
