import Companion.Persistent
import Companion.MirrorWindow

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1500000

open private state_cont from Companion.WeakHistory
open private continuous_density from Companion.Current

/-- k = 0 includes endpoint 2. No zero-duration convention for a reversal. -/
def elapsed (n : ℕ) (a s : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), tick n a s (i+2)

def running (n : ℕ) (a s : ℝ) (k : ℕ) :=
  (∑ i ∈ Finset.range (k+1),
    tick n a s (i+2) * (track n a s (i+2) - track n a s 0)) / elapsed n a s k

/-- Exact off-pair clock in the rescaled variables, including amplitude zero. -/
def weightAt (n : ℕ) (s a : ℝ) (i : ℕ) :=
  After.reading (cut a ((responseState n s (a^2) (i+1)).chi (detector n)))

theorem weight_eq (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (i : ℕ) :
    weightAt n s a i = tick n a s (i+2) := by
  change _ = After.reading ((q n a s (i+1+1)).chi (detector n))
  rw [live_state n a h]
  rfl

theorem weight_cont (n : ℕ) (s : ℝ) (i : ℕ) :
    Continuous (fun a => weightAt n s a i) := by
  have c (j : Fin 3) : Continuous (fun z => (responseState n s z (i+1)).chi (detector n) j) :=
    (state_cont n s (i+1) (detector n) j).2
  have cx (j : Fin 3) : Continuous (fun a : ℝ =>
      (responseState n s (a^2) (i+1)).chi (detector n) j) :=
    (c j).comp (continuous_id.pow 2)
  have b := continuous_density (c := fun a : ℝ =>
    cut a ((responseState n s (a^2) (i+1)).chi (detector n))) (by
      intro j
      fin_cases j <;> simp [cut] <;> fun_prop)
  unfold weightAt After.reading
  fun_prop

/-- Native current test for mean offset relative to a fraction r of
the first inward displacement. No position or displacement enters it. -/
def scoreAt (n : ℕ) (s r : ℝ) (k : ℕ) (a : ℝ) :=
  ∑ i ∈ Finset.range (k+1), weightAt n s a i *
    (weakSum n s (i+2) (a^2) - r * weakSum n s 2 (a^2))

theorem score_cont (n : ℕ) (s r : ℝ) (k : ℕ) : Continuous (scoreAt n s r k) := by
  have c := sum_continuous n s
  have w := weight_cont n s
  unfold scoreAt
  fun_prop

theorem elapsed_pos (n : ℕ) (a s : ℝ) (t : 0 < tick n a s 2) (k : ℕ) :
    0 < elapsed n a s k := by
  exact Finset.sum_pos' (fun i _ => nonnegative_tick n a s (i+2))
    ⟨0,Finset.mem_range.mpr (by omega),t⟩

theorem score_identity (n : ℕ) {s : ℝ} (h : Bath (history s)) (a r : ℝ)
    (t : 0 < tick n a s 2) (k : ℕ) :
    (running n a s k - r * (track n a s 2 - track n a s 0)) * elapsed n a s k =
      ((1/19)*a^2 / After.load n s) * scoreAt n s r k a := by
  unfold running
  rw [sub_mul,div_mul_cancel₀ _ (elapsed_pos n a s t k).ne']
  simp only [scoreAt,weight_eq n h,elapsed,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [factor_center n a h,factor_center n a h]
  ring

theorem score_test (n : ℕ) {s a : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (ha : 0 < a) (t : 0 < tick n a s 2) (r : ℝ) (k : ℕ) :
    (r * (track n a s 2 - track n a s 0) ≤ running n a s k ↔ 0 ≤ scoreAt n s r k a) ∧
    (r * (track n a s 2 - track n a s 0) < running n a s k ↔ 0 < scoreAt n s r k a) := by
  have p : 0 < (1/19)*a^2 / After.load n s := by positivity
  have e := elapsed_pos n a s t k
  have z := score_identity n h a r t k
  constructor
  · rw [← sub_nonneg,← mul_nonneg_iff_of_pos_right e,z,mul_nonneg_iff_of_pos_left p]
  · rw [← sub_pos,← mul_pos_iff_of_pos_right e,z,mul_pos_iff_of_pos_left p]

end LeanNewton.Weak.Drift
end
