import Companion.NoReturn
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 750000
namespace Drift

/-- Reflect the actual sourced area, including the field outside the release pair. -/
def live (n : ℕ) (a s : ℝ) (k : ℕ) := W (q n a s (k+1))
def oddField (n : ℕ) (a s : ℝ) (k : ℕ) := LightDeflection.PairReflection.contrast (diagonal n) (live n a s k)
def evenField (n : ℕ) (a s : ℝ) (k : ℕ) :=
  LightDeflection.PairReflection.total (diagonal n) (live n a s k)
def crossTerm (n : ℕ) (a s : ℝ) (k : ℕ) :=
  LightDeflection.PairReflection.pairing (cells (diagonal n) k) (oddField n a s k) (evenField n a s k)

theorem full_current (n : ℕ) (a s : ℝ) (k : ℕ) :
    crossTerm n a s k = 8 * projectedFlow n a s k := by
  unfold crossTerm oddField evenField
  rw [momentPair, live, driftSquare]
  have d : LightDeflection.Matter.drift (cells (diagonal n) k)
      LightDeflection.Release.axis (q n a s (k+1)) = 2 * projectedFlow n a s k := by
    simp only [projectedFlow,LightDeflection.Matter.drift,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro b _
    unfold inwardChart LightDeflection.Release.axis
    ring
  rw [d]
  ring

def signalSum (n : ℕ) (a s : ℝ) (m N : ℕ) :=
  ∑ l ∈ Finset.range N, crossTerm n a s (m+l)

def budget (n : ℕ) (m N : ℕ) (f : ℕ → LightDeflection.PairReflection.Field) :=
  ∑ l ∈ Finset.range N, LightDeflection.PairReflection.cost
    (cells (diagonal n) (m+l)) (f (m+l))

theorem window (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (m N : ℕ) :
    signalSum n a s m N =
      152 * After.load n s * (track n a s (m+N) - track n a s m) := by
  have e := cumulative n a h (m+N)
  rw [Finset.sum_range_add] at e
  rw [signalSum]
  simp only [full_current, ← Finset.mul_sum]
  rw [show track n a s (m+N) - track n a s m =
    (track n a s (m+N) - track n a s 0) - (track n a s m - track n a s 0) by ring,
    e,cumulative n a h m]
  field_simp [u.ne']
  ring

theorem window_bound (n : ℕ) (a s : ℝ) (m N : ℕ) :
    (361 * signalSum n a s m N)^2 ≤
      budget n m N (oddField n a s) * budget n m N (evenField n a s) := by
  apply squarePrice (Finset.sum_nonneg fun _ _ => costPos _ _)
    (Finset.sum_nonneg fun _ _ => costPos _ _)
  intro z hz
  unfold signalSum
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => LightDeflection.PairReflection.price _ _ _ hz

/-- All later windows on this same release. The right side contains only
area-field observations. Equality means a return to the initial center. -/
theorem side (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (N : ℕ) :
    (track n a s 0 < track n a s (3+N) ↔
      -signalSum n a s 0 3 < signalSum n a s 3 N) ∧
    (track n a s (3+N) < track n a s 0 ↔
      signalSum n a s 3 N < -signalSum n a s 0 3) := by
  rw [window n a h u,window n a h u,Nat.zero_add]
  have p : 0 < 152 * After.load n s := by positivity
  rw [← mul_neg, mul_lt_mul_iff_right₀ p, mul_lt_mul_iff_right₀ p]
  constructor <;> constructor <;> intro e <;> linarith

/-- Returning even as far as release needs a strictly positive amount of
mirror asymmetry and common area. Neither factor alone is enough. -/
theorem return_cost (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      on_pair n a s ∧ nonnegative n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < signalSum n a s 0 2 ∧
      signalSum n a s 0 2 / 20 < -signalSum n a s 0 3 ∧
      ∀ N, track n a s 0 ≤ track n a s (3+N) →
        (361 * (signalSum n a s 0 2 / 20))^2 <
          budget n 3 N (oddField n a s) * budget n 3 N (evenField n a s) := by
  filter_upwards [prepared n (by omega),overshoot n hn ε he] with s data o
  obtain ⟨h,_,_,u,_⟩ := data
  filter_upwards [o] with a ha
  obtain ⟨free,_,_,_,core,nn,leak,_,i,t,_⟩ := ha
  have p : 0 < 152 * After.load n s := by positivity
  have b : 0 < signalSum n a s 0 2 := by
    rw [window n a h u,Nat.zero_add]
    exact mul_pos p (sub_pos.mpr i)
  have d : signalSum n a s 0 2 / 20 < -signalSum n a s 0 3 := by
    rw [window n a h u,window n a h u,Nat.zero_add,Nat.zero_add]
    linarith only [mul_lt_mul_of_pos_left t p]
  refine ⟨free,core,nn,leak,b,d,?_⟩
  intro N later
  have z := d.trans_le (le_of_not_gt (fun e => later.not_gt ((side n a h u N).2.mpr e)))
  apply lt_of_lt_of_le _ (window_bound n a s 3 N)
  exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left z (by norm_num)) (by positivity) (by decide)

end Drift
end LeanNewton.Weak
end
