import Companion.Concentration
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

/-- Measured relative to the original outer site, one link is the entire
lever arm of the inner site. All exterior sites keep their actual arms. -/
def gainAt (n : ℕ) (a s : ℝ) (k : ℕ) :=
  weight n a s k (diagonal n) - weight n a s 0 (diagonal n)

def tailAt (n : ℕ) (a s : ℝ) (k : ℕ) :=
  ∑ i ∈ outside n k, arm n i * weight n a s k i

theorem arms (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (k : ℕ) :
    (∑ i ∈ reach (pair n) k, arm n i * weight n a s k i) =
    LightDeflection.Matter.moment (reach (pair n) k) inwardChart (q n a s) (history s) k -
      inwardChart (outward (diagonal n)) * After.load n s := by
  have m : (∑ i ∈ reach (pair n) k, weight n a s k i) = After.load n s := by
    have e := bodyConserved (dressed_pair n a h) (n:=k) (le_refl _)
    simp only [LightDeflection.Matter.moment,one_mul] at e
    change (∑ i ∈ reach (pair n) k, weight n a s k i) = ∑ i ∈ pair n, weight n a s 0 i at e
    rw [initial n a s] at e
    simpa only [After.load,amount,LightDeflection.Matter.moment,one_mul,weight,q] using e
  rw [← m, Finset.mul_sum]
  simp only [arm,sub_mul,Finset.sum_sub_distrib,LightDeflection.Matter.moment,weight]

theorem track_split (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (k : ℕ) :
    (track n a s k - track n a s 0) * After.load n s =
      gainAt n a s k + tailAt n a s k := by
  have pair_arm (t : ℕ) :
      (∑ i ∈ pair n, arm n i * weight n a s t i) = weight n a s t (diagonal n) := by
    obtain ⟨e,v⟩ := radialLink (diagonal n)
    rw [pair,LightDeflection.Release.pairSet,Finset.sum_pair e.ne]
    simp only [arm,sub_self,zero_mul,zero_add,v,one_mul]
  have step (t : ℕ) : track n a s t * After.load n s =
      LightDeflection.Matter.moment (reach (pair n) t) inwardChart (q n a s) (history s) t :=
    div_mul_cancel₀ _ u.ne'
  have at0 : (∑ i ∈ reach (pair n) 0, arm n i * weight n a s 0 i) =
      weight n a s 0 (diagonal n) := pair_arm 0
  have sub : pair n ⊆ reach (pair n) k := reachMono (pair n) (Nat.zero_le k)
  have atK : tailAt n a s k + weight n a s k (diagonal n) =
      ∑ i ∈ reach (pair n) k, arm n i * weight n a s k i := by
    rw [← pair_arm k]
    exact Finset.sum_sdiff sub
  rw [arms n h a 0] at at0
  rw [arms n h a k] at atK
  rw [sub_mul,step,step,gainAt]
  linarith only [at0,atK]

theorem tail_budget (n : ℕ) (a s : ℝ) (k : ℕ) :
    |tailAt n a s k| ≤ escape n a s k := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

def clockSum (n : ℕ) (a s : ℝ) (k : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (k+1), tick n a s (i+2) * f (i+2)

/-- Exact all-prefix diagnostic on the same release. It separates loading
of the inner site from the signed moment in the rest of the lattice. -/
theorem mean_split (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (t : 0 < tick n a s 2) (k : ℕ) :
    running n a s k * (elapsed n a s k * After.load n s) =
      clockSum n a s k (gainAt n a s) + clockSum n a s k (tailAt n a s) := by
  rw [← mul_assoc,running,div_mul_cancel₀ _ (elapsed_pos n a s t k).ne', Finset.sum_mul]
  unfold clockSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,track_split n h u a,mul_add]

theorem mean_error (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (t : 0 < tick n a s 2) (k : ℕ) :
    |running n a s k * (elapsed n a s k * After.load n s) -
       clockSum n a s k (gainAt n a s)| ≤ clockSum n a s k (escape n a s) := by
  rw [mean_split n h u a t k,add_sub_cancel_left]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i _
  rw [abs_mul,abs_of_nonneg (nonnegative_tick n a s _)]
  exact mul_le_mul_of_nonneg_left (tail_budget n a s _) (nonnegative_tick n a s _)

theorem all_time_test (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (t : 0 < tick n a s 2) :
    (∀ k, 0 < running n a s k) ↔
      ∀ k, -clockSum n a s k (tailAt n a s) < clockSum n a s k (gainAt n a s) := by
  apply forall_congr'
  intro k
  rw [← mul_pos_iff_of_pos_right (mul_pos (elapsed_pos n a s t k) u),
      mean_split n h u a t k]
  constructor <;> intro z <;> linarith only [z]

end LeanNewton.Weak.Drift
end
