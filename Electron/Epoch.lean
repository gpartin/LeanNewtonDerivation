import Electron.Seven
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- Mixed current moment in a single committed layer. -/
def momentumSite (o : CubicSite) (a s : ℝ) (t : ℕ) (i : CubicSite) :=
  coord o i * imbalance o (trial o a s (t+1)) i

theorem telescope (o : CubicSite) (a s : ℝ) (t : ℕ) (i : CubicSite) :
    ∑ m ∈ Finset.range t, radialKick o a s m i = 19 * momentumSite o a s t i := by
  have z (l r : CubicSite) : flow (trial o a s 1) l r = 0 := still _ _ _ _ _
  induction t with
  | zero => simp [momentumSite,imbalance,splitFlow,z]
  | succ t ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [radialKick,pairedKick,momentumSite,coord]
    ring

def net (o : CubicSite) (a s : ℝ) (t : ℕ) :=
  ∑ k ∈ Finset.range t, second (toward o a s) k

theorem accumulated (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) (t : ℕ)
    (h : ∀ m < t, window o a s m) :
    HasSum (fun i => 19 * momentumSite o a s t i) (net o a s t * total a) := by
  have each (k) (hk : k ∈ Finset.range t) :
      HasSum (radialKick o a s k) (second (toward o a s) k * total a) := by
    have b := radialLaw o a s k (h k (Finset.mem_range.mp hk))
    rw [b.2,div_mul_cancel₀ _ (totalPos ha).ne']
    exact b.1.hasSum
  unfold net
  rw [Finset.sum_mul]
  exact (hasSum_sum each).congr_fun (fun i => (telescope o a s t i).symm)

theorem meanSign (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) {t : ℕ} (ht : 0 < t)
    (h : ∀ m < t, window o a s m) :
    0 < net o a s t / t ↔ 0 < ∑' i, 19 * momentumSite o a s t i := by
  rw [(accumulated o ha s t h).tsum_eq,lt_div_iff₀ (by positivity : (0:ℝ) < t),zero_mul,
    mul_pos_iff_of_pos_right (totalPos ha)]

/-- If the mixed moment returns to zero on an oscillation there is
no accumulated center acceleration on that interval. -/
theorem returnTest (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) (t : ℕ)
    (h : ∀ m < t, window o a s m)
    (endZero : ∀ i, imbalance o (trial o a s (t+1)) i = 0) :
    net o a s t = 0 := by
  have z := (accumulated o ha s t h).tsum_eq
  simp only [momentumSite,endZero,mul_zero,tsum_zero] at z
  exact (mul_eq_zero.mp z.symm).resolve_right (totalPos ha).ne'

end LeanNewton.Electron.Wave
end
