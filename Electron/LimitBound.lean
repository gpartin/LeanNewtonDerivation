import Electron.Parts
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- Only the coordinate used to test the current is bounded. Neither
field is changed or truncated. -/
def strip (r x : ℝ) := max (-max (-x) (-r)) (-r)

theorem stripBound {r : ℝ} (p : 0 ≤ r) (x : ℝ) : |strip r x| ≤ r := by
  rw [strip,abs_le]
  exact ⟨le_max_right _ _,max_le (by linarith only [le_max_right (-x) (-r)]) (by linarith)⟩

theorem stripDist (r x y : ℝ) : |strip r x - strip r y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg,abs_sub_comm]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [neg_sub_neg,abs_sub_comm]

theorem unchanged {r x : ℝ} (p : |x| ≤ r) : strip r x = x := by
  obtain ⟨a,b⟩ := abs_le.mp p
  rw [strip,max_eq_left (neg_le_neg b),neg_neg,max_eq_left a]

theorem stripSmall (r x : ℝ) (p : 0 ≤ r) : |strip r x| ≤ |x| := by
  rcases le_total |x| r with h|h
  · rw [unchanged h]
  · exact (stripBound p x).trans h

theorem momentBound (o : CubicSite) {q : Q} {P : ℝ} (p : HasSum (intensity q) P)
    (m : Summable (fun i => coord o i * imbalance o q i)) :
    |∑' i, coord o i * imbalance o q i| ≤ 10*(P/361) := by
  let f (r : ℝ) (i : CubicSite) := strip r (coord o i) * imbalance o q i
  have l : Tendsto (fun r => ∑' i, f r i) atTop (𝓝 (∑' i, coord o i * imbalance o q i)) := by
    refine tendsto_tsum_of_dominated_convergence (f:=f) m.norm ?_ ?_
    · intro i
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |coord o i|] with r hr
      simp only [f,unchanged hr]
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
      intro i
      simp only [f,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (stripSmall r _ hr) (abs_nonneg _)
  apply le_of_tendsto l.abs
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  apply testBound o p (f:=fun i => strip r (coord o i)) (fun i => stripBound hr _)
  intro i d
  apply (stripDist r _ _).trans
  rw [offsetLaw,show coord o i - (coord o i + projection d) = -projection d by ring,abs_neg]

/-- At a nonzero release, the endpoint signal cannot exceed this bound,
irrespective of how much the fields have changed between the endpoints. -/
theorem finiteBudget (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) (t : ℕ)
    (h : ∀ m < t, window o a s m) {P : ℝ}
    (p : HasSum (intensity (trial o a s (t+1))) P) :
    19 * total a * |net o a s t| ≤ 10 * P := by
  have u := accumulated o ha s t h
  have b : HasSum (momentumSite o a s t) (net o a s t * total a / 19) := by
    refine (u.div_const 19).congr_fun ?_
    intro i
    ring
  have z := momentBound o p b.summable
  change |∑' i, momentumSite o a s t i| ≤ _ at z
  rw [b.tsum_eq,abs_div,abs_mul,abs_of_pos (totalPos ha),abs_of_pos (by norm_num : (0:ℝ)<19)] at z
  linarith only [z]

end LeanNewton.Electron.Wave
end
