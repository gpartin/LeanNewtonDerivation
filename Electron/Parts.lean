import Electron.Budget
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- A bounded test of position. Both endpoints of every bond remain live. -/
def readLink (o : CubicSite) (q : Q) (f : CubicSite → ℝ) (d : C19Neighbor) (i : CubicSite) :=
  f i * (c19Weight d * mixedFlow o q i (nb i d))

def edgeDiff (o : CubicSite) (q : Q) (f : CubicSite → ℝ) (d : C19Neighbor) (i : CubicSite) :=
  (f i - f (nb i d)) * (c19Weight d * mixedFlow o q i (nb i d))

theorem weightPos (d : C19Neighbor) : 0 < c19Weight d := by
  unfold c19Weight
  split <;> norm_num

theorem readSum (o : CubicSite) {q : Q} {P : ℝ} (p : HasSum (intensity q) P)
    {f : CubicSite → ℝ} {R : ℝ} (b : ∀ i, |f i| ≤ R) (d : C19Neighbor) :
    Summable (readLink o q f d) := by
  refine ((mixedBudget o q p d).1.mul_left (R*c19Weight d)).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs,readLink,abs_mul,abs_mul,abs_of_pos (weightPos d),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b i)
    (weightPos d).le) (abs_nonneg _)

theorem swapEndpoints (o : CubicSite) (q : Q) (f : CubicSite → ℝ)
    (d : C19Neighbor) (i : CubicSite) :
    edgeDiff o q f d i = readLink o q f d i +
      readLink o q f (c19Reverse d) (shift d i) := by
  rw [show shift d i = nb i d from rfl,edgeDiff,readLink,readLink,
    weightBack,reverseSite,reverseMixed o q i]
  ring

theorem summationByParts (o : CubicSite) {q : Q} {P : ℝ} (p : HasSum (intensity q) P)
    {f : CubicSite → ℝ} {R : ℝ} (b : ∀ i, |f i| ≤ R) :
    HasSum (fun i => f i * imbalance o q i) (∑ d, ∑' i, edgeDiff o q f d i) := by
  let L (d : C19Neighbor) := ∑' i, readLink o q f d i
  have e (d) : ∑' i, edgeDiff o q f d i = L d + L (c19Reverse d) := by
    have a := (shift d).hasSum_iff.mpr (readSum o p b (c19Reverse d)).hasSum
    exact (((readSum o p b d).hasSum.add a).congr_fun (swapEndpoints o q f d)).tsum_eq
  have r : ∑ d, L (c19Reverse d) = ∑ d, L d := Equiv.sum_comp revPerm L
  simp only [e,Finset.sum_add_distrib,r,← two_mul]
  have h : HasSum (fun i => ∑ d, readLink o q f d i) (∑ d, L d) :=
    hasSum_sum (f:=readLink o q f) (a:=L) (fun d _ => (readSum o p b d).hasSum)
  refine (h.mul_left 2).congr_fun ?_
  intro i
  rw [imbalance,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [readLink]
  ring

theorem boundOne (o : CubicSite) {q : Q} {P : ℝ} (p : HasSum (intensity q) P)
    {f : CubicSite → ℝ} (c : ∀ i d, |f i - f (nb i d)| ≤ |projection d|) (d : C19Neighbor) :
    |∑' i, edgeDiff o q f d i| ≤ c19Weight d * |projection d| * (P/361) := by
  obtain ⟨x,y⟩ := mixedBudget o q p d
  have h := x.mul_left (c19Weight d * |projection d|)
  have z (i) : ‖edgeDiff o q f d i‖ ≤
      c19Weight d * |projection d| * |mixedFlow o q i (nb i d)| := by
    rw [edgeDiff,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (weightPos d),← mul_assoc,
      mul_comm _ (c19Weight d)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c i d)
      (weightPos d).le) (abs_nonneg _)
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (h.of_norm_bounded z).norm).trans
    (((h.of_norm_bounded z).norm.tsum_le_tsum z h).trans
      ((x.hasSum.mul_left _).tsum_eq.le.trans
        (mul_le_mul_of_nonneg_left y (mul_nonneg (weightPos d).le (abs_nonneg _)))))

theorem testBound (o : CubicSite) {q : Q} {P : ℝ} (p : HasSum (intensity q) P)
    {f : CubicSite → ℝ} {R : ℝ} (b : ∀ i, |f i| ≤ R)
    (c : ∀ i d, |f i - f (nb i d)| ≤ |projection d|) :
    |∑' i, f i * imbalance o q i| ≤ 10*(P/361) := by
  rw [(summationByParts o p b).tsum_eq,← projectedWeights,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d _ => boundOne o p c d))

end LeanNewton.Electron.Wave
end
