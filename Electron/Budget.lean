import Electron.Comparison
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- Sum of squared native areas. No background subtraction is needed
because W vanishes on the matched no-probe history. -/
def intensity (q : Q) (i : CubicSite) := ∑ k, Complex.normSq (W q i k)

private theorem crossBound (x y : ℂ) :
    |(star x * y).im| ≤ (Complex.normSq x + Complex.normSq y)/2 := by
  simp only [Complex.star_def,Complex.mul_im,Complex.conj_im,Complex.conj_re,
    Complex.normSq_apply,abs_le]
  constructor
  · nlinarith only [sq_nonneg (x.re+y.im),sq_nonneg (x.im-y.re)]
  · nlinarith only [sq_nonneg (x.re-y.im),sq_nonneg (x.im+y.re)]

theorem nativeFlowBound (q : Q) (i j : CubicSite) :
    |flow q i j| ≤ (intensity q i + intensity q j)/722 := by
  rw [flowArea,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/361)]
  have h := (Finset.abs_sum_le_sum_abs (fun k => (star (W q i k) * W q j k).im)
    Finset.univ).trans (Finset.sum_le_sum (fun k _ => crossBound (W q i k) (W q j k)))
  rw [← Finset.sum_div,Finset.sum_add_distrib] at h
  unfold intensity
  linarith only [h]

def shift (d : C19Neighbor) : CubicSite ≃ CubicSite :=
  ⟨fun i => nb i d,fun i => nb i (c19Reverse d),fun i => reverseSite i d,
    fun i => by simpa only [show c19Reverse (c19Reverse d) = d from
      revPerm.left_inv d] using reverseSite i (c19Reverse d)⟩

theorem linkBudget (q : Q) {P : ℝ} (hp : HasSum (intensity q) P)
    (e f : CubicSite ≃ CubicSite) :
    Summable (fun i => |flow q (e i) (f i)|) ∧
    (∑' i, |flow q (e i) (f i)|) ≤ P/361 := by
  have cost := ((e.hasSum_iff.mpr hp).add (f.hasSum_iff.mpr hp)).div_const 722
  have b (i : CubicSite) := nativeFlowBound q (e i) (f i)
  have u := Summable.of_nonneg_of_le (fun i => abs_nonneg _) b cost.summable
  refine ⟨u,?_⟩
  exact ((u.tsum_le_tsum b cost.summable).trans cost.tsum_eq.le).trans (by linarith)

theorem mixedBudget (o : CubicSite) (q : Q) {P : ℝ} (hp : HasSum (intensity q) P)
    (d : C19Neighbor) :
    Summable (fun i => |mixedFlow o q i (nb i d)|) ∧
    (∑' i, |mixedFlow o q i (nb i d)|) ≤ P/361 := by
  obtain ⟨x,xle⟩ := linkBudget q hp (Equiv.refl _) (shift d)
  obtain ⟨y,yle⟩ := linkBudget q hp (reflectAt o) ((shift d).trans (reflectAt o))
  have cost := (x.hasSum.add y.hasSum).div_const 2
  have b (i : CubicSite) : |mixedFlow o q i (nb i d)| ≤
      (|flow q i (nb i d)| + |flow q (flip o i) (flip o (nb i d))|)/2 := by
    rw [splitFlow,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
  have u := Summable.of_nonneg_of_le (fun i => abs_nonneg _) b cost.summable
  refine ⟨u,?_⟩
  exact ((u.tsum_le_tsum b cost.summable).trans cost.tsum_eq.le).trans (by linarith only [xle,yle])

theorem projectedWeights :
    (∑ d : C19Neighbor, c19Weight d * |projection d|) = 10 := by
  norm_num [Fin.sum_univ_succ,c19Weight,projection,c19Coord]

end LeanNewton.Electron.Wave
end
