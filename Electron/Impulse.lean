import Electron.Balance
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- First moment of the excess current divergence, prior to time normalization. -/
def impulse (o : CubicSite) (a s : ℝ) (j : Fin 3) :=
  ∑ i ∈ region o, ((i j:ℝ) - o j) *
    ∑ d, 2*c19Weight d * (flow (trial o a s 2) i (nb i d) -
      flow (trial o 0 s 2) i (nb i d))

theorem firstCenter (o : CubicSite) (a s : ℝ) (j : Fin 3) :
    center (region o) o a s 2 j = ((1/19)*impulse o a s j) / total a := by
  have z := (startsAtRest (region o) o a s j).2
  rw [← sub_zero (center (region o) o a s 2 j),← z]
  unfold center impulse
  rw [← sub_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply congrArg (fun x : ℝ => x / total a)
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub,changeWeight o a s 1 i]
  ring

/-- Use only at times with summability and nonzero denominator proved. -/
def full (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) :=
  (∑' i, ((i j:ℝ) - o j) * weight o a s m i) / ∑' i, weight o a s m i

theorem fullCharge {s : ℝ} (p : ∀ i, 0 ≤ pop s i) (o : CubicSite) (a : ℝ) :
    ∑' i, weight o a s 2 i = total a := by
  rw [← conserved (o:=o) p a]
  exact tsum_eq_sum (fun i h => outside h p a)

theorem fullMoment {s : ℝ} (p : ∀ i, 0 ≤ pop s i) (o : CubicSite) (a : ℝ) (j : Fin 3) :
    full o a s 2 j = center (region o) o a s 2 j := by
  unfold full center
  rw [fullCharge p]
  apply congrArg (fun x : ℝ => x / total a)
  apply tsum_eq_sum
  intro i h
  rw [outside h p a,mul_zero]

theorem fullControl (o : CubicSite) (a : ℝ) (j : Fin 3) : full o a 0 2 j = 0 := by
  let f (i : CubicSite) := ((i j:ℝ) - o j) * weight o a 0 2 i
  let e : CubicSite ≃ CubicSite := ⟨flip o,flip o,flipTwice o,flipTwice o⟩
  have z (i) : f (e i) = -f i := by
    change f (flip o i) = _
    simp only [f,controlWeight]
    simp only [flip,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
    ring
  have eq := e.tsum_eq f
  simp only [z,tsum_neg] at eq
  change (∑' i, f i) / _ = 0
  rw [show ∑' i, f i = 0 by linarith only [eq],zero_div]

theorem matched {s : ℝ} (p : ∀ i, 0 ≤ pop s i) (o : CubicSite) (a : ℝ) (j : Fin 3) :
    full o a s 2 j - full o a 0 2 j = ((1/19)*impulse o a s j) / total a := by
  rw [fullControl,sub_zero,fullMoment p,firstCenter]

end LeanNewton.Electron.Wave
end
