import Electron.Rest
noncomputable section
namespace LeanNewton.Electron
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 400000

/-- Directed change per signed initial charge and step, unit bond weight. -/
def responseAt (v : Shape) (a : ℝ) (i j : CubicSite) (s : ℝ) :=
  (flow (run v a s 2) i j - flow (run v a s 1) i j) / signed v a s i

private theorem cancel (a s : ℝ) (i j : CubicSite) :
    a^2 * raw prior i j s a =
      root.im * a^2 * (Complex.normSq (common a) * LightDeflection.Matter.reading uniform i j s) := by
  simp only [raw,phaseOut,LightDeflection.Matter.reading,skewPhase,prior,uniform,Complex.star_def,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_im,Complex.ofReal_re]
  field_simp [positiveS.ne']
  ring

theorem firstStep {v : Shape} {i j : CubicSite} (hi : i ≠ 0) (hj : j ≠ 0)
    (fi : flatAt v i) (fj : flatAt v j) {a : ℝ} (p : a ≠ 0) :
    responseAt v a i j =ᶠ[𝓝 0] fun s => Complex.normSq (common a) * LightDeflection.Matter.reading uniform i j s := by
  filter_upwards [environment] with s env
  have ok (l : CubicSite) : 0 ≤ pop s l := by rw [← (env.2 0 l).2]; positivity
  have h := release v a s
  have t : root.im * a^2 ≠ 0 := mul_ne_zero rootLaw.2.2.1.ne (pow_ne_zero _ p)
  rw [responseAt,h.2.1,sub_zero,h.2.2,fi.1,mul_one,run,
    rawCurrent _ _ _ hi hj fi fj (ok i) (ok j),cancel,mul_div_cancel_left₀ _ t]

theorem firstSlope {v : Shape} {i j : CubicSite} (hi : i ≠ 0) (hj : j ≠ 0)
    (fi : flatAt v i) (fj : flatAt v j) {a : ℝ} (p : a ≠ 0) :
    HasDerivAt (responseAt v a i j)
      (Complex.normSq (common a) * (fixedScale * (dclock j - dclock i))) 0 :=
  ((twoReadings i j hi hj).2.const_mul _).congr_of_eventuallyEq (firstStep hi hj fi fj p)

end LeanNewton.Electron
end
