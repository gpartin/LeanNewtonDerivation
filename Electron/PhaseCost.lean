import Electron.FocusRows
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

open LightDeflection.Dynamic.Flyby.Modes

/-- Divide the central area by a times the local substrate radius by
factoring the polynomial, without division at zero amplitude. -/
def coefficient (o : CubicSite) (a s : ℝ) : ℂ :=
  (coupling * pop s o : ℝ) * axialPsi o a s -
    shifted a * driven a (rad s o) (LightDeflection.Matter.turn o s)

def quadrature (o : CubicSite) (a s : ℝ) :=
  (star (coefficient o a s) * LeanMetric.alpha).im

theorem centerFactor {o : CubicSite} (e : o ≠ 0) (a s : ℝ) (p : 0 ≤ pop s o) :
    W (trial o a s 2) o 1 = ↑(a * rad s o : ℝ) * coefficient o a s := by
  obtain ⟨x,y,z,t⟩ := focusRows e a s p
  change (trial o a s 2).chi o 0 * (trial o a s 2).psi o 2 -
    (trial o a s 2).chi o 2 * (trial o a s 2).psi o 0 = _
  rw [x,y,z,t,coefficient]
  have b : (↑(Real.sqrt (pop s o)):ℂ)^2 = ↑(pop s o) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt p]
  push_cast
  linear_combination (coupling:ℂ) * a * rad s o * axialPsi o a s * b

theorem phaseLaw {o i : CubicSite} (e : o ≠ 0) (b : i ≠ 0) (u : i ≠ o)
    (a s : ℝ) (p : ∀ j, 0 ≤ pop s j) :
    phaseFactor (trial o a s 2) o i =
      a * rad s o * rad s i * quadrature o a s / 361 := by
  rw [phaseFactor,centerFactor e a s (p o),chiEdge u b a s (p i)]
  simp only [quadrature,Complex.star_def,map_mul,Complex.conj_ofReal,
    Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem axialZero (i : CubicSite) :
    axialPsi i 0 0 = LeanMetric.beta := by
  have b : LeanMetric.beta = V2.harmonicPhaseStep (1/19) (χref^2+bath) := by
    rw [LeanMetric.beta,base.2.2]; rfl
  have e := LeanMetric.reference_rotors.2.2.2.2.2.2.2
  rw [base.2.2] at e
  have h : LightDeflection.Matter.load i 0 = χref^2 + bath := by
    simp [LightDeflection.Matter.load,rad,pop,population,radius,K]
  rw [axialPsi,LightDeflection.Matter.turn,h,← b]
  unfold H
  unfold LeanMetric.dt at e
  push_cast at e ⊢
  linear_combination -e

theorem lag : (star LeanMetric.beta * LeanMetric.alpha).im < 0 := by
  obtain ⟨_,_,ar,ai,br,bi,_⟩ := LeanMetric.reference_rotors
  have z := (mul_lt_mul_of_pos_right rotorOrder.1 ai).trans (mul_lt_mul_of_pos_left rotorOrder.2 (by linarith only [ar]))
  simp only [Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  linarith only [z]

private theorem scalarLag (x : ℂ) (r b : ℝ) (p : ℂ) (u : ℂ)
    (h : star u * u = 1) :
    (star ((r:ℂ)*x - u*((b:ℂ)-p)) * u).im =
      r * (star x * u).im - p.im := by
  have z : star ((r:ℂ)*x - u*((b:ℂ)-p)) * u =
      (r:ℂ)*(star x*u) - ((b:ℂ) - star p) * (star u*u) := by
    simp only [Complex.star_def,map_mul,map_sub,Complex.conj_ofReal]
    ring
  rw [z,h,mul_one]
  simp [Complex.mul_im]

theorem strictLag (o : CubicSite) : quadrature o 0 0 < 0 := by
  have u : star LeanMetric.alpha * LeanMetric.alpha = 1 := LeanMetric.reference_rotors.1
  have p : pop 0 o = bath := by simp [pop,population,radius,K]
  have r : shifted 0 = LeanMetric.alpha := by simp [shifted]
  rw [quadrature,coefficient,axialZero,r,p,driven,scalarLag _ _ _ _ _ u]
  have g : 0 < coupling := by norm_num [coupling,H]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg (mul_pos g background_interior.1) lag).trans priorPositive)

end LeanNewton.Electron.Wave
end
