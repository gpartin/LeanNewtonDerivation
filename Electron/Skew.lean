import Electron.Recoil
import Electron.Impulse
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- A probe focused at diagonal (n+1), with two equidistant sampling sites. -/
def skew (n : ℕ) (a s : ℝ) :=
  let q := trial (diagonal (n+1)) a s 2
  (q.psi (diagonal (n+2)) 0).re - (q.psi (diagonal n) 0).re

def strength := links (diagonal 1) 0

theorem strengthPos : 0 < strength :=
  linked (d:=16) (by funext j; fin_cases j <;> rfl)

theorem translate (o i : CubicSite) : links o i = links (o-i) 0 := by
  unfold links
  apply Finset.sum_congr rfl
  intro d _
  have b : nb i d - o = nb 0 d - (o-i) := by
    funext j
    change i j + c19Coord j d - o j = (0:ℤ) + c19Coord j d - (o j - i j)
    ring
  simp only [profile,b]

theorem reflected (o : CubicSite) : links (-o) 0 = links o 0 := by
  unfold links
  apply Fintype.sum_equiv revPerm
  intro d
  have b : nb 0 d - -o = -(nb 0 (c19Reverse d) - o) := by
    funext j
    change (0:ℤ) + c19Coord j d - -o j = -(0 + c19Coord j (c19Reverse d) - o j)
    rw [c19_reverse_coord]
    ring
  simp only [show revPerm d = c19Reverse d from rfl,weightBack,profile,b,delta,neg_eq_zero]

def scale (a : ℝ) := a * (2/361) * strength / 361

theorem skewLaw (n : ℕ) (a s : ℝ) :
    skew n a s = scale a * rad s (diagonal (n+1)) * s *
      (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+2))) := by
  have e (m : ℕ) : diagonal (m+1) - diagonal m = diagonal 1 := by
    funext j
    fin_cases j <;> simp [diagonal]
  have off (m : ℕ) : diagonal (m+1) ≠ diagonal m := by
    intro h
    have b := congrFun h 1
    simp [diagonal] at b
  have x := departure (off (n+1)) a s
  have y := departure (off n).symm a s
  rw [translate,← neg_sub (diagonal (n+2)),reflected,e (n+1)] at x
  rw [translate,e,← neg_sub (diagonal (n+1)),e,evenPacket] at y
  unfold skew scale strength
  dsimp only
  rw [Complex.sub_re] at x y
  unfold rad radius at x y ⊢
  linear_combination x - y

def slopeAt (n : ℕ) (a : ℝ) := deriv (skew n a) 0

theorem slopeEq (n : ℕ) (a : ℝ) :
    slopeAt n a = scale a * χref *
      (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+2))) := by
  have f : DifferentiableAt ℝ (fun s => scale a * rad s (diagonal (n+1))) 0 := by
    unfold rad radius
    fun_prop
  have g := ((f.hasDerivAt).mul (hasDerivAt_id' (0:ℝ))).mul_const
    (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+2)))
  unfold slopeAt
  rw [funext (skewLaw n a)]
  simpa [rad,radius] using g.deriv

def amplitudeGain (a : ℝ) := (Real.sqrt 2)^2 * (scale a * χref) *
    (1/(4*Real.pi*Real.sqrt 2) + 1/(4*Real.pi*Real.sqrt 2))

theorem outwardSignal {a : ℝ} (ha : 0 < a) :
    0 < amplitudeGain a ∧
    Tendsto (fun n => latticeRadius (diagonal n)^2 * slopeAt n a)
      atTop (𝓝 (amplitudeGain a)) := by
  constructor
  · have b := strengthPos
    unfold amplitudeGain scale
    positivity
  have scaleLimit : Tendsto (fun n : ℕ => ((n:ℝ)/((n:ℝ)+1))^2) atTop (𝓝 1) := by
    have small : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right
        (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
    have f := (small.const_sub 1).pow 2
    rw [sub_zero,one_pow] at f
    apply f.congr
    intro n
    field_simp
    ring
  have b := diagonal_gradient.comp (tendsto_add_atTop_nat 1)
  have l := diagonal_gradient.add (scaleLimit.mul b)
  rw [one_mul] at l
  apply (l.const_mul ((Real.sqrt 2)^2 * (scale a * χref))).congr
  intro n
  simp only [Function.comp_apply,slopeEq]
  rw [show latticeRadius (diagonal n) = (n:ℝ)*Real.sqrt 2 from LightDeflection.Release.radialSize n]
  push_cast
  field_simp
  ring

end LeanNewton.Electron.Wave
end
