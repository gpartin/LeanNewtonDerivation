import Companion.PacketKinetic
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

/-- Use the populated rest roots. No vacuum carrier at radius 19. -/
def base := (χref:ℝ)^2 + bath
def z := V2.harmonicPhaseStep (1/19) base
def c := V2.harmonicPhaseStep (1/19) K
def sine := 2 * z.im
def h2 := (1/19:ℝ)^2
def stiffness := 2 * (χref:ℝ)^2 / 361

theorem sine_pos : 0 < sine :=
  mul_pos (by norm_num) (mul_pos (by norm_num : (0:ℝ) < 1/19)
    (Real.sqrt_pos.2 background_interior.2.2.2))

theorem unit_z : z * star z = 1 := by
  have h : Complex.normSq z = 1 :=
    (V2.harmonic_phase_step_laws _ _ background_interior.2.2.2.le).1
  exact (Complex.mul_conj z).trans (by rw [h,Complex.ofReal_one])

theorem unit_pair : Complex.normSq (c*z) = 1 := by
  have a : Complex.normSq c = 1 :=
    (V2.harmonic_phase_step_laws _ _ background_interior.2.2.1.le).1
  have b : Complex.normSq z = 1 :=
    (V2.harmonic_phase_step_laws _ _ background_interior.2.2.2.le).1
  rw [Complex.normSq_mul,a,b,one_mul]

theorem root_sum : z + star z = 2 - (h2:ℂ) * base := by
  rw [← Complex.ofReal_mul]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.star_def,Complex.conj_re]
    change (1 - h2 * base / 2) + (1 - h2 * base / 2) = 2 - h2 * base
    ring
  · simp

theorem root_diff : z - star z = Complex.I * (sine:ℂ) := by
  apply Complex.ext <;> simp [sine,Complex.mul_re,Complex.mul_im]
  ring

attribute [local irreducible] z c sine base h2 stiffness

/-- Contract the full Psi row with the middle chi, without assuming
orthogonality, fixed polarization or vanishing back reaction. -/
def mix (x y : Q) (i : CubicSite) := wedge (y.chi i) (x.psi i)
def densitySum (y : Q) (i : CubicSite) := density (y.chi i) + density (y.psi i)
def bond (y : Q) (i : CubicSite) (k : Fin 3) :=
  (2/361:ℂ) * wedge (y.chi i) (adj (y.chi i) (lap (W y) i)) k

private theorem row (p q r g : C3) (k : Fin 3) (s : ℝ) :
    wedge r (advanceRow (1/19) p q
      (c3Add (c3ScaleReal (-s) q) (c3ScaleReal (-2/361) g))) k =
    2*wedge r q k - wedge r p k -
      (h2:ℂ)*((s:ℂ)*wedge r q k + (2/361:ℂ)*wedge r g k) := by
  unfold h2
  fin_cases k <;> simp [wedge,advanceRow,c3Add,c3ScaleReal] <;> ring

theorem contracted (x y : Q) (i : CubicSite) (k : Fin 3) :
    mix (advance (1/19) x y) y i k = 2*W y i k - mix x y i k -
      (h2:ℂ)*((densitySum y i:ℂ)*W y i k + bond y i k) :=
  row (x.psi i) (y.psi i) (y.chi i) (adj (y.chi i) (lap (W y) i)) k (densitySum y i)

/-- One exact centered KG-to-envelope identity. The second difference
in the rotating frame is retained, including counter-rotating modes. -/
theorem demod (p q r g : ℂ) (S : ℝ)
    (e : r = 2*q-p-(h2:ℂ)*((S:ℂ)*q+g)) :
    (sine:ℂ) * (star z*r-q) = Complex.I *
      ((h2:ℂ)*(((S:ℂ)-base)*q+g) + star z*(star z*r - 2*q + z*p)) := by
  have main : (z-star z)*(star z*r-q) +
      ((h2:ℂ)*(((S:ℂ)-base)*q+g) + star z*(star z*r - 2*q + z*p)) = 0 := by
    linear_combination e + (p+r)*unit_z - q*root_sum
  rw [root_diff] at main
  linear_combination -Complex.I * main + (sine:ℂ)*(star z*r-q)*Complex.I_sq

/-- All terms are evaluated from the two committed layers. -/
def future (x y : Q) := advance (1/19) x y
def changeW (x y : Q) (i : CubicSite) (k : Fin 3) :=
  star (c*z) * W (future x y) i k - W y i k

def potential (s : ℝ) (i : CubicSite) := LeanNewton.load i s - base

def bend (x y : Q) (i : CubicSite) (k : Fin 3) :=
  star z * (star z * mix (future x y) y i k - 2*W y i k + z * mix x y i k)

def couplingError (s : ℝ) (y : Q) (i : CubicSite) (k : Fin 3) :=
  ((densitySum y i:ℂ) - LeanNewton.load i s)*W y i k +
    (bond y i k - (stiffness:ℂ)*lap (W y) i k)

def chiChange (x y : Q) (i : CubicSite) (k : Fin 3) :=
  star z * (star c * W (future x y) i k - mix (future x y) y i k)

def defect (s : ℝ) (x y : Q) (i : CubicSite) (k : Fin 3) :=
  Complex.I * ((h2:ℂ) * couplingError s y i k + bend x y i k) +
    (sine:ℂ) * chiChange x y i k

theorem envelope (s : ℝ) (x y : Q) (i : CubicSite) (k : Fin 3) :
    (sine:ℂ)*changeW x y i k = Complex.I * (h2:ℂ) *
      ((potential s i:ℂ)*W y i k + (stiffness:ℂ)*lap (W y) i k) +
      defect s x y i k := by
  have e := demod _ _ _ _ _ (contracted x y i k)
  unfold changeW potential defect couplingError bend chiChange future
  rw [star_mul,Complex.ofReal_sub]
  linear_combination e

end LeanNewton.Packet
end
