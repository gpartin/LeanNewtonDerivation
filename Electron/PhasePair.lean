import Electron.Seven
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- First computed layer, with the same source, focus, and packet as skewLaw. -/
def frame (n : ℕ) (a s : ℝ) := trial (diagonal (n+1)) a s 2

theorem realDifference (n : ℕ) (a s : ℝ) :
    (frame n a s).psi (diagonal (n+2)) 0 - (frame n a s).psi (diagonal n) 0 =
      ↑(skew n a s) := by
  have e (m : ℕ) : diagonal (m+1) - diagonal m = diagonal 1 := by
    funext j
    fin_cases j <;> simp [diagonal]
  have off (m : ℕ) : diagonal (m+1) ≠ diagonal m := by
    intro h
    have b := congrFun h 1
    simp [diagonal] at b
  apply Complex.ext
  · simp only [frame,skew,Complex.sub_re,Complex.ofReal_re]
  · unfold frame
    rw [(side (off (n+1)) a s).1,(side (off n).symm a s).1,e (n+1),
      ← neg_sub (diagonal (n+1)),e,evenPacket]
    simp only [Complex.sub_im,Complex.ofReal_im,sub_self]

def phaseFactor (q : Q) (o r : CubicSite) :=
  (star (W q o 1) * q.chi r 2).im / 361

/-- All other contributions on the two axial links, including transverse
chi and the change of axial chi between the two sites. -/
def remainder (q : Q) (o l r : CubicSite) : ℝ :=
  ((star (W q o 0) * (W q l 0 - W q r 0)).im +
   (star (W q o 1) * (q.chi l 0 * q.psi l 2 - q.chi r 0 * q.psi r 2 +
     (q.chi r 2 - q.chi l 2) * q.psi l 0)).im +
   (star (W q o 2) * (W q l 2 - W q r 2)).im) / 361

theorem resolveFlow (q : Q) (o l r : CubicSite) (z : ℝ)
    (e : q.psi r 0 - q.psi l 0 = (z:ℂ)) :
    flow q o r - flow q o l = phaseFactor q o r * z + remainder q o l r := by
  have b : star (W q o 1) * (W q l 1 - W q r 1) =
      star (W q o 1) * q.chi r 2 * (z:ℂ) +
      star (W q o 1) * (q.chi l 0 * q.psi l 2 - q.chi r 0 * q.psi r 2 +
        (q.chi r 2 - q.chi l 2) * q.psi l 0) := by
    rw [← e]
    simp only [W,wedge]
    ring
  have b' := congrArg Complex.im b
  rw [mul_sub,Complex.sub_im,Complex.add_im,
    show ∀ b : ℂ, (b * (z:ℂ)).im = b.im * z by intro t; simp [Complex.mul_im]] at b'
  simp only [flowArea,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    phaseFactor,remainder,show ∀ k : Fin 3,
      star (W q o k) * (W q l k - W q r k) =
        star (W q o k) * W q l k - star (W q o k) * W q r k by intro k; ring,Complex.sub_im]
  simp only [show Fin.succ (0:Fin 2) = 1 from rfl,show Fin.succ (0:Fin 1) = 1 from rfl,
    show Fin.succ (1:Fin 2) = 2 from rfl]
  linear_combination b' / 361

def centerLink (n : ℕ) (a s : ℝ) :=
  -(2 * projection 15) * c19Weight 15 * mixedFlow (diagonal (n+1))
    (frame n a s) (diagonal (n+1)) (nb (diagonal (n+1)) 15)

theorem centerLinkLaw (n : ℕ) (a s : ℝ) :
    centerLink n a s =
      phaseFactor (frame n a s) (diagonal (n+1)) (diagonal (n+2)) *
      (scale a * rad s (diagonal (n+1)) * s *
        (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+2)))) +
      remainder (frame n a s) (diagonal (n+1)) (diagonal n) (diagonal (n+2)) := by
  have b : nb (diagonal (n+1)) 15 = diagonal n := by
    funext j
    change diagonal (n+1) j + c19Coord j 15 = _
    fin_cases j <;> simp [diagonal,c19Coord]
  have c : flip (diagonal (n+1)) (diagonal n) = diagonal (n+2) := by
    funext j
    fin_cases j <;> simp [flip,diagonal] <;> omega
  have f : flip (diagonal (n+1)) (diagonal (n+1)) = diagonal (n+1) := by
    unfold flip
    abel
  rw [← skewLaw,← resolveFlow _ _ _ _ _ (realDifference n a s)]
  simp only [centerLink,b,splitFlow,f,c]
  norm_num [projection,c19Coord,c19Weight]
  ring

end LeanNewton.Electron.Wave
end
