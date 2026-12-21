import Companion.PacketEnvelope
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

attribute [local irreducible] z c sine base h2 stiffness

def drive (s : ℝ) (F : CubicSite → C3) (i j : CubicSite) (k : Fin 3) :=
  (potential s i - potential s j) * dot (F i k) (F j k)

def cost (s : ℝ) (x y : Q) (i j : CubicSite) (k : Fin 3) :=
  (star (defect s x y i k) * W y j k + star (W y i k) * defect s x y j k).im +
    sine * (star (changeW x y i k) * changeW x y j k).im

private theorem rotate (u v : ℂ) :
    star (star (c*z) * u) * (star (c*z)*v) = star u * v := by
  have r : (c*z) * star (c*z) = 1 :=
    (Complex.mul_conj _).trans (by rw [unit_pair,Complex.ofReal_one])
  rw [star_mul,star_star]
  linear_combination (star u * v)*r

private theorem product (u v a b du dv e f : ℂ) (l r : ℝ)
    (p : (sine:ℂ)*du = Complex.I*(h2:ℂ)*((l:ℂ)*u+(stiffness:ℂ)*a)+e)
    (q : (sine:ℂ)*dv = Complex.I*(h2:ℂ)*((r:ℂ)*v+(stiffness:ℂ)*b)+f) :
    sine * ((star u*v).im - (star (u+du)*(v+dv)).im) =
      h2 * ((l-r)*dot u v + stiffness * (dot a v - dot u b)) -
        ((star e*v+star u*f).im + sine*(star du*dv).im) := by
  have pr := congrArg Complex.re p
  have pi := congrArg Complex.im p
  have qr := congrArg Complex.re q
  have qi := congrArg Complex.im q
  simp [dot,Complex.mul_re,Complex.mul_im] at pr pi qr qi ⊢
  linear_combination -v.im*pr + v.re*pi + u.im*qr - u.re*qi

theorem component (s : ℝ) (x y : Q) (i j : CubicSite) (k : Fin 3) :
    sine * ((star (W y i k) * W y j k).im -
      (star (W (future x y) i k) * W (future x y) j k).im) =
    h2 * (drive s (W y) i j k + stiffness * kinetic (W y) i j k) - cost s x y i j k := by
  have h := product _ _ _ _ _ _ _ _ _ _ (envelope s x y i k) (envelope s x y j k)
  have eq (m) : W y m k + changeW x y m k = star (c*z) * W (future x y) m k :=
    by unfold changeW; ring
  rw [eq,eq,rotate] at h
  exact h

/-- Change in the full directed C19 current. No frozen chi approximation. -/
theorem current_law (s : ℝ) (x y : Q) {D : Patch} (inside : Inside D (W y)) :
    361 * sine * (LightDeflection.Matter.drift D inwardChart (future x y) -
      LightDeflection.Matter.drift D inwardChart y) =
    h2 * total D (drive s (W y)) - total D (cost s x y) := by
  have zero := kinetic_zero inside
  rw [← add_zero (total D (drive s (W y))),← mul_zero stiffness,← zero]
  unfold LightDeflection.Matter.drift total
  simp only [flowArea,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro k _
  change 361 * sine * (dir i d * (-(1/361) * _) - dir i d * (-(1/361) * _)) = _
  linear_combination dir i d * component s x y i (nb i d) k

end LeanNewton.Packet
end
