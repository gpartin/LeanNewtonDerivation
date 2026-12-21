import Companion.Highest
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

namespace Drift

def Vec (x : ℝ → C3) (d : ℕ) (v : C3) := ∀ k, Top (fun a => x a k) d (v k)
structure Leading (x : ℝ → Q) (p c : ℕ) (v : Q) : Prop where
  psi : ∀ i, Vec (fun a => (x a).psi i) p (v.psi i)
  chi : ∀ i, Vec (fun a => (x a).chi i) c (v.chi i)

variable {p c : ℕ} {x y : ℝ → C3} {u v : C3}

theorem Vec.area (a : Vec x c u) (b : Vec y p v) :
    Vec (fun t => wedge (x t) (y t)) (c+p) (wedge u v) := by
  intro k
  fin_cases k
  · exact ((a 0).mul (b 1)).sub ((a 1).mul (b 0))
  · exact ((a 0).mul (b 2)).sub ((a 2).mul (b 0))
  · exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))

theorem Vec.mass (a : Vec x c u) :
    Top (fun t => (density (x t):ℂ)) (c+c) (density u:ℂ) := by
  simp only [density,Complex.ofReal_sum,← Complex.mul_conj,← Complex.star_def]
  exact Top.sum _ (fun i => (a i).mul (a i).conj)

theorem Vec.twist (a : Vec x c u) (b : Vec y p v) :
    Vec (fun t => adj (x t) (y t)) (c+p) (adj u v) := by
  intro k
  fin_cases k
  · change Top (fun a => -star (x a 1)*y a 0 - star (x a 2)*y a 1) _ (-star (u 1)*v 0 - star (u 2)*v 1)
    simpa only [neg_mul,one_mul] using
      ((((a 1).conj.mul (b 0)).scale (-1)).sub ((a 2).conj.mul (b 1)))
  · exact ((a 0).conj.mul (b 0)).sub ((a 2).conj.mul (b 2))
  · exact ((a 0).conj.mul (b 1)).add ((a 1).conj.mul (b 2))

theorem lap_top {F : ℝ → CubicSite → C3} {G : CubicSite → C3}
    (h : ∀ i, Vec (fun t => F t i) p (G i)) (i : CubicSite) :
    Vec (fun t => lap (F t) i) p (lap G i) := by
  intro k
  unfold lap scalarC19Laplacian
  exact Top.sum (Finset.univ : Finset C19Neighbor) (fun d => ((h i k).sub (h (nb i d) k)).scale (c19Weight d))

theorem Leading.area {X : ℝ → Q} {V : Q} (h : Leading X p c V) (i : CubicSite) :
    Vec (fun a => W (X a) i) (c+p) (W V i) := (h.chi i).area (h.psi i)

theorem Leading.current {X : ℝ → Q} {V : Q} (h : Leading X p c V) (D : Patch) (u : Shape) :
    Top (fun a => (LightDeflection.Matter.drift D u (X a):ℂ))
      (c+p+(c+p)) (LightDeflection.Matter.drift D u V:ℂ) := by
  simp only [LightDeflection.Matter.drift,flowArea,Complex.ofReal_sum,Complex.ofReal_mul]
  refine Top.sum _ (fun i => Top.sum _ (fun d => ?_))
  exact (Top.sum _ (fun k => (((h.area i k).conj).mul (h.area (nb i d) k)).im)).scale
    (↑(-(1/361):ℝ)) |>.scale ((↑(u (nb i d)-u i):ℂ)*↑(c19Weight d))



end Drift
end LeanNewton.Weak
end
