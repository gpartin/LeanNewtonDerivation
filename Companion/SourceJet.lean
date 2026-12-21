import Companion.RateSupport
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

/-- Value and first derivative at zero source. All operations below
are exact and the derivative is with respect to a real variable. -/
structure Jet where
  val : ℂ
  slope : ℂ

namespace Jet

def tracks (j : Jet) (f : ℝ → ℂ) := f 0 = j.val ∧ HasDerivAt f j.slope 0
def atZero (f : ℝ → ℂ) : Jet := ⟨f 0,deriv f 0⟩
def plus (a b : Jet) : Jet := ⟨a.val+b.val,a.slope+b.slope⟩
def sub (a b : Jet) : Jet := ⟨a.val-b.val,a.slope-b.slope⟩
def times (a b : Jet) : Jet := ⟨a.val*b.val,a.slope*b.val+a.val*b.slope⟩
def bar (a : Jet) : Jet := ⟨star a.val,star a.slope⟩
def scale (k : ℂ) (a : Jet) : Jet := ⟨k*a.val,k*a.slope⟩

variable {f g : ℝ → ℂ} {a b : Jet}
theorem tracks.eq (p : a.tracks f) : atZero f = a := by
  cases a
  exact congrArg₂ Jet.mk p.1 p.2.deriv

theorem tracks.plus (p : a.tracks f) (q : b.tracks g) :
    (a.plus b).tracks (fun s => f s+g s) :=
  ⟨congrArg₂ (· + ·) p.1 q.1,p.2.fun_add q.2⟩

theorem tracks.sub (p : a.tracks f) (q : b.tracks g) :
    (a.sub b).tracks (fun s => f s-g s) :=
  ⟨congrArg₂ (· - ·) p.1 q.1,p.2.fun_sub q.2⟩

theorem tracks.times (p : a.tracks f) (q : b.tracks g) :
    (a.times b).tracks (fun s => f s*g s) := by
  refine ⟨congrArg₂ (· * ·) p.1 q.1,?_⟩
  have t := p.2.fun_mul q.2
  rw [p.1,q.1] at t
  exact t

theorem tracks.scale (k : ℂ) (p : a.tracks f) :
    (a.scale k).tracks (fun s => k*f s) :=
  ⟨congrArg (k * ·) p.1,p.2.const_mul k⟩

theorem tracks.bar (p : a.tracks f) :
    a.bar.tracks (fun s => star (f s)) :=
  ⟨congrArg star p.1,p.2.star⟩

def L (F : CubicSite → Jet) (i : CubicSite) : Jet :=
  ⟨∑ d, (c19Weight d:ℂ)*((F i).val-(F (nb i d)).val),
   ∑ d, (c19Weight d:ℂ)*((F i).slope-(F (nb i d)).slope)⟩

theorem lap_tracks (F : CubicSite → Jet) (x : ℝ → CubicSite → C3) (k : Fin 3)
    (h : ∀ i, (F i).tracks (fun s => x s i k)) (i : CubicSite) :
    (L F i).tracks (fun s => lap (x s) i k) := by
  constructor
  · simp only [lap,scalarC19Laplacian,L]
    apply Finset.sum_congr rfl
    intro d _
    change (c19Weight d:ℂ)*(x 0 i k-x 0 (nb i d) k) = _
    exact congrArg ((c19Weight d:ℂ) * ·) (congrArg₂ (· - ·) (h i).1 (h (nb i d)).1)
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun d _ => ((h i).2.fun_sub (h (nb i d)).2).const_mul (c19Weight d:ℂ))

open private square_rate from Companion.Differential

def well (p c : Jet) : Jet :=
  ⟨↑(Complex.normSq p.val + 3*(Complex.normSq c.val-361)^5/19^8:ℝ),
   ↑(ns p.val p.slope + 3*(5*(Complex.normSq c.val-361)^4*ns c.val c.slope)/19^8:ℝ)⟩

def densityPair (p c : Jet) : Jet :=
  ⟨↑(Complex.normSq c.val + Complex.normSq p.val:ℝ),↑(ns c.val c.slope + ns p.val p.slope:ℝ)⟩

theorem well_tracks (p : a.tracks f) (q : b.tracks g) :
    (well a b).tracks (fun s => ↑(Complex.normSq (f s) + 3*(Complex.normSq (g s)-361)^5/19^8:ℝ)) := by
  refine ⟨by simp only [p.1,q.1]; rfl,?_⟩
  have h := ((square_rate _ p.2).fun_add
    (((((square_rate _ q.2).sub_const 361).fun_pow 5).const_mul 3).div_const (19^8))).ofReal_comp
  simpa only [p.1,q.1,Nat.cast_ofNat,well] using h

theorem density_tracks (p : a.tracks f) (q : b.tracks g) :
    (densityPair a b).tracks (fun s => ↑(Complex.normSq (g s) + Complex.normSq (f s):ℝ)) := by
  refine ⟨by simp only [p.1,q.1]; rfl,?_⟩
  simpa only [p.1,q.1,densityPair] using
    ((square_rate _ q.2).fun_add (square_rate _ p.2)).ofReal_comp

end Jet

end Drift.Certificate
end LeanNewton.Weak
end
