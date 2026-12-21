import Companion.SignedStencil
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def tally (l : List C) := l.foldr C.add (lit 0)

def push (p : P) := tally (List.ofFn (fun d =>
  (lit (wt d * jump d)).mul (result (shift p d)).v))

def coeff (q : P) := tally (radiusTwo.map (fun p =>
  ((result p).s q).conj.mul (push p)))

def pass (e : Entry) : Bool := decide (e.lo4 ≤ (coeff (coords e)).im.l)

theorem tally_ok {α : Type} {x : α → C} {f : α → ℂ} (l : List α)
    (h : ∀ i ∈ l, (x i).ok (f i)) : (tally (l.map x)).ok (l.map f).sum := by
  induction l with
  | nil => exact zero_ok
  | cons a l ih =>
    exact (h a (by simp)).add (ih (fun j m => h j (by simp [m])))

def fluxAt (n : ℕ) (i : CubicSite) :=
  ∑ d, ↑(c19Weight d * rel i (nb i d) : ℝ) * (jets n 3 (nb i d)).area.val

theorem push_ok (n : ℕ) (hn : 3 ≤ n) (p : P) :
    (push p).ok (fluxAt n (loc n p)) := by
  let f := fun d => ↑(c19Weight d * rel (loc n p) (nb (loc n p) d) : ℝ) *
    (jets n 3 (nb (loc n p) d)).area.val
  let x := fun d => (lit (wt d * jump d)).mul (result (shift p d)).v
  have h (d : C19Neighbor) : (x d).ok (f d) := by
    have e : rel (loc n p) (nb (loc n p) d) = (jump d:ℝ) := by
      simp [jump,rel,lateral,stepAt]; ring
    unfold x f
    rw [e,weightZ,← Int.cast_mul,loc_step]
    push_cast
    have t := lit_ok (wt d * jump d)
    rw [Int.cast_mul] at t
    exact t.mul (fields n hn _).2.1
  have u := tally_ok (x:=x) (f:=f) (List.ofFn id) (fun d _ => h d)
  simpa only [List.map_ofFn,Function.comp_def,id_eq,List.sum_ofFn,push,fluxAt,x,f] using u

theorem flip_flux (n : ℕ) (hn : 3 ≤ n) (p : P) :
    fluxAt n (flip n (loc n p)) = -fluxAt n (loc n p) := by
  unfold fluxAt
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  have r : nb (flip n (loc n p)) (flipDir d) =
      flip n (nb (loc n p) d) := (mirroredNeighbor _ _ _).symm
  have e (i j : CubicSite) : rel (flip n i) (flip n j) = -rel i j := by
    simp [rel,flip,lateral,mirror]; ring
  rw [r,keepWeight,e,loc_step,← (fields n hn (shift p d)).1]
  simp

theorem local_flux (n : ℕ) (i : CubicSite) :
    localRate n 3 i = skew (jets n 3 i).area.slope (fluxAt n i) := by
  simp only [localRate,skew,fluxAt,Finset.mul_sum,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Complex.mul_im,Complex.mul_re]
  ring

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
