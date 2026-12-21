import Companion.JetShells
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate

namespace Cert

def unit : ℤ := 100000000000000000000

structure R where
  l : ℤ
  h : ℤ

def num (k : ℤ) : R := ⟨k*unit,k*unit⟩
def R.ok (a : R) (x : ℝ) := (a.l:ℝ) ≤ x * ↑unit ∧ x * ↑unit ≤ (a.h:ℝ)
def R.neg (a : R) : R := ⟨-a.h,-a.l⟩
def R.add (a b : R) : R := ⟨a.l+b.l,a.h+b.h⟩
def R.mul (a b : R) : R :=
  let l := min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h))
  let h := max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h))
  ⟨l / unit, -((-h) / unit)⟩

variable {a b : R} {x y : ℝ}
theorem num_ok (k : ℤ) : (num k).ok k := by simp [num,R.ok]
theorem R.ok.neg (p : a.ok x) : a.neg.ok (-x) := by
  simpa [R.ok,R.neg] using And.intro p.2 p.1
theorem R.ok.add (p : a.ok x) (q : b.ok y) : (a.add b).ok (x+y) := by
  simpa [R.ok,R.add,add_mul] using And.intro (add_le_add p.1 q.1) (add_le_add p.2 q.2)

private theorem corners {l u L U d e : ℝ} (p : l ≤ d ∧ d ≤ u) (q : L ≤ e ∧ e ≤ U) :
    min (min (l*L) (l*U)) (min (u*L) (u*U)) ≤ d*e ∧
    d*e ≤ max (max (l*L) (l*U)) (max (u*L) (u*U)) := by
  have t (z : ℝ) : min (z*L) (z*U) ≤ z*e ∧ z*e ≤ max (z*L) (z*U) := by
    rcases le_total 0 z with h|h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left q.1 h),
        (mul_le_mul_of_nonneg_left q.2 h).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left q.2 h),
      (mul_le_mul_of_nonpos_left q.1 h).trans (le_max_left _ _)⟩
  rcases le_total 0 e with h|h
  · exact ⟨(min_le_left _ _).trans ((t l).1.trans (mul_le_mul_of_nonneg_right p.1 h)),
      ((mul_le_mul_of_nonneg_right p.2 h).trans (t u).2).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans ((t u).1.trans (mul_le_mul_of_nonpos_right p.2 h)),
    ((mul_le_mul_of_nonpos_right p.1 h).trans (t l).2).trans (le_max_left _ _)⟩

theorem R.ok.mul (p : a.ok x) (q : b.ok y) : (a.mul b).ok (x*y) := by
  have r := corners p q
  have t (i : ℤ) : ((i / unit : ℤ):ℝ)*↑unit ≤ i := by
    exact_mod_cast Int.ediv_mul_le i (by decide : unit ≠ 0)
  have pos : (0:ℝ) < ↑unit := by norm_num [unit]
  have ee : x*y*↑unit*↑unit = x*↑unit*(y*↑unit) := by ring
  have lower := t (min (min (a.l*b.l) (a.l*b.h)) (min (a.h*b.l) (a.h*b.h)))
  have upper := t (-max (max (a.l*b.l) (a.l*b.h)) (max (a.h*b.l) (a.h*b.h)))
  rw [Int.cast_neg] at upper
  simp only [Int.cast_mul,Int.cast_min,Int.cast_max] at lower upper
  constructor
  · apply (mul_le_mul_iff_left₀ pos).mp
    rw [ee]
    exact lower.trans r.1
  · apply (mul_le_mul_iff_left₀ pos).mp
    rw [ee]
    simp only [R.mul,Int.cast_neg,neg_mul]
    exact r.2.trans (by simpa only [neg_neg] using neg_le_neg upper)

structure C where
  r : R
  im : R

def C.ok (a : C) (z : ℂ) := a.r.ok z.re ∧ a.im.ok z.im
def realC (a : R) : C := ⟨a,num 0⟩
def lit (a : ℤ) := realC (num a)
def C.neg (a : C) : C := ⟨a.r.neg,a.im.neg⟩
def C.add (a b : C) : C := ⟨a.r.add b.r,a.im.add b.im⟩
def C.conj (a : C) : C := ⟨a.r,a.im.neg⟩
def C.mul (a b : C) : C := ⟨(a.r.mul b.r).add (a.im.mul b.im).neg,
  (a.r.mul b.im).add (a.im.mul b.r)⟩

theorem real_ok (h : a.ok x) : (realC a).ok x := ⟨h,by simp [realC,num,R.ok]⟩
theorem lit_ok (i : ℤ) : (lit i).ok i := by simpa [lit] using real_ok (num_ok i)
theorem zero_ok : (lit 0).ok 0 := by simpa using lit_ok 0

variable {u v : C} {z w : ℂ}
theorem C.ok.neg (p : u.ok z) : u.neg.ok (-z) := ⟨p.1.neg,p.2.neg⟩
theorem C.ok.add (p : u.ok z) (q : v.ok w) : (u.add v).ok (z+w) :=
  ⟨p.1.add q.1,p.2.add q.2⟩
theorem C.ok.conj (p : u.ok z) : u.conj.ok (star z) := ⟨p.1,p.2.neg⟩
theorem C.ok.mul (p : u.ok z) (q : v.ok w) : (u.mul v).ok (z*w) := by
  refine ⟨?_,(p.1.mul q.2).add (p.2.mul q.1)⟩
  rw [Complex.mul_re,sub_eq_add_neg]
  exact (p.1.mul q.1).add (p.2.mul q.2).neg

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
