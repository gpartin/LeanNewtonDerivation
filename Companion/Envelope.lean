import Companion.WeakTest
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000


/-- Finitely many local formulas. Bounds use David Ledvinka's
Mathlib dyadic_interval. Rational enclosures are proof data only. -/
def cell (t h : ℝ) (x y p c : ℂ) (u d : ℝ) (f l : ℂ) : ℂ :=
  let m : ℝ := Complex.normSq p + h*(Complex.normSq c - 361)^5
  let pc : ℝ := Complex.normSq p + Complex.normSq c
  let C := (2-(m:ℂ)*(t:ℂ))*(u:ℂ) - (2*(t:ℂ))*((d:ℂ)+star p*f*(t:ℂ))
  let P := (2-(pc:ℂ)*(t:ℂ))*p-x
  let R := (2-(m:ℂ)*(t:ℂ))*c-y-(2*(t:ℂ))*l
  C*P - R*((2*(t:ℂ)^2)*star c*f)

def wave (r t h : ℝ) (A B : ℂ) (b D u k : ℝ) :=
  let p := (B^2-(u:ℂ))*(b:ℂ)
  let c := A^2*↑(r+u*D : ℝ)
  let d := 24*u-k
  let f := (d:ℂ)*((B^2-1)*(b:ℂ))
  cell t h (B*(b:ℂ)) (A*(r:ℂ)) p c u d f ((d:ℂ)*A^2*(D:ℂ))

def innerBox (w : ℂ) := w.re ∈ Set.Icc (-6) (-1) ∧ w.im ∈ Set.Icc (-11) (-6)

def wingBox (w : ℂ) := w.re ∈ Set.Icc (-0.11) (-0.08) ∧ w.im ∈ Set.Icc 0.015 0.03

theorem inside_bound (r t h : ℝ) (A B : ℂ) (b D k : ℝ)
    (ar : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (ai : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (br : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (bi : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (hb : b ∈ Set.Icc 7.908657 7.908658)
    (hd : D ∈ Set.Icc 8.63477 8.63478)
    (hr : r ∈ Set.Icc 15.130465 15.130467)
    (ht : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (hh : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (hk : k ∈ Set.Icc 0 4) :
    innerBox (wave r t h A B b D 1 k) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,innerBox,wave,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 60]

def wing (r t h : ℝ) (A B : ℂ) (b D k : ℝ) :=
  cell t h (B*(b:ℂ)) (A*(r:ℂ)) (B^2*(b:ℂ)) (A^2*(r:ℂ))
    0 (-1) (-((B^2-1)*(b:ℂ))) (-(k:ℂ)*A^2*(D:ℂ))

theorem wing_bound (r t h : ℝ) (A B : ℂ) (b D k : ℝ)
    (ar : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (ai : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (br : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (bi : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (hb : b ∈ Set.Icc 7.908657 7.908658)
    (hd : D ∈ Set.Icc 8.63477 8.63478)
    (hr : r ∈ Set.Icc 15.130465 15.130467)
    (ht : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (hh : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (hk : k ∈ Set.Icc 0 4) :
    wingBox (wing r t h A B b D k) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,wingBox,wing,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 60]


theorem wing_scale (r t h : ℝ) (A B : ℂ) (b D k : ℝ) :
    wave r t h A B b D 0 k = (k:ℂ)*wing r t h A B b D k := by
  simp [wave,wing,cell]
  ring

private theorem inside (v u : ℂ) (p : wingBox v) (q : innerBox u) :
    0.48 ≤ (star v * u).im := by
  unfold wingBox at p
  unfold innerBox at q
  simp [Complex.mul_im]
  dyadic_interval [prec := 30]

private theorem outside (v u : ℂ) (p : wingBox v) (q : wingBox u)
    (w : ℝ) (hw : w ∈ Set.Icc 0 4) :
    -0.014 ≤ (star v * ((w:ℂ)*u)).im := by
  unfold wingBox at p q
  simp [Complex.mul_im,Complex.mul_re]
  dyadic_interval [prec := 30]

theorem link_bound (v u : ℂ) (w : ℝ) (hw : w ∈ Set.Icc 0 4)
    (p : wingBox v) (q : wingBox u) (x : ℂ) (h : innerBox x) (m : Prop) [Decidable m] :
    0.48*(if m then 1 else 0)-0.014 ≤
      (star v * (if m then x else (w:ℂ)*u)).im := by
  split
  · linarith only [inside v x p h]
  · simpa using outside v u p q w hw

end LeanNewton.Weak
end
