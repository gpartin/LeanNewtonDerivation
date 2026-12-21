import Companion.SplitRate
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def Box (z : ℂ) (a b c d : ℝ) := z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d

theorem hub (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465 15.130467)
    (h1 : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (h2 : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (h3 : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (h4 : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (h5 : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (h6 : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (h7 : b ∈ Set.Icc 7.908657 7.908658)
    (h8 : D ∈ Set.Icc 8.63477 8.63478)
    (h9 : E.re ∈ Set.Icc 0.0306507 0.0306508)
    (h10 : E.im ∈ Set.Icc (-0.0227673) (-0.0227671))
    (h11 : p ∈ Set.Icc 0.514061 0.514063)
    (h12 : q ∈ Set.Icc 1.448 1.449) :
    Box (resp r t h A B b D E p q 1 1 1 25) 0.94 1.01 (-0.39) (-0.32) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,Box,resp,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 56]

theorem rim (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q k : ℝ)
    (h0 : r ∈ Set.Icc 15.130465 15.130467)
    (h1 : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (h2 : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (h3 : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (h4 : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (h5 : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (h6 : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (h7 : b ∈ Set.Icc 7.908657 7.908658)
    (h8 : D ∈ Set.Icc 8.63477 8.63478)
    (h9 : E.re ∈ Set.Icc 0.0306507 0.0306508)
    (h10 : E.im ∈ Set.Icc (-0.0227673) (-0.0227671))
    (h11 : p ∈ Set.Icc 0.514061 0.514063)
    (_h12 : q ∈ Set.Icc 1.448 1.449)
    (hk : k ∈ Set.Icc 0 4) :
    Box (wingRate r t h A B b D E p q k) 0.0028 0.0035 0.0038 0.0047 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,Box,wingRate,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 56]

theorem bond (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q k : ℝ)
    (h0 : r ∈ Set.Icc 15.130465 15.130467)
    (h1 : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (h2 : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (h3 : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (h4 : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (h5 : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (h6 : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (h7 : b ∈ Set.Icc 7.908657 7.908658)
    (h8 : D ∈ Set.Icc 8.63477 8.63478)
    (h9 : E.re ∈ Set.Icc 0.0306507 0.0306508)
    (h10 : E.im ∈ Set.Icc (-0.0227673) (-0.0227671))
    (h11 : p ∈ Set.Icc 0.514061 0.514063)
    (h12 : q ∈ Set.Icc 1.448 1.449)
    (hk : k ∈ Set.Icc 0 4) :
    Box (resp r t h A B b D E p q 0 k 0 1) 0.0014 0.0022 (-0.0029) (-0.0020) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,Box,resp,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 56]


end LeanNewton.Weak
end
