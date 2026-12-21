import Companion.FoldInputs
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate
set_option maxHeartbeats 3400000

private theorem i0 (r t h : ℝ) (A B : ℂ) (b D : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221) :
    Box (wave r t h A B b D 1 1) (-3.6214714890000) (-3.6214710890000) (-8.3316673910000) (-8.3316669910000) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wave,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i1 (r t h : ℝ) (A B : ℂ) (b D : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221) :
    Box (wing r t h A B b D 1) (-0.0962885974700) (-0.0962885954700) 0.0222101421300 0.0222101441300 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wing,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i2 (r t h : ℝ) (A B : ℂ) (b D : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221) :
    Box (wing r t h A B b D 2) (-0.0964018257600) (-0.0964018237600) 0.0222942473600 0.0222942493600 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wing,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i3 (r t h : ℝ) (A B : ℂ) (b D : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221) :
    Box (wing r t h A B b D 4) (-0.0966282823400) (-0.0966282803400) 0.0224624578200 0.0224624598200 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wing,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i4 (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221)
    (h9 : E.re ∈ Set.Icc 0.03065076307028 0.03065076307049)
    (h10 : E.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435))
    (h11 : p ∈ Set.Icc 0.514062014270 0.514062014273)
    (h12 : q ∈ Set.Icc 1.4483175627 1.4483175630) :
    Box (resp r t h A B b D E p q 1 1 1 25) 0.9750290086600 0.9750294086600 (-0.3512469121500) (-0.3512465121500) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,resp,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i5 (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221)
    (h9 : E.re ∈ Set.Icc 0.03065076307028 0.03065076307049)
    (h10 : E.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435))
    (h11 : p ∈ Set.Icc 0.514062014270 0.514062014273)
    (_h12 : q ∈ Set.Icc 1.4483175627 1.4483175630) :
    Box (wingRate r t h A B b D E p q 1) 0.0030995786466 0.0030995788466 0.0042423860854 0.0042423862853 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wingRate,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i6 (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221)
    (h9 : E.re ∈ Set.Icc 0.03065076307028 0.03065076307049)
    (h10 : E.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435))
    (h11 : p ∈ Set.Icc 0.514062014270 0.514062014273)
    (_h12 : q ∈ Set.Icc 1.4483175627 1.4483175630) :
    Box (wingRate r t h A B b D E p q 2) 0.0031070621100 0.0031070623100 0.0042368274180 0.0042368276180 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,wingRate,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i7 (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221)
    (h9 : E.re ∈ Set.Icc 0.03065076307028 0.03065076307049)
    (h10 : E.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435))
    (h11 : p ∈ Set.Icc 0.514062014270 0.514062014273)
    (h12 : q ∈ Set.Icc 1.4483175627 1.4483175630) :
    Box (resp r t h A B b D E p q 0 1 0 1) 0.0017556664023 0.0017556666023 (-0.0023862427075) (-0.0023862425075) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,resp,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

private theorem i8 (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q : ℝ)
    (h0 : r ∈ Set.Icc 15.130465999999 15.130466000001)
    (h1 : t ∈ Set.Icc 0.002770083102493074 0.002770083102493076)
    (h2 : h ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925)
    (h3 : A.re ∈ Set.Icc 0.92320012915448 0.92320012915451)
    (h4 : A.im ∈ Set.Icc 0.38431955652701 0.38431955652704)
    (h5 : B.re ∈ Set.Icc 0.59629104053197 0.596291040532)
    (h6 : B.im ∈ Set.Icc 0.80276833207424 0.80276833207427)
    (h7 : b ∈ Set.Icc 7.90865774697285 7.90865774697288)
    (h8 : D ∈ Set.Icc 8.6347746218 8.6347746221)
    (h9 : E.re ∈ Set.Icc 0.03065076307028 0.03065076307049)
    (h10 : E.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435))
    (h11 : p ∈ Set.Icc 0.514062014270 0.514062014273)
    (h12 : q ∈ Set.Icc 1.4483175627 1.4483175630) :
    Box (resp r t h A B b D E p q 0 2 0 1) 0.0017755956013 0.0017755958013 (-0.0024077544872) (-0.0024077542872) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,
    Box,resp,dc,ns,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 84]

theorem boxes :
    Box (inner 1) (-3.6214714890000) (-3.6214710890000) (-8.3316673910000) (-8.3316669910000) ∧
    Box (outerUnit 1) (-0.0962885974700) (-0.0962885954700) 0.0222101421300 0.0222101441300 ∧
    Box (outerUnit 2) (-0.0964018257600) (-0.0964018237600) 0.0222942473600 0.0222942493600 ∧
    Box (outerUnit 4) (-0.0966282823400) (-0.0966282803400) 0.0224624578200 0.0224624598200 ∧
    Box (changeAt 1 1 1 25) 0.9750290086600 0.9750294086600 (-0.3512469121500) (-0.3512465121500) ∧
    Box (wingA 1) 0.0030995786466 0.0030995788466 0.0042423860854 0.0042423862853 ∧
    Box (wingA 2) 0.0031070621100 0.0031070623100 0.0042368274180 0.0042368276180 ∧
    Box (changeAt 0 1 0 1) 0.0017556664023 0.0017556666023 (-0.0023862427075) (-0.0023862425075) ∧
    Box (changeAt 0 2 0 1) 0.0017755956013 0.0017755958013 (-0.0024077544872) (-0.0024077542872) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := inputs
  exact ⟨i0 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8,
    i1 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8,
    i2 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8,
    i3 _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8,
    i4 _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
    i5 _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
    i6 _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
    i7 _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12,
    i8 _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12⟩

end Drift.Certificate
end LeanNewton.Weak
end
