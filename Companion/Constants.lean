import Companion.Rates
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

open private alpha_re alpha_im root_interval from Companion.Calibration

theorem core_vals (r t h : ℝ) (A B : ℂ) (b D : ℝ)
    (h0 : r ∈ Set.Icc 15.130465 15.130467)
    (h1 : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (h2 : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (h3 : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (h4 : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (h5 : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (h6 : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (h7 : b ∈ Set.Icc 7.908657 7.908658)
    (h8 : D ∈ Set.Icc 8.63477 8.63478) :
    Box (wave r t h A B b D 1 1) (-3.8) (-3.4) (-8.6) (-8.1) := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,Box,wave,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 56]

theorem wing_vals (r t h : ℝ) (A B : ℂ) (b D : ℝ) (k : ℝ)
    (h0 : r ∈ Set.Icc 15.130465 15.130467)
    (h1 : t ∈ Set.Icc 0.0027700831 0.0027700832)
    (h2 : h ∈ Set.Icc 0.00000000017664 0.00000000017666)
    (h3 : A.re ∈ Set.Icc 0.9232001 0.9232002)
    (h4 : A.im ∈ Set.Icc 0.3843195 0.3843196)
    (h5 : B.re ∈ Set.Icc 0.5962910 0.5962911)
    (h6 : B.im ∈ Set.Icc 0.8027683 0.8027684)
    (h7 : b ∈ Set.Icc 7.908657 7.908658)
    (h8 : D ∈ Set.Icc 8.63477 8.63478)
    (hk : k ∈ Set.Icc 0 4) :
    Box (wing r t h A B b D k) (-0.1) (-0.09) 0.02 0.025 := by
  simp [-Complex.ofReal_pow,-Complex.ofReal_mul,-Complex.ofReal_add,-Complex.ofReal_sub,Box,wing,cell,Complex.normSq_apply,pow_two,Complex.mul_re,Complex.mul_im]
  dyadic_interval [prec := 56]


private theorem d_bound (d c g y f r : ℝ)
    (hd : d ∈ Set.Icc 8.1310810 8.1310811)
    (hc : c ∈ Set.Icc 0.8027683 0.8027684)
    (hg : g ∈ Set.Icc 62.546867 62.546868)
    (hy : y ∈ Set.Icc (-0.0227673) (-0.0227671))
    (hf : f ∈ Set.Icc 0.3843195 0.3843196)
    (hr : r ∈ Set.Icc 15.130465 15.130467) :
    ((d*c+g*y)*(r*f)-g*c*(-1*f))/(r*f)^2 ∈ Set.Icc 1.448 1.449 := by
  have u : 0 < f := by linarith [hf.1]
  have v : 0 < r := by linarith [hr.1]
  have x : 0 < (r*f)^2 := by positivity
  rw [Set.mem_Icc,le_div_iff₀ x,div_le_iff₀ x]
  dyadic_interval [prec := 60]

private theorem more (a b c d e f g : ℝ)
    (ha : a ∈ Set.Icc 0.5962910 0.5962911)
    (hb : b ∈ Set.Icc 0.0306507 0.0306508)
    (hc : c ∈ Set.Icc 0.8027683 0.8027684)
    (hd : d ∈ Set.Icc 8.1310810 8.1310811)
    (he : e ∈ Set.Icc 7.908657 7.908658)
    (hf : f ∈ Set.Icc 0.3843195 0.3843196)
    (hg : g ∈ Set.Icc 62.546867 62.546868) :
    -a*b/c ∈ Set.Icc (-0.0227673) (-0.0227671) ∧
    d/(2*e) ∈ Set.Icc 0.514061 0.514063 ∧
    ((d*c+g*(-a*b/c))*(χref*f)-g*c*(-1*f))/(χref*f)^2 ∈ Set.Icc 1.448 1.449 := by
  have cp : 0 < c := by linarith [hc.1]
  have ep : 0 < 2*e := by linarith [he.1]
  have ei : -a*b/c ∈ Set.Icc (-0.0227673) (-0.0227671) := by
    rw [Set.mem_Icc,le_div_iff₀ cp,div_le_iff₀ cp]
    dyadic_interval [prec := 60]
  refine ⟨ei,?_,?_⟩
  · rw [Set.mem_Icc,le_div_iff₀ ep,div_le_iff₀ ep]
    dyadic_interval [prec := 60]
  · exact d_bound _ _ _ _ _ _ hd hc hg ei hf (by norm_num [Set.mem_Icc])

theorem constants (k : ℝ) (hk : k ∈ Set.Icc 0 4) :
    Box (inner 1) (-3.8) (-3.4) (-8.6) (-8.1) ∧
    Box (outerUnit k) (-0.1) (-0.09) 0.02 0.025 ∧
    Box (changeAt 1 1 1 25) 0.94 1.01 (-0.39) (-0.32) ∧
    Box (wingA k) 0.0028 0.0035 0.0038 0.0047 ∧
    Box (changeAt 0 k 0 1) 0.0014 0.0022 (-0.0029) (-0.0020) := by
  have ar : LeanMetric.alpha.re ∈ Set.Icc 0.9232001 0.9232002 := by
    rw [alpha_re]; norm_num [Set.mem_Icc,K,bath,Stage2.slope,w]
  have br : carrier.re ∈ Set.Icc 0.5962910 0.5962911 := by
    norm_num [Set.mem_Icc,carrier,LightDeflection.Matter.C,H,M,bath,Stage2.slope,w]
  have bi : S ∈ Set.Icc 0.8027683 0.8027684 := by
    apply root_interval <;> norm_num [U,H,M,bath,Stage2.slope,w]
  have hb : Real.sqrt bath ∈ Set.Icc 7.908657 7.908658 := by
    apply root_interval <;> norm_num [bath,Stage2.slope,w]
  have hd : offset ∈ Set.Icc 8.63477 8.63478 := by
    have ha := alpha_im
    have hp := LeanMetric.reference_rotors.2.2.2.1
    have pos : 0 < χref*LeanMetric.alpha.im := by positivity
    have bp : 0 < bath := background_interior.1
    unfold offset
    rw [Set.mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha.2 (by norm_num : 0 ≤ χref)) (by norm_num))
        (le_trans (by norm_num [bath,Stage2.slope,w]) (mul_le_mul_of_nonneg_left bi.1 bp.le))
    · exact le_trans (mul_le_mul_of_nonneg_left bi.2 bp.le)
        (le_trans (by norm_num [bath,Stage2.slope,w]) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ha.1 (by norm_num : 0 ≤ χref)) (by norm_num)))
  have r : χref ∈ Set.Icc 15.130465 15.130467 := by norm_num [Set.mem_Icc]
  have t : (1/361:ℝ) ∈ Set.Icc 0.0027700831 0.0027700832 := by norm_num [Set.mem_Icc]
  have m : (3/19^8:ℝ) ∈ Set.Icc 0.00000000017664 0.00000000017666 := by norm_num [Set.mem_Icc]


  have er : slopeB.re ∈ Set.Icc 0.0306507 0.0306508 := by
    norm_num [slopeB,slopeR,H,LightDeflection.Matter.g,Stage2.slope,Set.mem_Icc]
  have a : slopeP ∈ Set.Icc 8.1310810 8.1310811 := by norm_num [slopeP,Stage2.slope,Set.mem_Icc]
  have z : bath ∈ Set.Icc 62.546867 62.546868 := by norm_num [bath,w,Stage2.slope,Set.mem_Icc]
  obtain ⟨ei,p,q⟩ := more _ _ _ _ _ _ _ br er bi a hb alpha_im z
  exact ⟨core_vals _ _ _ _ _ _ _ r t m ar alpha_im br bi hb hd,
    wing_vals _ _ _ _ _ _ _ k r t m ar alpha_im br bi hb hd hk,
    hub _ _ _ _ _ _ _ _ _ _ r t m ar alpha_im br bi hb hd er ei p q,
    rim _ _ _ _ _ _ _ _ _ _ k r t m ar alpha_im br bi hb hd er ei p q hk,
    bond _ _ _ _ _ _ _ _ _ _ k r t m ar alpha_im br bi hb hd er ei p q hk⟩

end LeanNewton.Weak
end
