import Companion.FoldSupport
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

open private alpha_re root_interval from Companion.Calibration

theorem inputs :
    χref ∈ Set.Icc 15.130465999999 15.130466000001 ∧
    (1/361:ℝ) ∈ Set.Icc 0.002770083102493074 0.002770083102493076 ∧
    (3/19^8:ℝ) ∈ Set.Icc 0.00000000017664137923 0.00000000017664137925 ∧
    LeanMetric.alpha.re ∈ Set.Icc 0.92320012915448 0.92320012915451 ∧
    LeanMetric.alpha.im ∈ Set.Icc 0.38431955652701 0.38431955652704 ∧
    carrier.re ∈ Set.Icc 0.59629104053197 0.596291040532 ∧
    carrier.im ∈ Set.Icc 0.80276833207424 0.80276833207427 ∧
    b0 ∈ Set.Icc 7.90865774697285 7.90865774697288 ∧
    offset ∈ Set.Icc 8.6347746218 8.6347746221 ∧
    slopeB.re ∈ Set.Icc 0.03065076307028 0.03065076307049 ∧
    slopeB.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435) ∧
    slopeb ∈ Set.Icc 0.514062014270 0.514062014273 ∧
    slopeD ∈ Set.Icc 1.4483175627 1.4483175630 := by
  have a : LeanMetric.alpha.im ∈ Set.Icc 0.38431955652701 0.38431955652704 := by
    have h := LeanMetric.norm_unit LeanMetric.reference_rotors.1
    rw [Complex.normSq_apply,alpha_re] at h
    have e : LeanMetric.alpha.im^2 = 1-(1-(1/19)^2*K/2)^2 := by nlinarith
    rw [← Real.sqrt_sq LeanMetric.reference_rotors.2.2.2.1.le,e]
    apply root_interval <;> norm_num [K,bath,Stage2.slope,w]
  have b : S ∈ Set.Icc 0.80276833207424 0.80276833207427 := by
    apply root_interval <;> norm_num [U,H,M,bath,Stage2.slope,w]
  have c : b0 ∈ Set.Icc 7.90865774697285 7.90865774697288 := by
    apply root_interval <;> norm_num [bath,Stage2.slope,w]
  have d : LightDeflection.Matter.C ∈ Set.Icc 0.59629104053197 0.596291040532 := by
    norm_num [Set.mem_Icc,LightDeflection.Matter.C,H,M,bath,Stage2.slope,w]
  have f : slopeR ∈ Set.Icc 0.03065076307028 0.03065076307049 := by
    norm_num [slopeR,H,LightDeflection.Matter.g,Stage2.slope,Set.mem_Icc]
  have g : bath ∈ Set.Icc 62.5468673587538 62.546867358754 := by
    norm_num [bath,Stage2.slope,w,Set.mem_Icc]
  have p : slopeP ∈ Set.Icc 8.1310810631848 8.131081063185 := by
    norm_num [slopeP,Stage2.slope,Set.mem_Icc]
  have ap : 0 < χref * LeanMetric.alpha.im := by linarith [a.1]
  have bp : 0 < S := by linarith [b.1]
  have cp : 0 < 2*b0 := by linarith [c.1]
  have i : slopeB.im ∈ Set.Icc (-0.0227671853438) (-0.0227671853435) := by
    change -LightDeflection.Matter.C*slopeR/S ∈ _
    rw [Set.mem_Icc,le_div_iff₀ bp,div_le_iff₀ bp]
    dyadic_interval [prec := 84]
  refine ⟨by norm_num [Set.mem_Icc],by norm_num [Set.mem_Icc],by norm_num [Set.mem_Icc],
    ?_,a,d,b,c,?_,f,i,?_,?_⟩
  · rw [alpha_re]; norm_num [Set.mem_Icc,K,bath,Stage2.slope,w]
  · rw [offset,Set.mem_Icc,le_div_iff₀ ap,div_le_iff₀ ap]
    have tr : χref ∈ Set.Icc 15.13046599999999 15.13046600000001 := by norm_num [Set.mem_Icc]
    generalize χref = rr at tr ⊢
    dyadic_interval [prec := 84]
  · change slopeP/(2*b0) ∈ _
    rw [Set.mem_Icc,le_div_iff₀ cp,div_le_iff₀ cp]
    dyadic_interval [prec := 84]
  · rw [slopeD,Set.mem_Icc,le_div_iff₀ (sq_pos_of_pos ap),div_le_iff₀ (sq_pos_of_pos ap)]
    have tr : χref ∈ Set.Icc 15.13046599999999 15.13046600000001 := by norm_num [Set.mem_Icc]
    generalize χref = rr at tr ⊢
    dyadic_interval [prec := 84]

end Drift.Certificate
end LeanNewton.Weak
end
