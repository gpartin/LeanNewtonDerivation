import Companion.Envelope

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

def carrier : ℂ := ⟨LightDeflection.Matter.C,S⟩
def offset : ℝ := bath*S/(χref*LeanMetric.alpha.im)
def inner (k : ℝ) := wave χref (1/361) (3/19^8) LeanMetric.alpha carrier
  (Real.sqrt bath) offset 1 k
def outerUnit (k : ℝ) := wing χref (1/361) (3/19^8) LeanMetric.alpha carrier
  (Real.sqrt bath) offset k

private theorem root_interval {x l h : ℝ} (_p : 0 ≤ l) (r : l^2 ≤ x) (s : x ≤ h^2)
    (u : 0 ≤ h) : Real.sqrt x ∈ Set.Icc l h := by
  exact ⟨Real.le_sqrt_of_sq_le r,Real.sqrt_le_iff.mpr ⟨u,s⟩⟩

private theorem alpha_re : LeanMetric.alpha.re = 1-(1/19)^2*K/2 := by
  rw [LeanMetric.alpha,Flyby.Modes.base.2.1]; rfl

private theorem alpha_im : LeanMetric.alpha.im ∈ Set.Icc 0.3843195 0.3843196 := by
  have h := LeanMetric.norm_unit LeanMetric.reference_rotors.1
  rw [Complex.normSq_apply,alpha_re] at h
  have e : LeanMetric.alpha.im^2 = 1-(1-(1/19)^2*K/2)^2 := by nlinarith
  have p := LeanMetric.reference_rotors.2.2.2.1
  rw [← Real.sqrt_sq p.le,e]
  apply root_interval <;> norm_num [K,bath,Stage2.slope,w]

theorem calibrated_bounds (k : ℝ) (hk : k ∈ Set.Icc 0 4) :
    innerBox (inner k) ∧ wingBox (outerUnit k) := by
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
  exact ⟨inside_bound _ _ _ _ _ _ _ _ ar alpha_im br bi hb hd r t m hk,
    wing_bound _ _ _ _ _ _ _ _ ar alpha_im br bi hb hd r t m hk⟩

end LeanNewton.Weak
end
