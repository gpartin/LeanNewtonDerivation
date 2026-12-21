import Companion.SplitRate
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
attribute [local irreducible] dc
set_option maxHeartbeats 170000
private theorem scaled (r t h : ℝ) (A B : ℂ) (b D : ℝ) (E : ℂ) (p q k : ℝ) :
    resp r t h A B b D E p q 0 k 1 0 = (k:ℂ)*wingRate r t h A B b D E p q k := by
  have target := (scale_dc t h k (B*b) (A*r) (B^2*b) (A^2*r) (-((B^2-1)*b))
      (-(k:ℂ)*(A^2*D)) (E*b+B*p) (-A) (2*B*E*b+B^2*p) (-(A^2)))
  simp only [resp,wingRate,Complex.ofReal_zero,Complex.ofReal_one,Complex.ofReal_neg,
    mul_zero,zero_mul,sub_zero,mul_one,one_mul,add_zero,zero_sub,mul_neg,neg_mul] at target ⊢
  exact target

theorem wing_change (k : ℝ) : changeAt 0 k 1 0 = (k:ℂ)*wingA k :=
  scaled χref (1/361) (3/19^8) LeanMetric.alpha carrier (Real.sqrt bath) offset
    slopeB slopeb slopeD k

end LeanNewton.Weak
end
