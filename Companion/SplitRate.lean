import Companion.Differential
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def slopeR := H*LightDeflection.Matter.g/χref
def slopeB : ℂ := ⟨slopeR,-LightDeflection.Matter.C*slopeR/S⟩
def slopeP := 2*χref*Stage2.slope
def slopeb := slopeP/(2*Real.sqrt bath)
def slopeD := ((slopeP*S+bath*slopeB.im)*(χref*LeanMetric.alpha.im) -
  bath*S*(-1*LeanMetric.alpha.im))/(χref*LeanMetric.alpha.im)^2

def changeAt := resp χref (1/361) (3/19^8) LeanMetric.alpha carrier
  (Real.sqrt bath) offset slopeB slopeb slopeD

private theorem split_dc (t h u d : ℝ) (x y p c f l X Y P R F L : ℂ) (a b : ℝ) :
    dc t h u d x y p c f l (a*X) (a*Y) (a*P) (a*R) (b*F) (b*L) =
    (a:ℂ)*dc t h u d x y p c f l X Y P R 0 0 +
    (b:ℂ)*dc t h u d x y p c f l 0 0 0 0 F L := by
  have sc (q v : ℂ) : ns q (a*v) = a*ns q v := by simp [ns]; ring
  have sz (q : ℂ) : ns q 0 = 0 := by simp [ns]
  simp only [dc,sc,sz,star_mul',show star (a:ℂ) = (a:ℂ) by simp,star_zero,mul_zero,zero_mul,
    add_zero,zero_add,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero]
  generalize (Complex.normSq c - 361)^4 = w4
  generalize (Complex.normSq c - 361)^5 = w5
  ring

theorem change_split (u k a b : ℝ) :
    changeAt u k a b = (a:ℂ)*changeAt u k 1 0 + (b:ℂ)*changeAt u k 0 1 := by
  unfold changeAt resp
  dsimp only
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul]
  apply split_dc

def wingRate (r t h : ℝ) (A B : ℂ) (b D : ℝ) (B' : ℂ) (b' _D' k : ℝ) :=
  dc t h 0 (-1) (B*b) (A*r) (B^2*b) (A^2*r) (-((B^2-1)*b)) (-(k:ℂ)*(A^2*D))
    (B'*b+B*b') (-A) (2*B*B'*b+B^2*b') (-(A^2)) 0 0

theorem scale_dc (t h k : ℝ) (x y p c f l X Y P R : ℂ) :
    dc t h 0 (-k) x y p c ((k:ℂ)*f) l X Y P R 0 0 =
    (k:ℂ)*dc t h 0 (-1) x y p c f l X Y P R 0 0 := by
  simp only [dc,Complex.ofReal_neg,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,
    add_zero,sub_zero,zero_sub]
  ring

def wingA := wingRate χref (1/361) (3/19^8) LeanMetric.alpha carrier
  (Real.sqrt bath) offset slopeB slopeb slopeD

end LeanNewton.Weak
end
