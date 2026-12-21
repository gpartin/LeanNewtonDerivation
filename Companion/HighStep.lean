import Companion.TopField
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

namespace Drift

def high (v : Q) : Q := scaledStep 0 v v

theorem next_top {X Y : ℝ → Q} {U V : Q} {b d p c : ℕ}
    (old : Leading X b d U) (now : Leading Y p c V)
    (hb : b ≤ p) (hd : d ≤ c) (lt : p < c) :
    Leading (fun a => advance (1/19) (X a) (Y a)) (c+c+p) (11*c) (high V) := by
  have l (i) := lap_top (F:=fun a => W (Y a)) now.area i
  have r (i) := lap_top (F:=fun a => (Y a).chi) now.chi i
  constructor
  · intro i k
    have localP := ((now.chi i).mass.add ((now.psi i).mass.raise
      (show p+p < c+c by omega))).mul (now.psi i k)
    have bond := (now.chi i).twist (l i) k
    rw [← Nat.add_assoc] at bond
    have main := ((localP.scale (-1)).add (bond.scale (-2/361))).scale ((1/19:ℂ)^2)
    have first := ((now.psi i k).scale 2).raise (show p < c+c+p by omega)
    have prev := (old.psi i k).raise (show b < c+c+p by omega)
    simpa only [advance,advanceRow,kickP,c3Add,c3ScaleReal,high,scaledStep,pRow,
      Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat,zero_pow (by decide : (2:ℕ) ≠ 0),Complex.ofReal_zero,
      zero_mul,add_zero,zero_sub,sub_zero,zero_add,neg_mul,one_mul,neg_div,← sub_eq_add_neg,
      show (1/19:ℂ)^2 = 1/361 by norm_num] using (first.sub prev).add main
  · intro i k
    have pot := (((now.chi i).mass.sub ((Top.const 361).raise (show 0 < c+c by omega))).pow 5).scale
      (3/(19:ℂ)^8)
    have m := (((now.psi i).mass.raise (show p+p < (c+c)*5 by omega)).add pot).mul (now.chi i k)
    rw [show (c+c)*5+c = 11*c by omega] at m
    have bond := ((now.psi i).twist (l i) k).raise (show p+(c+p) < 11*c by omega)
    have spring := (r i k).raise (show c < 11*c by omega)
    have main := ((m.scale (-1)).add ((bond.scale (2/361)).add (spring.scale (-2)))).scale
      ((1/19:ℂ)^2)
    have first := ((now.chi i k).scale 2).raise (show c < 11*c by omega)
    have prev := (old.chi i k).raise (show d < 11*c by omega)
    simpa only [advance,advanceRow,kickC,c3Add,c3ScaleReal,high,scaledStep,cRow,
      Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_mul,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (10:ℕ) ≠ 0),
      Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,zero_add,add_zero,neg_mul,one_mul,
      show (1/19:ℂ)^2 = 1/361 by norm_num,div_mul_eq_mul_div] using (first.sub prev).add main



end Drift
end LeanNewton.Weak
end
