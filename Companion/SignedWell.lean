import Companion.OddLinear
import Companion.SignedInputs
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def J.sq (a : J) := a.bar.times a
def normJ (a : Jet) : Jet := ⟨↑(Complex.normSq a.val),↑(ns a.val a.slope)⟩
def powJ (a : Jet) : Jet := ⟨a.val^5,5*a.val^4*a.slope⟩
def J.fifth (a : J) := let d := a.times a; (d.times d).times a
def J.well (a b : J) := a.sq.plus (((b.sq.sub (baseJ (lit 361))).fifth).scale (realC wellI))
def J.den (a b : J) := b.sq.plus a.sq
variable {u v : J} {n : ℕ} {a b x y : Jet}

theorem J.ok.sq (p : u.ok n a b) : u.sq.ok n (normJ a) (normJ b) := by
  have e (z : Jet) : normJ z = z.bar.times z := by
    unfold normJ Jet.times Jet.bar
    apply congrArg₂ Jet.mk <;> apply Complex.ext <;>
      simp [ns,Complex.normSq_apply,Complex.mul_im,Complex.mul_re] <;> ring
  rw [e,e]
  exact p.bar.times p

theorem J.ok.fifth (p : u.ok n a b) : u.fifth.ok n (powJ a) (powJ b) := by
  have e (z : Jet) : powJ z = ((z.times z).times (z.times z)).times z := by
    simp only [powJ,Jet.times]
    congr 1 <;> ring
  rw [e,e]
  exact ((p.times p).times (p.times p)).times p

theorem J.ok.den (p : u.ok n a b) (q : v.ok n x y) :
    (u.den v).ok n (Jet.densityPair a x) (Jet.densityPair b y) := by
  simpa only [J.den,normJ,Jet.plus,Jet.densityPair,Complex.ofReal_add] using q.sq.plus p.sq

theorem J.ok.well (p : u.ok n a b) (q : v.ok n x y) :
    (u.well v).ok n (Jet.well a x) (Jet.well b y) := by
  have h : (lit 361).ok 361 := by simpa using lit_ok 361
  have e (j k : Jet) : Jet.well j k =
      (normJ j).plus ((powJ ((normJ k).sub (baseJet 361))).scale ↑(3/19^8:ℝ)) := by
    simp only [Jet.well,Jet.plus,normJ,Jet.scale,powJ,baseJet,Jet.sub,sub_zero]
    push_cast
    congr 1 <;> ring
  rw [e,e]
  exact p.sq.plus ((q.sq.sub (base_ok h)).fifth.scale (real_ok wellI_ok))

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
