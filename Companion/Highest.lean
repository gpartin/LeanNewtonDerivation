import Companion.Cumulative
import Companion.LinkTurn
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

namespace Drift

open Polynomial

/-- Polynomial in the real launch amplitude, with a specified coefficient
at an upper degree bound. Lower terms are retained in the witness. -/
def Top (f : ℝ → ℂ) (d : ℕ) (z : ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ d ∧ p.coeff d = z ∧ ∀ a : ℝ, p.eval (a:ℂ) = f a

namespace Top
variable {f g : ℝ → ℂ} {d e : ℕ} {z w : ℂ}

theorem const (z : ℂ) : Top (fun _ => z) 0 z :=
  ⟨Polynomial.C z,by simp,by simp,by simp⟩
theorem var : Top (fun a => (a:ℂ)) 1 1 := ⟨X,by simp,by simp,by simp⟩

theorem zero (d : ℕ) : Top (fun _ => 0) d 0 := ⟨0,by simp,by simp,by simp⟩

theorem raise (h : Top f d z) (l : d < e) : Top f e 0 := by
  obtain ⟨p,u,_,v⟩ := h
  exact ⟨p,u.trans l.le,coeff_eq_zero_of_natDegree_lt (u.trans_lt l),v⟩

theorem add (h : Top f d z) (k : Top g d w) : Top (fun a => f a + g a) d (z+w) := by
  obtain ⟨p,u,r,v⟩ := h
  obtain ⟨q,t,s,y⟩ := k
  exact ⟨p+q,natDegree_add_le _ _ |>.trans (max_le u t),by rw [coeff_add,r,s],
    fun a => by rw [eval_add,v,y]⟩

theorem sub (h : Top f d z) (k : Top g d w) : Top (fun a => f a - g a) d (z-w) := by
  obtain ⟨p,u,r,v⟩ := h
  obtain ⟨q,t,s,y⟩ := k
  exact ⟨p-q,natDegree_sub_le _ _ |>.trans (max_le u t),by rw [coeff_sub,r,s],
    fun a => by rw [eval_sub,v,y]⟩

theorem mul (h : Top f d z) (k : Top g e w) : Top (fun a => f a * g a) (d+e) (z*w) := by
  obtain ⟨p,u,r,v⟩ := h
  obtain ⟨q,t,s,y⟩ := k
  exact ⟨p*q,(natDegree_mul_le).trans (Nat.add_le_add u t),
    by rw [coeff_mul_add_eq_of_natDegree_le u t,r,s],fun a => by rw [eval_mul,v,y]⟩

theorem scale (h : Top f d z) (r : ℂ) : Top (fun a => r*f a) d (r*z) := by
  simpa only [zero_add] using (const r).mul h

theorem pow (h : Top f d z) (m : ℕ) : Top (fun a => f a ^ m) (d*m) (z^m) := by
  induction m with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul h

theorem conj (h : Top f d z) : Top (fun a => star (f a)) d (star z) := by
  obtain ⟨p,u,r,v⟩ := h
  refine ⟨p.map (starRingEnd ℂ),natDegree_map_le.trans u,by rw [coeff_map,r]; rfl,?_⟩
  intro a
  simpa only [Complex.conj_ofReal,v,Complex.star_def] using
    eval_map_apply (p:=p) (starRingEnd ℂ) (a:ℂ)

theorem im (h : Top f d z) : Top (fun a => ((f a).im:ℂ)) d (z.im:ℂ) := by
  have m (x : ℂ) : (-Complex.I/2)*(x-star x) = (x.im:ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  simpa only [m] using (h.sub h.conj).scale (-Complex.I/2)

theorem sum {ι : Type} (s : Finset ι) {F : ℝ → ι → ℂ} {Z : ι → ℂ}
    (h : ∀ i, Top (fun a => F a i) d (Z i)) :
    Top (fun a => ∑ i ∈ s, F a i) d (∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero d
  | @insert a s n ih => simpa only [Finset.sum_insert n] using (h a).add ih

theorem roots (h : Top f d z) (hz : z ≠ 0) : {a | f a = 0}.Finite := by
  obtain ⟨p,_,r,v⟩ := h
  have hp : p ≠ 0 := by intro e; simp [e,hz.symm] at r
  apply ((finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn).subset
  intro a ha
  change p.eval (a:ℂ) = 0
  rw [v]; exact ha

end Top

end Drift
end LeanNewton.Weak
end
