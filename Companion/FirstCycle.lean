import Companion.CycleLaw
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles

/-- Exact material current on every layer. The scale uses conserved
excess charge and the factor eight in the reflection identity. -/
theorem live_step (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (i : ℕ) :
    crossTerm n a s i = 152 * After.load n s * (track n a s (i+1) - track n a s i) := by
  simpa only [signalSum,Finset.sum_range_one,Nat.add_zero] using window n a h u i 1

variable {x J : ℕ → ℝ} {L : ℝ}

/-- Data already proved for the weak release. No assumed period. -/
def Early (x : ℕ → ℝ) : Prop :=
  x 3 < x 0 ∧ x 0 - x 3 < 0.8 * (x 2 - x 0) ∧
    2 * (x 2 - x 0) < x 4 - x 0

theorem first_turn (t : Trace x J L) (e : Early x) : Turn x 2 :=
  ⟨by decide,t.rest.trans_lt t.start,e.1.trans t.start⟩

theorem first_repayment (t : Trace x J L) (e : Early x) :
    0 < debt J 3 ∧ 1.5 * debt J 3 < J 3 ∧ debt J 4 = 0 := by
  have z : debt J 2 = 0 := by
    have a : debt J 1 = 0 := by
      rw [debt,debt,t.step,Nat.zero_add,t.rest,sub_self,mul_zero,sub_self,max_self]
    have b : 0 < J 1 := by rw [t.step]; exact mul_pos t.pos (sub_pos.mpr (t.rest.trans_lt t.start))
    rw [debt,a,max_eq_left (sub_nonpos.mpr b.le)]
  have neg : J 2 < 0 := by
    rw [t.step]; exact mul_neg_of_pos_of_neg t.pos (sub_neg.mpr (e.1.trans t.start))
  have d : debt J 3 = -J 2 := by rw [debt,z,zero_sub,max_eq_right (neg_nonneg.mpr neg.le)]
  have pos := d.trans_gt (neg_pos.mpr neg)
  have b : 1.5 * debt J 3 < J 3 := by
    rw [d,t.step,t.step]
    have cut : 1.5 * (x 2 - x 3) < x 4 - x 3 := by linarith only [e.2.1,e.2.2,t.start]
    linarith only [mul_lt_mul_of_pos_left cut t.pos]
  exact ⟨pos,b,by rw [debt,max_eq_left (sub_nonpos.mpr (by linarith only [b,pos]))]⟩

/-- Until the first later maximum the upswing cannot lose ground. -/
theorem climb (t : Trace x J L) (e : Early x) (k : ℕ) (hk : 4 ≤ k)
    (none : ∀ i, 2 < i → i < k → ¬ Turn x i) :
    x 4 ≤ x k ∧ x (k-1) < x k := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨le_rfl,show x 3 < x 4 by linarith only [e.1,e.2.2,t.start]⟩
  | succ k hk ih =>
    obtain ⟨a,b⟩ := ih (fun i hi lt => none i hi (by omega))
    have rise : x k < x (k+1) :=
      lt_of_le_of_ne (le_of_not_gt (fun drop =>
        none k (by omega) (by omega) ⟨by omega,b,drop⟩)) (t.unique _ _ (by omega) (by omega)).symm
    exact ⟨a.trans rise.le,by simpa only [Nat.add_sub_cancel] using rise⟩

theorem next_turn (t : Trace x J L) (e : Early x) :
    (∀ i, 3 ≤ i → x i < x (i+1)) ∨
      ∃ r, Consecutive x 2 r ∧ 2 * (x 2 - x 0) < x r - x 0 := by
  classical
  by_cases more : ∃ r, 2 < r ∧ Turn x r
  · obtain ⟨lo,p⟩ := Nat.find_spec more
    have upper : 4 ≤ Nat.find more := by
      by_contra! small
      have eq : Nat.find more = 3 := by omega
      rw [eq] at p
      exact (e.1.trans t.start).not_ge p.2.1.le
    have none (i) (b : 2 < i) (c : i < Nat.find more) (v : Turn x i) :=
      Nat.find_min more c ⟨b,v⟩
    exact Or.inr ⟨_,⟨first_turn t e,p,lo,none⟩,e.2.2.trans_le
      (sub_le_sub (climb t e _ upper none).1 le_rfl)⟩
  left
  intro i hi
  simpa only [Nat.add_sub_cancel] using (climb t e (i+1) (by omega)
    (fun j hj _ w => more ⟨j,hj,w⟩)).2

end Cycles
end LeanNewton.Weak.Drift
end
