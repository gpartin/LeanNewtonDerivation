import Companion.JointRelease
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles

/-- x increases inward. A peak is a strict turn back outward. -/
def Turn (x : ℕ → ℝ) (p : ℕ) : Prop :=
  2 ≤ p ∧ x (p-1) < x p ∧ x (p+1) < x p

def Consecutive (x : ℕ → ℝ) (p r : ℕ) : Prop :=
  Turn x p ∧ Turn x r ∧ p < r ∧ ∀ i, p < i → i < r → ¬ Turn x i

def Advances (x : ℕ → ℝ) : Prop :=
  ∀ p r, Consecutive x p r → x p < x r

/-- Unrecovered outward current, computed after the fact. This scalar
has no role in the native update. -/
def debt (J : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => max 0 (debt J k - J k)

/-- A partial inward recovery may not be followed by an immediate reversal. -/
def Continues (J : ℕ → ℝ) : Prop :=
  ∀ k, 0 < J k → J k < debt J k → 0 ≤ J (k+1)

structure Trace (x J : ℕ → ℝ) (L : ℝ) : Prop where
  pos : 0 < L
  rest : x 1 = x 0
  start : x 0 < x 2
  unique : ∀ r p, 2 ≤ r → p < r → x r ≠ x p
  step : ∀ i, J i = L * (x (i+1) - x i)

variable {x J : ℕ → ℝ} {L : ℝ}

theorem record (h : Trace x J L) (k : ℕ) :
    ∃ t ≤ k, (∀ i ≤ k, x i ≤ x t) ∧ debt J k = L * (x t - x k) := by
  induction k with
  | zero =>
    exact ⟨0,le_rfl,fun i hi => by rw [Nat.eq_zero_of_le_zero hi],by simp [debt]⟩
  | succ k ih =>
    obtain ⟨t,ht,dom,d⟩ := ih
    have e : debt J (k+1) = max 0 (L * (x t - x (k+1))) := by
      rw [debt,d,h.step,← mul_sub,sub_sub_sub_cancel_right]
    rcases le_total (x t) (x (k+1)) with le|le
    · refine ⟨k+1,le_rfl,?_,?_⟩
      · intro i hi
        rcases hi.eq_or_lt with rfl|lt
        · exact le_rfl
        exact (dom i (by omega)).trans le
      rw [e,max_eq_left (mul_nonpos_of_nonneg_of_nonpos h.pos.le (sub_nonpos.mpr le)),
          sub_self,mul_zero]
    refine ⟨t,by omega,?_,e.trans (max_eq_right (mul_nonneg h.pos.le (sub_nonneg.mpr le)))⟩
    intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · exact le
    exact dom i (by omega)

theorem ordered (a : Advances x) {r p : ℕ} (b : Turn x p) (c : Turn x r)
    (lt : p < r) : x p < x r := by
  suffices ∀ d : ℕ, ∀ i j, Turn x i → Turn x j → i < j → j - i = d → x i < x j from
    this (r-p) p r b c lt rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j ti tj ij gap
    by_cases between : ∃ k, i < k ∧ k < j ∧ Turn x k
    · obtain ⟨k,l,u,t⟩ := between
      exact (ih (k-i) (by omega) i k ti t l rfl).trans (ih (j-k) (by omega) k j t tj u rfl)
    exact a i j ⟨ti,tj,ij,fun k ik kj v => between ⟨k,ik,kj,v⟩⟩

theorem peak_record (h : Trace x J L) (a : Advances x) {r : ℕ} (c : Turn x r) :
    debt J r = 0 := by
  obtain ⟨t,ht,dom,d⟩ := record h r
  rcases ht.eq_or_lt with rfl|lt
  · rw [d,sub_self,mul_zero]
  have ge : 2 ≤ t := by
    have z := dom 2 c.1
    by_contra! tiny
    interval_cases t <;> first | exact h.start.not_ge z | exact h.start.not_ge (z.trans_eq h.rest)
  have peak : Turn x t := ⟨ge,
    lt_of_le_of_ne (dom _ (show t-1 ≤ r by omega)) (h.unique t _ ge (by omega)).symm,
    lt_of_le_of_ne (dom _ (show t+1 ≤ r by omega)) (h.unique (t+1) t (by omega) (by omega))⟩
  exact ((ordered a peak c lt).not_ge (dom r le_rfl)).elim

theorem criterion (h : Trace x J L) : Advances x ↔ Continues J := by
  constructor
  · intro a k pos low
    by_contra! down
    have rise : x k < x (k+1) := by
      rw [h.step] at pos
      exact sub_pos.mp (pos_of_mul_pos_right pos h.pos.le)
    have hk : 2 ≤ k+1 := by
      by_contra! w
      obtain rfl : k = 0 := by omega
      exact rise.ne h.rest.symm
    have drop : x (k+1+1) < x (k+1) := by
      rw [h.step] at down
      exact sub_neg.mp (neg_of_mul_neg_right down h.pos.le)
    have z := peak_record h a (r:=k+1) ⟨hk,by simpa only [Nat.add_sub_cancel] using rise,drop⟩
    have bad := le_max_right (0:ℝ) (debt J k - J k)
    change debt J k - J k ≤ debt J (k+1) at bad
    rw [z] at bad
    exact low.not_ge (sub_nonpos.mp bad)
  intro continues p r cycle
  obtain ⟨_,⟨ge,rise,drop⟩,lt,_⟩ := cycle
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  change x k < x (k+1) at rise
  have pos : 0 < J k := by rw [h.step]; exact mul_pos h.pos (sub_pos.mpr rise)
  have neg : J (k+1) < 0 := by
    rw [h.step]; exact mul_neg_of_pos_of_neg h.pos (sub_neg.mpr drop)
  have z : debt J (k+1) = 0 := by
    rw [debt,max_eq_left (sub_nonpos.mpr (le_of_not_gt fun low =>
      neg.not_ge (continues k pos low)))]
  obtain ⟨t,_,dom,d⟩ := record h (k+1)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp (d.symm.trans z)).resolve_left h.pos.ne')
  exact lt_of_le_of_ne ((dom p lt.le).trans_eq eq) (h.unique _ p ge lt).symm

end Cycles
end LeanNewton.Weak.Drift
end
