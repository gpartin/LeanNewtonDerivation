import Companion.PeakRelease
import Companion.BatchTrace

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A proof about just the last two increments. The neighbor is a witness
to the budget charge, never an input to the dynamics. -/
def Paid (q : P) : Prop :=
  let z := ((coeffR 4 q).add (coeffR 5 q)).im.l
  (q = origin → 26 * unit < z) ∧
    (0 ≤ z ∨ ∃ d : C19Neighbor, q = shift origin d ∧ 0 ≤ z + wt d * unit)

attribute [local irreducible] coeffR
theorem paid_direct (q : P) (a b : C) (d : C19Neighbor)
    (h : coeffR 4 q = a) (g : coeffR 5 q = b)
    (ok : decide ((q = origin → 26 * unit < (a.add b).im.l) ∧
      (0 ≤ (a.add b).im.l ∨
        (q = shift origin d ∧ 0 ≤ (a.add b).im.l + wt d * unit))) = true) :
    Paid q := by
  unfold Paid
  rw [h,g]
  obtain ⟨u,v⟩ := of_decide_eq_true ok
  exact ⟨u,v.imp_right fun w => ⟨d,w⟩⟩

theorem paid_mirror (b : Bool) (q : P) (ok : Paid q) : Paid (mirror b q) := by
  unfold Paid at *
  rw [coeff_mirror,coeff_mirror]
  constructor
  · intro e
    exact ok.1 ((mirror_twice b).injective (e.trans (mirror_origin b).symm))
  rcases ok.2 with h|⟨d,rfl,h⟩
  · exact Or.inl h
  refine Or.inr ⟨turn b d,?_,?_⟩
  · rw [← mirror_shift,mirror_origin]
  rw [(turn_wt b d).1]
  exact h

theorem allow_pos (q : P) : 0 ≤ allowance q := by
  apply Finset.sum_nonneg
  intro i _
  rw [weightZ]
  split
  · unfold wt
    split <;> norm_num
  · exact le_rfl

theorem paid_real (q : P) (ok : Paid q) :
    0 ≤ lowerTwo 4 q + allowance q ∧
    (q = origin → 26 < lowerTwo 4 q + allowance q) := by
  have pos : (0:ℝ) < ↑unit := by norm_num [unit]
  let z := ((coeffR 4 q).add (coeffR 5 q)).im.l
  change 0 ≤ (z:ℝ)/↑unit + allowance q ∧ (q = origin → 26 < (z:ℝ)/↑unit + allowance q)
  constructor
  · rcases ok.2 with h|⟨d,eq,h⟩
    · exact add_nonneg (div_nonneg (by exact_mod_cast h) pos.le) (allow_pos q)
    have w : (wt d:ℝ) ≤ allowance q := by
      have a (i : C19Neighbor) (_ : i ∈ Finset.univ) :
          (0:ℝ) ≤ if q = shift origin i then c19Weight i else 0 := by
        rw [weightZ]
        split
        · unfold wt
          split <;> norm_num
        · exact le_rfl
      simpa only [allowance,ite_eq_left eq,weightZ] using Finset.single_le_sum a (Finset.mem_univ d)
    have h' : (0:ℝ) ≤ (z:ℝ) + (wt d:ℝ) * (unit:ℝ) := by exact_mod_cast h
    suffices -allowance q ≤ (z:ℝ)/↑unit by linarith only [this]
    rw [le_div_iff₀ pos,neg_mul]
    linarith only [h',mul_le_mul_of_nonneg_right w pos.le]
  intro eq
  apply lt_add_of_lt_of_nonneg _ (allow_pos q)
  rw [lt_div_iff₀ pos]
  exact_mod_cast ok.1 eq

def coveredPair (qs : List P) : Prop := ∀ q ∈ qs, Paid q
theorem paid_nil : coveredPair [] := by simp [coveredPair]
theorem paid_cons (q : P) (qs : List P) (u : Paid q) (v : coveredPair qs) :
    coveredPair (q::qs) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact u
  · exact v p h

theorem paid_finish (ps : List P) (eq : shell 5 = ps)
    (h : coveredPair (ps.filter fun p => decide (p.2.1 ≤ p.2.2))) :
    coveredPair (columns 5) := by simpa only [columns,eq] using h

theorem real_inputs (h : coveredPair (columns 5)) :
    (∀ q ∈ columns 5, 0 ≤ lowerTwo 4 q + allowance q) ∧
    26 < lowerTwo 4 origin + allowance origin := by
  have o : origin ∈ columns 5 := by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp (basis_origin 5)
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp x,decide_eq_true y⟩
  exact ⟨fun q hq => (paid_real q (h q hq)).1,(paid_real _ (h _ o)).2 rfl⟩

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
