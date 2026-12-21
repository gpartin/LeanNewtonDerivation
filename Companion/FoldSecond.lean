import Companion.FoldRoles
import Companion.FoldTotals
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

attribute [local irreducible] dc changeAt wingA outerUnit inner

theorem row_floor (n : ℕ) (hn : 0 < n) (e : Entry) (m : e ∈ slice3) :
    (e.lo3 : ℝ) * gap n (site n e) + (share e:ℝ) * G n ≤
      10^20 * (2 * term n (site n e)) := by
  obtain ⟨ad,le,r⟩ := roles e m
  have g := gap_pos n hn
  have w : 0 < gap n (loc n (coords e)) := by
    apply sub_pos.mpr
    apply greenOrder
    · have a := exterior n hn
      unfold mid home
      omega
    · simp [lateral,loc,coords,mid]
      omega
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := boxes
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := component_bounds _ _ _ _ _ _ _ _ _
    h0 h1 h2 h3 h4 h5 h6 h7 h8
  have mc := moment_cost n (coords e) ad
  change (e.lo3 : ℝ) * gap n (loc n (coords e)) + (share e:ℝ) * G n ≤
      10^20 * (2 * term n (loc n (coords e)))
  simp only [MatchRow,signature,Prod.mk.injEq] at r
  rcases r with r|r
  · obtain ⟨o,t,s,_,a,b,c,d⟩ := r
    rw [o,loc_zero] at mc
    rw [o,loc_zero,t,s,term,reflected_grad,mask_home,count_home,sector_home]
    have eq : changeAt 1 1 (gap n (home n)) (25*G n) =
        (G n:ℂ)*changeAt 1 1 1 25 := by
      rw [change_split,change_split 1 1 1 25]
      simp only [G,Complex.ofReal_mul,Complex.ofReal_one]
      ring
    rw [eq,cost_scale,mc,show gap n (home n) = G n from rfl]
    rw [o] at a b c d
    rw [a,b,c,d]
    norm_num
    unfold total at b0
    unfold proj
    linarith only [mul_le_mul_of_nonneg_right b0 g.le]
  have nz : coords e ≠ origin := by
    rcases r with r|r|r|r|r <;> exact r.1
  obtain ⟨z,y⟩ := sector_near n (coords e) le nz
  rw [term,reflected_grad,z,y,hitZ,change_split,wing_change,cost_add,
    cost_scale,cost_scale,cost_scale,mc,mc]
  unfold proj
  rcases r with r|r|r|r|r
  all_goals
    obtain ⟨_,t,s,k,a,b,c,d⟩ := r
    rw [t,s,k,a,b,c,d]
    norm_num
  · unfold total at b1
    linarith only [mul_le_mul_of_nonneg_right b1.1 w.le,mul_le_mul_of_nonneg_right b1.2 g.le]
  · unfold total at b2
    linarith only [mul_le_mul_of_nonneg_right b2.1 w.le,mul_le_mul_of_nonneg_right b2.2 g.le]
  · unfold total at b3
    linarith only [mul_le_mul_of_nonneg_right b3.1 w.le,mul_le_mul_of_nonneg_right b3.2 g.le]
  · unfold total at b4
    linarith only [mul_le_mul_of_nonneg_right b4.1 w.le,mul_le_mul_of_nonneg_right b4.2 g.le]
  · unfold total at b5
    linarith only [mul_le_mul_of_nonneg_right b5.1 w.le,mul_le_mul_of_nonneg_right b5.2 g.le]

theorem second_bound (n : ℕ) (hn : 2 ≤ n) :
    column n Entry.lo3 bounds ≤ 10^20 * layerRate n 2 := by
  have aux (l : List Entry) (m : ∀ e ∈ l, e ∈ slice3) :
      column n Entry.lo3 l + ((l.map share).sum : ℤ) * G n ≤
        10^20 * (l.map (fun e => 2 * term n (site n e))).sum := by
    induction l with
    | nil => simp [column]
    | cons e l ih =>
      have t := ih (fun j hj => m j (by simp [hj]))
      have h := row_floor n (by omega) e (m e (by simp))
      simp only [column,List.map_cons,List.sum_cons,Int.cast_add] at t ⊢
      linarith only [h,t]
  rw [short_column,folded n hn]
  exact (le_add_of_nonneg_right (mul_nonneg (show (0:ℝ) ≤ ((slice3.map share).sum:ℤ) by exact_mod_cast balance)
    (gap_pos n (by omega)).le)).trans (aux slice3 (fun _ h => h))

end Drift.Certificate
end LeanNewton.Weak
end
