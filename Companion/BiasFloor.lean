import Companion.FoldSecond
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

open private edge_weight from Companion.Shell

def haircut (e : Entry) := if coords e = origin then e.lo3 else min e.lo3 0 * 26

theorem signed_floor (n : ℕ) (hn : 2 ≤ n) : -43 * G n ≤ layerRate n 2 := by
  have p : 0 < n := by omega
  have g := gap_pos n p
  have z : -(43 * 10^20 : ℤ) ≤ (slice3.map haircut).sum := by decide +kernel
  have aux (l : List Entry) (m : ∀ e ∈ l, e ∈ slice3) :
      ((l.map haircut).sum:ℤ) * G n ≤ column n Entry.lo3 l := by
    induction l with
    | nil => simp [column]
    | cons e l ih =>
      have t := ih (fun j hj => m j (by simp [hj]))
      simp only [column,List.map_cons,List.sum_cons,Int.cast_add,add_mul] at t ⊢
      refine add_le_add ?_ t
      change (haircut e:ℝ) * G n ≤ (e.lo3:ℝ) * gap n (loc n (coords e))
      by_cases o : coords e = origin
      · rw [haircut,ite_eq_left o,o,loc_zero]; exact le_rfl
      have isNbr : slice3.all (fun j => decide (coords j = origin ∨
          ∃ d : C19Neighbor, shift origin d = coords j)) = true := by decide +kernel
      obtain ⟨d,hd⟩ := (of_decide_eq_true (List.all_eq_true.mp isNbr e (m e (by simp)))).resolve_left o
      have a : loc n (coords e) = nb (home n) d := by rw [← hd,← loc_step,loc_zero]
      have b : |gap n (loc n (coords e))| ≤ 26 * G n := by
        rw [a,← budget n p]
        exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (edge_weight d))
          (Finset.single_le_sum (f := fun j => c19Weight j * |gap n (nb (home n) j)|)
            (fun j _ => mul_nonneg (by linarith [edge_weight j]) (abs_nonneg _)) (Finset.mem_univ d))
      have w : 0 < gap n (loc n (coords e)) := by
        apply sub_pos.mpr
        apply greenOrder
        · have q := exterior n p
          unfold mid home
          omega
        · have y := (roles e (m e (by simp))).2.1
          simp [lateral,loc,coords,mid]
          omega
      rw [haircut,ite_eq_right o,Int.cast_mul,Int.cast_min,Int.cast_zero,Int.cast_ofNat,mul_assoc]
      exact (mul_le_mul_of_nonpos_left ((le_abs_self _).trans b) (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) w.le)
  have s := aux slice3 (fun _ h => h)
  rw [← short_column] at s
  have f : -(43 * 10^20 : ℝ) ≤ ((slice3.map haircut).sum:ℤ) := by exact_mod_cast z
  have b := (mul_le_mul_of_nonneg_right f g.le).trans (s.trans (second_bound n hn))
  linarith only [b]

theorem bias_slope (n : ℕ) (hn : 2 ≤ n) :
    0 < deriv (fun s => inward n s 0) 0 + 1.8 * deriv (base n) 0 := by
  have p : 0 < n := by omega
  have b : 24.5 * G n ≤ 722 * deriv (base n) 0 := by
    have z : 0.8027 ≤ S := by
      obtain ⟨_,_,_,_,_,_,t,_⟩ := inputs
      have a : 0.80276833207424 ≤ S := t.1
      linarith
    rw [first_flux_rate n p,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (gap_pos n p).le
    norm_num [fallScale,H,g,bath,Stage2.slope,w]
    linarith only [z]
  have h : HasDerivAt (fun s => inward n s 0) (layerRate n 2 / 722) 0 := by
    rw [layer_two n hn]
    have a := HasDerivAt.fun_sum (u:=region n) fun i _ =>
      HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => oriented n hn i d
    rw [pair_total] at a
    exact a
  rw [h.deriv]
  linarith only [signed_floor n hn,b,gap_pos n p]

end Drift.Certificate
end LeanNewton.Weak
end
