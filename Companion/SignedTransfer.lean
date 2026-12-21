import Companion.SignedSum
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

attribute [local irreducible] coeff
private theorem from_test (a b : ℤ) (h : decide (a ≤ b) = true) : a ≤ b := of_decide_eq_true h

theorem third_bound (n : ℕ) (hn : 3 ≤ n) (h : bounds.all pass = true) :
    column n Entry.lo4 bounds ≤ 10^20 * layerRate n 3 := by
  obtain ⟨c,hc,key⟩ := estimate n hn
  have m : (bounds.map coords).Nodup := (List.nodup_append.mp checked_sites.2.2.1).1
  rw [← key,combine,Complex.im_sum,reps,List.sum_toFinset _ m,List.map_map]
  simp only [Function.comp_def,← List.sum_map_mul_left,column]
  apply List.sum_le_sum
  intro e he
  have t : e.lo4 ≤ (coeff (coords e)).im.l := by
    have v := List.all_eq_true.mp h e he
    unfold pass at v
    exact from_test _ _ v
  have a : (e.lo4:ℝ) ≤ (c (coords e)).im * ↑unit :=
    (Int.cast_le.mpr t).trans (hc (coords e)).2.1
  have z : 0 < gap n (loc n (coords e)) := by
    apply sub_pos.mpr
    apply greenOrder
    · have b := exterior n (by omega)
      unfold mid home
      omega
    · have u := reps_lt (coords e) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩))
      simp [lateral,loc,mid]
      omega
  change (e.lo4:ℝ) * gap n (loc n (coords e)) ≤ _
  have eq : (unit:ℝ) = 10^20 := by norm_num [unit]
  rw [eq] at a
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  linarith only [mul_le_mul_of_nonneg_right a z.le]

theorem complete (h : bounds.all pass = true) (n : ℕ) (hn : 3 ≤ n) :
    Encloses n := ⟨second_bound n (by omega),third_bound n hn h⟩

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
