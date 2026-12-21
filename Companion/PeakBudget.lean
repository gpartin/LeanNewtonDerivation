import Companion.PeakOrder
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 2000000

namespace Certificate.Cert
/-- Maximum adverse coefficient allowed at each neighbor, in units of
its C19 weight. Zero outside the direct stencil. -/
def allowance (q : P) : ℝ :=
  ∑ d : C19Neighbor, if q = shift origin d then c19Weight d else 0

theorem adverse_cost (n R : ℕ) (hn : 0 < n) :
    ∑ q ∈ basis R, allowance q * gap n (loc n q) ≤ 26 * G n := by
  rw [← LeanNewton.Weak.budget n hn]
  simp only [allowance,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  have pos : 0 ≤ c19Weight d := by fin_cases d <;> norm_num [c19Weight]
  have p := loc_step n origin d
  rw [loc_zero] at p
  rw [Finset.sum_ite_eq',p]
  split
  · exact mul_le_mul_of_nonneg_left (le_abs_self _) pos
  exact mul_nonneg pos (abs_nonneg _)

/-- Lower bound for an arbitrary signed combination on the actual Green
profile. The center pays for every adverse column together, once. -/
theorem margin {n R : ℕ} (hn : R < n) (c : P → ℂ)
    (cols : ∀ q ∈ basis R, 0 ≤ (c q).im + allowance q) :
    ((c origin).im + allowance origin - 26) * G n ≤ (assemble R n c).im := by
  have gp (q : P) (hq : q ∈ basis R) : 0 < gap n (loc n q) := by
    apply sub_pos.mpr
    apply greenOrder
    · have hh := exterior n (by omega)
      unfold mid home
      omega
    · have w := in_half hq
      simp [lateral,loc,mid]
      omega
  have s := Finset.single_le_sum
    (f := fun q => ((c q).im + allowance q) * gap n (loc n q))
    (fun q hq => mul_nonneg (cols q hq) (gp q hq).le) (basis_origin R)
  simp only [add_mul,Finset.sum_add_distrib,loc_zero] at s
  rw [assemble,Complex.im_sum,sub_mul,add_mul]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact sub_le_iff_le_add.mpr (s.trans (add_le_add le_rfl (adverse_cost n R (by omega))))

attribute [local irreducible] coeffR
def lowerTwo (k : ℕ) (q : P) :=
  (((coeffR k q).add (coeffR (k+1) q)).im.l : ℝ) / ↑unit

theorem two_step {n k : ℕ} (hn : k+1 < n)
    (cols : ∀ q ∈ columns (k+1), 0 ≤ lowerTwo k q + allowance q)
    (center : 26 < lowerTwo k origin + allowance origin) :
    rateSum n (k+1) < rateSum n (k+3) := by
  obtain ⟨c,h,e⟩ := enclose_rate hn k (by omega)
  obtain ⟨d,g,f⟩ := enclose_rate hn (k+1) le_rfl
  have t (q : P) : lowerTwo k q + allowance q ≤ (c q + d q).im + allowance q := by
    apply add_le_add_left
    exact (div_le_iff₀ (by norm_num [unit] : (0:ℝ) < ↑unit)).mpr ((h q).add (g q)).2.1
  have b := margin hn (fun q => c q + d q) (by
    intro q hq
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hq
    exact (cols q (List.mem_filter.mpr ⟨List.mem_toFinset.mp x,decide_eq_true y⟩)).trans (t q))
  have a : assemble (k+1) n (fun q => c q + d q) =
      assemble (k+1) n c + assemble (k+1) n d := by
    simp [assemble,add_mul,Finset.sum_add_distrib]
  rw [a,Complex.add_im (assemble (k+1) n c),e,f] at b
  have pos := (mul_pos (sub_pos.mpr (center.trans_le (t origin))) (gap_pos n (by omega))).trans_le b
  have eq : rateSum n (k+3) = rateSum n (k+1) + (layerRate n (k+1) + layerRate n (k+2)) := by
    unfold rateSum
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_assoc]
  rw [eq]
  exact lt_add_of_pos_right _ pos

end Certificate.Cert
end LeanNewton.Weak.Drift
end
