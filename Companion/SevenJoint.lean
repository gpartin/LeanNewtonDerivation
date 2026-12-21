import Companion.SevenBound

noncomputable section
namespace LeanNewton.Weak.Drift.Cycles
open LeanNewton.Motion Filter Topology Certificate.Cert Certificate.Cert.Finite
set_option maxHeartbeats 3000000

/-- The same positive release has both strict gains. The source, probe and
clock do not change between comparisons. -/
theorem joint_seventh (checked : coveredPair (columns 5)) (N : ℕ) {ε η : ℝ}
    (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧ Joint n 4 N s a ε η ∧
        Verdict (track n a s) (crossTerm n a s) ∧ track n a s 4 < track n a s 5 ∧
        track n a s 5 < track n a s 7 ∧
        (¬ Advances (track n a s) ↔ ∃ i k, 7 ≤ k ∧ Miss (track n a s) i k) := by
  obtain ⟨cols,center⟩ := real_inputs checked
  filter_upwards [eventually_gt_atTop (5:ℕ),narrowed_release N he e] with n hn r
  filter_upwards [r,clear_seven n hn cols center] with s run y
  obtain ⟨v,hv,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp y
  intro δ hd
  obtain ⟨a,ha,b,j,t,u,w⟩ := run (min v δ) (lt_min hv hd)
  obtain ⟨small,lt⟩ := lt_min_iff.mp b
  obtain ⟨gain,ex⟩ := h (show a ∈ Set.Ioo 0 v from ⟨ha,small⟩)
  refine ⟨a,ha,lt,j,t,u,gain,w.trans ?_⟩
  constructor
  · rintro ⟨i,k,_,m⟩
    exact ⟨i,k,ex N ε η j i k m,m⟩
  rintro ⟨i,k,le,m⟩
  exact ⟨i,k,by omega,m⟩

end LeanNewton.Weak.Drift.Cycles
end
