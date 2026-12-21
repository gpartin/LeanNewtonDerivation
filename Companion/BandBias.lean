import ProofParts.Through6

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
namespace Drift.Certificate.Cert
set_option maxHeartbeats 2000000

/-- At a fixed finite horizon, the sign and clock conclusions persist throughout
a punctured interval of probe amplitudes. This definition does not include
the countable noncancellation condition of bias_through. -/
def OutAndBack (n N : ℕ) (a s ε : ℝ) : Prop :=
  let X := track n a s
  let D := X 2 - X 0
  Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
    on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
    X 1 = X 0 ∧ 0 < D ∧ D / 20 < X 0 - X 3 ∧ X 0 - X 3 < 0.8 * D ∧
    (∀ j ≤ N, 2 ≤ j → 2 * D < X (j+2) - X 0) ∧
    (∀ j ≤ N, 0 < elapsed n a s j ∧ 0.09 * D < running n a s j)

/-- Intersect the individual small-amplitude intervals before choosing
any probe. The cutoff may depend on the source, separation and horizon. -/
theorem robust_through (n N : ℕ) (hn : 3 ≤ n) (far : N < n)
    (cols : ∀ j, 3 ≤ j → j ≤ N → checkCols j = true)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ a : ℝ, 0 < a → a < cutoff → OutAndBack n N a s ε := by
  have z : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.Icc 3 N, ∀ᶠ a : ℝ in 𝓝[>] 0,
      2 * (track n a s 2 - track n a s 0) < track n a s (j+2) - track n a s 0 := by
    apply (Finset.eventually_all _).mpr
    intro j hj
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    exact endpoint n j (by omega) (cols j l r)
  filter_upwards [fourth_bias n hn ε he, measured_bias n (by omega) ε he,
    window_signs n hn ε he 1 0.09 le_rfl,z] with s f m w ext
  obtain ⟨c,hc,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (f.and (m.and (w.and ((Finset.eventually_all _).mpr ext))))
  refine ⟨c,hc,?_⟩
  intro a ha ac
  obtain ⟨⟨free,b,p,l,rest,d,r,u,g,_⟩,M,W,E⟩ := all (show a ∈ Set.Ioo 0 c from ⟨ha,ac⟩)
  have t := M.2.2.2.2.1
  have early := (W.2.2.2.2.2.2 1 le_rfl).2.1 (Or.inl (by decide))
  have later (j) (lj : 2 ≤ j) (uj : j ≤ N) :
      2 * (track n a s 2 - track n a s 0) < track n a s (j+2) - track n a s 0 := by
    rcases lj.eq_or_lt with h|h
    · subst j; exact g
    exact E j (Finset.mem_Icc.mpr ⟨h,uj⟩)
  exact ⟨free,b,p,l,rest,d,r,u,fun k hk lo => later k lo hk,
    fun k hk => ⟨elapsed_pos n a s t k,propagate n a s t d early N later k hk⟩⟩

theorem robust_six (n : ℕ) (far : 4 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ cutoff : ℝ, 0 < cutoff ∧
      ∀ a : ℝ, 0 < a → a < cutoff → OutAndBack n 4 a s ε := by
  refine robust_through n 4 (by omega) far ?_ ε he
  intro j lo hi
  interval_cases j
  · exact checks3
  · exact checks4

end Drift.Certificate.Cert
end LeanNewton.Weak
end
