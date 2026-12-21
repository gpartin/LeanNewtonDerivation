import Companion.Source
import Companion.Image

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

/-- At zero source and zero amplitude, the regularized transfer to
every adjacent exterior site is strictly positive. -/
theorem shell_base (n : ℕ) {i : CubicSite} (hi : i ∈ shell n) :
    0 < deposit n 0 0 i := by
  have scale (d) :
      -2*c19Weight d*stream n 0 0 i (nb i d) =
      (2/361)* (c19Weight d*(star (imageAt n i)*imageAt n (nb i d)).im) := by
    simp only [stream,bilinear,zero_image,zero_mul,zero_add]
    simp [Complex.mul_im]
    ring
  simp only [deposit,scale,← Finset.mul_sum]
  exact mul_pos (by norm_num) (mul_pos (by norm_num) (inward_sum n hi))

attribute [local irreducible] deposit

private theorem near_pos (f : ℝ → ℝ) (d : DifferentiableAt ℝ f 0) (p : 0 < f 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < f t := d.continuousAt.eventually (lt_mem_nhds p)

theorem shell_source (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i ∈ shell n, 0 < deposit n s 0 i := by
  apply (Finset.eventually_all _).mpr
  intro i hi
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact near_pos (fun s => deposit n s 0 i) (smooth_deposit n hn i) (shell_base n hi)

private theorem finite_positive (A : Patch) (f : ℝ → CubicSite → ℝ)
    (h : ∀ i, Continuous (fun z => f z i)) (p : ∀ i ∈ A, 0 < f 0 i) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i ∈ A, 0 < f (a^2) i := by
  apply (Finset.eventually_all _).mpr
  intro i hi
  have c : Continuous (fun a : ℝ => f (a^2) i) := by fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact c.continuousAt.eventually (lt_mem_nhds (by simpa using p i hi))

/-- Same release, local clock and all signed excess weights through layer 3.
Only the comparison of the second speed with the first remains in the margin. -/
theorem localized (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      track n a s 1 = track n a s 0 ∧
      0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      0 < speed n a s 1 ∧ on_pair n a s ∧ nonnegative n a s ∧
      (∀ i ∉ pair n, ∀ k ≤ 2, weight n a s k i = 0) ∧
      (∀ i ∉ expand (pair n), weight n a s 3 i = 0) ∧
      (∀ i ∈ shell n, 0 < weight n a s 3 i) ∧
      leakage n s a < ε * After.load n s ∧
      (speed n a s 1 < speed n a s 2 ↔ 0 < margin n s (a^2)) := by
  filter_upwards [weak_release n hn ε he,prepared n hn,shell_source n hn] with s v g p
  obtain ⟨h,r,x,m,b⟩ := g
  change ∀ i ∈ shell n, 0 < deposit n s 0 i at p
  have d := finite_positive (shell n) (deposit n s) (deposit_cont n s) p
  filter_upwards [v,d,self_mem_nhdsWithin] with a good all ha
  change 0 < a at ha
  obtain ⟨body,rest,t,u,v1,core,y,z,l,_⟩ := good
  refine ⟨body,rest,t,u,v1,core,?_,y,z,?_,l,(acceleration n ha h r x m b).2⟩
  · exact (signs n h ha core).mpr (fun i hi => (all i hi).le)
  · intro i hi
    rw [shell_weight n a h hi]
    exact mul_pos (sq_pos_of_pos ha) (all i hi)

end LeanNewton.Weak
end
