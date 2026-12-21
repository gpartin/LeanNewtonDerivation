import Companion.Positive
import LightDeflection.PairReflection

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

/-- Newton measures diagonal links, each of which spans two lateral labels. -/
theorem unforced_zero (n : ℕ) (a : ℝ) : flux n (q n a 0 3) = 0 := by
  have e := LightDeflection.PairReflection.restZero (diagonal n) a 2
  change LightDeflection.Matter.drift (reach (pair n) 3)
    LightDeflection.Release.axis (q n a 0 3) = 0 at e
  conv => rhs; rw [← zero_div (2:ℝ),← e]
  simp only [flux,LightDeflection.Matter.drift,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  unfold inwardChart LightDeflection.Release.axis
  ring

/-- The leading current also vanishes. Cancelling a squared at zero would
be invalid, so take the limit through nonzero preparations. -/
theorem reference_zero (n : ℕ) (hn : 0 < n) :
    inward n 0 0 = 0 ∧ base n 0 = 0 := by
  have u : Continuous (fun a : ℝ => inward n 0 (a^2)) := (inward_cont n 0).comp (by fun_prop : Continuous (fun a : ℝ => a^2))
  have h : ∀ᶠ a : ℝ in 𝓝[>] 0, inward n 0 (a^2) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    change 0 < a at ha
    have k := inward_eq n a environment.self_of_nhds.1
    rw [unforced_zero] at k
    exact (mul_eq_zero.mp k.symm).resolve_left (sq_pos_of_pos ha).ne'
  have l : Tendsto (fun a : ℝ => inward n 0 (a^2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono (fun _ e => e.symm))
  have r := tendsto_nhds_unique (u.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) l
  have g := After.control n hn
  rw [endpoint] at g
  exact ⟨by simpa using r, (mul_eq_zero.mp g).resolve_left gain_pos.ne'⟩

def tilt (n : ℕ) : ℝ :=
  deriv (fun s => inward n s 0) 0 * (1/19) - deriv (base n) 0 * reading3 n 0 0

private theorem per_source (f : ℝ → ℝ) (d : DifferentiableAt ℝ f 0) (z : f 0 = 0) :
    Tendsto (fun s => f s / s) (𝓝[>] 0) (𝓝 (deriv f 0)) := by
  simpa only [zero_add,z,sub_zero,smul_eq_mul,div_eq_inv_mul] using
    d.hasDerivAt.tendsto_slope_zero_right

theorem source_limit (n : ℕ) (hn : 0 < n) :
    Tendsto (fun s => margin n s 0 / s) (𝓝[>] 0) (𝓝 (tilt n)) := by
  obtain ⟨r,b⟩ := reference_zero n hn
  have j : DifferentiableAt ℝ (fun s => inward n s 0) 0 := by
    have w := smooth_stream n hn
    unfold inward
    fun_prop
  have c : Tendsto (fun s => tick n 1 s 2) (𝓝[>] 0) (𝓝 (1/19)) := by
    have t : Continuous (fun s => (1/19)*rate n s) := by unfold rate radius; fun_prop
    have v : (1/19)*rate n 0 = (1/19) := by simp [rate,radius]
    have y := t.tendsto 0
    rw [v] at y
    apply (y.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(clock_pair n 1).filter_mono nhdsWithin_le_nhds] with s h
    exact h.2.2.1.symm
  have o : ContinuousAt (fun s => reading3 n s 0) 0 := by
    have y (k) := ((smooth_reduced n hn).1 (detector n) k).continuousAt
    simp only [reading3,mass,zero_mul,zero_add,Complex.normSq_apply]
    fun_prop
  have e := ((per_source _ j r).mul c).sub
    ((per_source _ (smooth_base n hn) b).mul (o.tendsto.mono_left nhdsWithin_le_nhds))
  apply e.congr'
  filter_upwards with s
  unfold margin
  ring

theorem signed_test (n : ℕ) (hn : 0 < n) (nz : tilt n ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (speed n a s 1 < speed n a s 2 ↔ 0 < tilt n) ∧ nonnegative n a s := by
  have sign : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < margin n s 0 * tilt n := by
    have h := ((source_limit n hn).mul_const (tilt n)).eventually
      (lt_mem_nhds (mul_self_pos.mpr nz))
    filter_upwards [h,self_mem_nhdsWithin] with s v hs
    change 0 < margin n s 0 / s * tilt n at v
    rwa [div_mul_eq_mul_div,lt_div_iff₀ (show 0 < s from hs),zero_mul] at v
  filter_upwards [sign,prepared n hn,localized n hn 1 zero_lt_one] with s y prep u
  have z : Continuous (fun a : ℝ => margin n s (a^2)*tilt n) :=
    ((margin_cont n s).comp (by fun_prop : Continuous (fun a : ℝ => a^2))).mul_const _
  have v : ∀ᶠ a : ℝ in 𝓝 0, 0 < margin n s (a^2)*tilt n :=
    z.continuousAt.eventually (lt_mem_nhds (by simpa using y))
  obtain ⟨h,r,x,m,b⟩ := prep
  filter_upwards [v.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,u] with a g ha ok
  have i := (acceleration n (show 0 < a from ha) h r x m b).2
  rw [i]
  rcases mul_pos_iff.mp g with ⟨p,q⟩|⟨p,q⟩
  · exact ⟨iff_of_true p q,ok.2.2.2.2.2.2.1⟩
  · exact ⟨iff_of_false p.not_gt q.not_gt,ok.2.2.2.2.2.2.1⟩

end LeanNewton.Weak
end
