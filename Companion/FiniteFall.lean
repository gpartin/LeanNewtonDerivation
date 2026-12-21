import Companion.BandBias
import Companion.ClockLoss
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

/-- Exact cancellation of the transverse amplitude for the first acceleration
only. No limit in strength or in amplitude is used here. -/
theorem timed_factor (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) :
    timed n a s = a^2 * timed n 1 s := by
  have still (v : ℝ) : track n v s 1 - track n v s 0 = 0 := by
    have z (i) : W (q n v s 1) i = 0 := axialArea (h.axis 1 i)
    rw [cumulative n v h 1]
    change (1/19:ℝ)*(∑ k ∈ Finset.range 1, projectedFlow n v s k) / _ = _
    simp [projectedFlow,LightDeflection.Matter.drift,flowArea,z]
  have move (v : ℝ) : track n v s 2 - track n v s 1 =
      (1/19)*(v^2 * base n s) / After.load n s := by
    rw [← first_flux n v h]
    exact distance n v h 1 (by decide)
  have one : tick n a s 1 = tick n 1 s 1 := rfl
  simp only [timed,move,still,first_tick n a s h,one,div_eq_mul_inv]
  ring

def scaledFall (n : ℕ) (s a : ℝ) :=
  (latticeRadius (diagonal n))^2 * (Real.sqrt 2 * timed n a s) / (s * a^2)

def gravityScale := 2 * fallScale 1 * coupling * sourceMass

/-- Small but nonzero sources. The source threshold may depend on n
and tolerance but works for all nonzero transverse amplitudes. -/
theorem finite_inverse_square {η : ℝ} (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ a : ℝ, a ≠ 0 → |scaledFall n s a - gravityScale| < η := by
  have half := half_pos e
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (Metric.tendsto_nhds.mp (motion_limit 1) (η/2) half)] with n hn outer
  have d := (LeanNewton.Motion.measured n hn 1 1).differentiableAt.hasDerivAt
  have z := (LeanNewton.Motion.release n hn one_ne_zero).1
  have l : Tendsto (fun s => timed n 1 s / s) (𝓝[>] 0) (𝓝 (deriv (timed n 1) 0)) := by
    have sub : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 :=
      nhdsWithin_mono _ (fun _ h => ne_of_gt h)
    simpa only [zero_add,z,sub_zero,smul_eq_mul,div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp d).mono_left sub
  have g := (l.const_mul (Real.sqrt 2)).const_mul ((latticeRadius (diagonal n))^2)
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    Metric.tendsto_nhds.mp g (η/2) half] with s h inner
  intro a ha
  have eq : scaledFall n s a =
      (latticeRadius (diagonal n))^2 * (Real.sqrt 2 * (timed n 1 s / s)) := by
    rw [scaledFall,timed_factor n h.1 a]
    calc
      _ = ((latticeRadius (diagonal n))^2 * (Real.sqrt 2 * timed n 1 s) / s) *
          (a^2 / a^2) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ = _ := by rw [div_self (pow_ne_zero 2 ha),mul_one]; ring
  rw [eq,← Real.dist_eq]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_eq (add_lt_add inner outer)
    (add_halves η))

end LeanNewton.Weak.Drift
end
