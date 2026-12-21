import Companion.PacketRelease
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LeanNewton.Weak

/-- Positive leading response in the numerator of the signed equation,
per unit squared probe amplitude. No calibration or rescaling of motion. -/
def packetGain := 4 * h2 * LightDeflection.Matter.g * (4*bath*S^2)

theorem gain_pos : 0 < packetGain := by
  have a := background_interior.1
  have b := positiveS
  have v : 0 < LightDeflection.Matter.g := by norm_num [LightDeflection.Matter.g,Stage2.slope]
  have t : 0 < h2 := by norm_num [h2]
  unfold packetGain
  positivity

private theorem profile_zero (i j : CubicSite) :
    profile i j 0 = 4*bath*S^2 := by
  have b := Real.sq_sqrt background_interior.1.le
  rw [profile,beatZero]
  simp only [LightDeflection.Matter.strength,popZero,pitchZero,Complex.one_re]
  linear_combination 4*S^2*b

private theorem strength_diff (i : CubicSite) (hi : i ≠ 0) :
    DifferentiableAt ℝ (LightDeflection.Matter.strength 1 i) 0 := by
  have d := (loadContinuous i hi).1.sqrt (show pop 0 i ≠ 0 by
    rw [popZero]; exact background_interior.1.ne')
  have v := (pitchSlope i hi).differentiableAt
  unfold LightDeflection.Matter.strength
  fun_prop

private theorem profile_diff (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    DifferentiableAt ℝ (profile i j) 0 := by
  have b : DifferentiableAt ℝ (fun s => (beat i j s).re) 0 := by
    simpa only [pow_one] using (beatRate i j hi hj 1).1.differentiableAt
  exact ((strength_diff i hi).mul (strength_diff j hj)).mul b

theorem signal_derivative (n : ℕ) (hn : 0 < n) :
    HasDerivAt (unitSignal n) (packetGain *
      (dclock (diagonal n) - dclock (outward (diagonal n)))) 0 := by
  obtain ⟨a,b,_⟩ := nearer (exterior n hn)
  have d := (((gap_slope _ _ a b).const_mul 2).mul
    (profile_diff _ _ a b).hasDerivAt).const_mul h2
  convert d using 1
  · rfl
  · rw [gap_zero,profile_zero]
    unfold packetGain
    ring

theorem signal_inverse_square (a : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ)*Real.sqrt 2)^2 *
      (Real.sqrt 2 * deriv (fun s => signal n a s 1) 0))
      atTop (𝓝 (2*(a^2*packetGain)*coupling*sourceMass)) := by
  refine transfer (fun n s => signal n a s 1) (a^2*packetGain) 0 ?_
  intro n hn
  have d := (signal_derivative n hn).const_mul (a^2)
  have e := (measured_point_response 0).2.1
  rw [(e _).deriv,(e _).deriv,← LeanNewton.Motion.next n,mul_assoc (a^2)]
  exact d.congr_of_eventuallyEq ((factor_signal n hn).mono fun _ f => f a)

def floorCoeff (n : ℕ) :=
  packetGain * (dclock (diagonal n) - dclock (outward (diagonal n))) / 2

/-- The total correction is at least of the same order as the Newton
term. Sending both amplitudes toward zero cannot justify dropping it. -/
theorem leading_obstruction (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    0 < floorCoeff n ∧
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧
      floorCoeff n * s * a^2 < signal n a s 1 ∧ signal n a s 1 < correction n a s 1 ∧
      After.speed n a s 2 < 0 ∧ 0 < After.speed n a s 1 := by
  have p : 0 < n := by omega
  have pos := mul_pos gain_pos (nearer (exterior n p)).2.2
  refine ⟨half_pos pos,?_⟩
  have z : unitSignal n 0 = 0 := by rw [unitSignal,gap_zero]; ring
  have w := LightDeflection.Dynamic.Flyby.Modes.positiveGrowth (signal_derivative n p) z pos
  filter_upwards [w,(factor_signal n p).filter_mono nhdsWithin_le_nhds,
      reversal_dominance n hn ε he] with s d eq rev
  filter_upwards [rev,self_mem_nhdsWithin] with a r ha
  obtain ⟨b,c,l,_,_,cost,neg,v⟩ := r
  refine ⟨b,c,l,?_,cost,neg,v⟩
  rw [eq,mul_comm (a^2)]
  exact mul_lt_mul_of_pos_right d.1 (sq_pos_of_pos (show 0 < a from ha))

end LeanNewton.Packet
end
