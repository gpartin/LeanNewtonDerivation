import Companion.PacketForce
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

/-- Verify that the separated potential is measured on the actual
source history at every layer. The reference is never applied as a force. -/
theorem measured_load :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ k i, densitySum (history s k) i = LeanNewton.load i s := by
  filter_upwards [environment] with s env
  intro k i
  obtain ⟨a,b,d,e⟩ := env.1.axis k i
  obtain ⟨x,y⟩ := env.2 k i
  change _ = rad s i ^ 2 + pop s i
  rw [← x,← y]
  simp [densitySum,density,a,b,d,e,Fin.sum_univ_succ,Complex.sq_norm]

def gap (i j : CubicSite) (s : ℝ) := potential s i - potential s j

theorem gap_zero (i j : CubicSite) : gap i j 0 = 0 := by
  simp [gap,potential,load_zero]

theorem gap_slope (i j : CubicSite) (hi : i ≠ 0) (hj : j ≠ 0) :
    HasDerivAt (gap i j) (2 * LightDeflection.Matter.g * (dclock j - dclock i)) 0 := by
  have eq : gap i j = fun s => LeanNewton.load i s - LeanNewton.load j s := by
    funext s
    unfold gap potential
    ring
  rw [eq]
  convert (load_slope i hi).sub (load_slope j hj) using 1
  unfold LightDeflection.Matter.g dclock
  ring

theorem gap_inward (j : CubicSite) (hj : 0 < lateral j) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < gap (outward j) j s := by
  obtain ⟨a,b,c⟩ := nearer hj
  have gpos : 0 < LightDeflection.Matter.g := by norm_num [LightDeflection.Matter.g,Stage2.slope]
  have p := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) gpos) c
  filter_upwards [LightDeflection.Dynamic.Flyby.Modes.positiveGrowth
    (gap_slope _ _ a b) (gap_zero _ _) p,self_mem_nhdsWithin] with s t hs
  exact (mul_pos (half_pos p) (show 0 < s from hs)).trans t.1

/-- Inverse square for the coefficient of the real overlap, before
taking any limit of the packet, the clock or the error terms. -/
theorem gradient_limit :
    Tendsto (fun n : ℕ => ((n:ℝ)*Real.sqrt 2)^2 *
      (Real.sqrt 2 * deriv (gap (outward (diagonal n)) (diagonal n)) 0))
      atTop (𝓝 (2*(2*LightDeflection.Matter.g)*coupling*sourceMass)) := by
  refine transfer (fun n => gap (outward (diagonal n)) (diagonal n))
    (2*LightDeflection.Matter.g) 0 ?_
  intro n hn
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have h := (measured_point_response 0).2.1
  rw [(h _).deriv,(h _).deriv, ← LeanNewton.Motion.next n]
  exact gap_slope _ _ hi hj

end LeanNewton.Packet
end
