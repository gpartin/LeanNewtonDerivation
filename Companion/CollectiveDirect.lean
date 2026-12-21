import Companion.CollectiveResponse
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


theorem quietControl {n k : ℕ} (hk : k+1 < n) : smallSignal n k 0 = 0 := by
  have q (m) (hm : m < n) :
      raw (patch n) (diagonal (n+1)) (diagonal n) m 0 0 = 0 := by
    obtain ⟨i,j⟩ := protectedPair hm
    have u := (quietCorrection (quietCone (matched _) m _ i).1).1
    have v := (quietCorrection (quietCone (matched _) m _ j).1).1
    have eq := (identify i j).eq_of_nhds
    rw [eq,probeLink,u,v,add_zero,add_zero,cleanLink,rotorFlow,beatZero]
    simp
  rw [smallSignal,q _ hk,q _ (by omega),sub_self]

/-- A positive signal in the trial itself, before subtracting anything. -/
theorem directLimit {n k : ℕ} (hk : k+1 < n) (η : ℝ) (u : CubicSite → ℂ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < coeff n → 0 < currentStep n k (skyRun (patch n) s a (pulse u) (sizeAt η a)) := by
  by_cases h : 0 < coeff n
  · have t := (signalSlope hk).tendsto_slope_zero_right.eventually (lt_mem_nhds h)
    filter_upwards [t,self_mem_nhdsWithin] with s r p
    have d : 0 < smallSignal n k s / s := by
      simpa only [zero_add,quietControl hk,sub_zero,smul_eq_mul,div_eq_inv_mul,Set.mem_Ioi] using r
    have pos : 0 < smallSignal n k s := by simpa only [zero_mul] using (lt_div_iff₀ (show 0 < s from p)).mp d
    filter_upwards [(onLimit (patch n) n k s η u).eventually (lt_mem_nhds pos),
      self_mem_nhdsWithin] with a z w
    intro _
    have ha : 0 < a := w
    have b := (lt_div_iff₀ (mul_pos (pow_pos ha 2) positiveS)).mp z
    rwa [zero_mul] at b
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ a => (h a).elim

end LeanNewton.Collective
end
