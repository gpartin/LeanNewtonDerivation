import Companion.CollectiveMatch
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


def currentStep (n k : ℕ) (q : ℕ → Q) :=
  flow (q (k+1)) (diagonal (n+1)) (diagonal n) - flow (q k) (diagonal (n+1)) (diagonal n)

def smallSignal (n k : ℕ) (s : ℝ) :=
  raw (patch n) (diagonal (n+1)) (diagonal n) (k+1) s 0 -
  raw (patch n) (diagonal (n+1)) (diagonal n) k s 0

theorem signalSlope {n k : ℕ} (hk : k+1 < n) :
    HasDerivAt (smallSignal n k) (coeff n) 0 := by
  obtain ⟨i,j⟩ := protectedPair hk
  exact (sustained (matched _) k hk).congr_of_eventuallyEq
    ((identify i j).sub (identify i.1 j.1))

def reference (n k : ℕ) (s a : ℝ) :=
  currentStep n k (native (patch n) s a) / (a^2*S)

theorem referenceLimit (n k : ℕ) (s : ℝ) :
    Tendsto (reference n k s) (𝓝[>] 0) (𝓝 (smallSignal n k s)) := by
  unfold reference
  simp only [currentStep,smallSignal,sub_div]
  exact (normalized _ _ _ _).sub (normalized _ _ _ _)

def radiusSq (n : ℕ) := (latticeRadius (diagonal n))^2

def clean (n k : ℕ) (s a : ℝ) := radiusSq n * ((reference n k s a - reference n k 0 a) / s)

theorem cleanLimit {n k : ℕ} (hk : k+1 < n) :
    Tendsto (fun x : ℝ × ℝ => clean n k x.1 x.2)
      ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ))) (𝓝 (radiusSq n * coeff n)) := by
  have t : Tendsto (fun s => radiusSq n * ((smallSignal n k s - smallSignal n k 0)/s))
      (𝓝[>] (0:ℝ)) (𝓝 (radiusSq n * coeff n)) := by
    simpa only [zero_add,smul_eq_mul,div_eq_inv_mul] using
      (signalSlope hk).tendsto_slope_zero_right.const_mul (radiusSq n)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  change ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
    dist (clean n k s a) (radiusSq n * coeff n) < ε
  filter_upwards [Metric.tendsto_nhds.mp t _ (half_pos e)] with s hs
  have u := (((referenceLimit n k s).sub (referenceLimit n k 0)).div_const s).const_mul (radiusSq n)
  filter_upwards [Metric.tendsto_nhds.mp u _ (half_pos e)] with a ha
  exact lt_of_le_of_lt (dist_triangle _ (radiusSq n * ((smallSignal n k s - smallSignal n k 0)/s)) _)
    (by unfold clean; linarith only [ha,hs])

theorem simultaneous {n : ℕ} {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ k, k+1 < n →
      dist (clean n k s a) (radiusSq n * coeff n) < ε := by
  have t : ∀ᶠ x in (𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ)), ∀ k ∈ Finset.range (n-1),
      dist (clean n k x.1 x.2) (radiusSq n * coeff n) < ε := by
    apply (Finset.eventually_all _).mpr
    intro k h
    rw [Finset.mem_range] at h
    exact Metric.tendsto_nhds.mp (cleanLimit (k:=k) (n:=n) (by omega)) ε e
  change ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ k ∈ Finset.range (n-1),
    dist (clean n k s a) (radiusSq n * coeff n) < ε at t
  filter_upwards [t] with s z
  filter_upwards [z] with a h
  exact fun k hk => h k (Finset.mem_range.mpr (by omega))

end LeanNewton.Collective
end
