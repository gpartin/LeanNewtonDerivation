import Companion.FarMotion
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LeanNewton.After
open LeanNewton.Weak.Drift.Certificate.Cert

/-- A finite plateau with both sites and their entire causal neighborhood. -/
def patch (n : ℕ) := reach (pair n) (n-1)

theorem protectedPair {n k : ℕ} (hk : k < n) :
    safe (patch n) k (diagonal (n+1)) ∧ safe (patch n) k (diagonal n) := by
  have step (m : ℕ) : ∀ r, m+r < n → ∀ i ∈ reach (pair n) r, safe (patch n) m i := by
    induction m with
    | zero =>
      intro r h i hi
      exact ⟨reachMono (pair n) (show r ≤ n-1 by omega) hi,misses_source n r (by omega) i hi⟩
    | succ m ih =>
      intro r h i hi
      exact ⟨ih r (by omega) i hi, fun d => ih (r+1) (by omega) _ (oneMore hi d)⟩
  constructor <;> apply step k 0 (by omega) <;>
    simp [reach,pair,LightDeflection.Release.pairSet,Motion.next]

def coeff (n : ℕ) := localScale * (dclock (diagonal n) - dclock (diagonal (n+1)))

def gain := (Real.sqrt 2)^2 * (localScale / χref) * (1/(4*Real.pi*Real.sqrt 2))

theorem gain_pos : 0 < gain := by
  have gp : 0 < g := by norm_num [g,Stage2.slope]
  have u : 0 < U := by linarith [rangeU.1]
  unfold gain localScale LightDeflection.X H
  positivity

theorem inverseSquare :
    Tendsto (fun n => (latticeRadius (diagonal n))^2 * coeff n) atTop (𝓝 gain) := by
  apply (diagonal_gradient.const_mul ((Real.sqrt 2)^2 * (localScale / χref))).congr
  intro n
  rw [show latticeRadius (diagonal n) = (n:ℝ)*Real.sqrt 2 from LightDeflection.Release.radialSize n]
  unfold coeff dclock
  ring

/-- Positive orientation is outer to inner. The observable is a flow
increment per bond weight normalized by the weak matter charge. -/
def delta (e v : ResponseField) (n k : ℕ) (s : ℝ) :=
  probeLink e v (k+1) (diagonal (n+1)) (diagonal n) s -
  probeLink e v k (diagonal (n+1)) (diagonal n) s

theorem sustained {e v : ResponseField} {n : ℕ}
    (t : Tangent e v (patch n)) (k : ℕ) (hk : k+1 < n) :
    HasDerivAt (delta e v n k) (coeff n) 0 := by
  obtain ⟨u,w⟩ := protectedPair hk
  have d := (linkRate t u w).fun_sub (linkRate t u.1 w.1)
  convert d using 1
  · rfl
  unfold coeff
  push_cast
  ring

/-- A simultaneous statement for every difference on the very same plateau. -/
theorem collectiveLaw :
    0 < gain ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ e v, Tangent e v (patch n) ∧
      ∀ k : ℕ, k+1 < n → 0 < deriv (delta e v n k) 0 ∧
        |(latticeRadius (diagonal n))^2 * deriv (delta e v n k) 0 - gain| < ε := by
  refine ⟨gain_pos,fun ε he => ?_⟩
  filter_upwards [inverseSquare.eventually (lt_mem_nhds gain_pos),
    Metric.tendsto_nhds.mp inverseSquare ε he] with n p r
  obtain ⟨e,v,t⟩ := hasTangent (patch n)
  refine ⟨e,v,t,fun k hk => ?_⟩
  rw [(sustained t k hk).deriv]
  exact ⟨pos_of_mul_pos_right p (sq_nonneg _),by simpa only [Real.dist_eq] using r⟩

end LeanNewton.Collective
end
