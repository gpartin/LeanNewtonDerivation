import Electron.Response
noncomputable section
namespace LeanNewton.Electron
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 400000

/-- Fixed construction at all distances. Only the endpoints and their
one-hop neighborhoods are occupied by the added transverse component. -/
def sites (n : ℕ) : Patch := expand {diagonal (n+1), diagonal n}
def packet (n : ℕ) : Shape := fun i => if i ∈ sites n then 1 else 0

theorem interior {n : ℕ} {i : CubicSite} (h : i ∈ ({diagonal (n+1),diagonal n} : Patch)) :
    flatAt (packet n) i := by
  have hi : i ∈ sites n := Finset.mem_union_left _ h
  exact ⟨ite_eq_left hi,fun d => ite_eq_left (oneMore h d)⟩

def first (n : ℕ) (a : ℝ) := responseAt (packet n) a (diagonal (n+1)) (diagonal n)

theorem slopeLaw {a : ℝ} (p : a ≠ 0) {n : ℕ} (hn : 0 < n) :
    HasDerivAt (first n a)
      (Complex.normSq (common a) * (fixedScale *
        (dclock (diagonal n) - dclock (diagonal (n+1))))) 0 ∧ first n a 0 = 0 := by
  obtain ⟨x,y⟩ := Collective.protectedPair hn
  have i : flatAt (packet n) (diagonal (n+1)) := interior (by simp)
  have j : flatAt (packet n) (diagonal n) := interior (by simp)
  refine ⟨firstSlope (safeOff x) (safeOff y) i j p,?_⟩
  rw [first,(firstStep (safeOff x) (safeOff y) i j p).eq_of_nhds]
  simp [LightDeflection.Matter.reading,skewPhase,uniform,turnZero,mul_comm]

def factor (a : ℝ) := Complex.normSq (common a) * fixedScale / localScale

theorem inverseSquare {a : ℝ} (p : a ≠ 0) :
    Tendsto (fun n => (latticeRadius (diagonal n))^2 * deriv (first n a) 0)
      atTop (𝓝 (factor a * Collective.gain)) := by
  refine (Collective.inverseSquare.const_mul (factor a)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(slopeLaw p hn).1.deriv,Collective.coeff,factor]
  field_simp [distinctScale.1.ne']

theorem fixedVersusTuned : 1 < factor 0 := by
  have z : Complex.normSq (common 0) = 1 := by
    simpa [common] using LeanMetric.norm_unit LeanMetric.reference_rotors.1
  rw [factor,z,one_mul,lt_div_iff₀ distinctScale.1,one_mul]
  exact distinctScale.2

private theorem rightward {f : ℝ → ℝ} {m : ℝ} (d : HasDerivAt f m 0) (b : f 0 = 0) (z : 0 < m) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < f s := by
  filter_upwards [d.tendsto_slope_zero_right.eventually (lt_mem_nhds z),self_mem_nhdsWithin] with s l y
  have w : 0 < f s / s := by
    simpa only [zero_add,b,sub_zero,smul_eq_mul,div_eq_inv_mul,Set.mem_Ioi] using l
  simpa only [zero_mul] using (lt_div_iff₀ (show 0 < s from y)).mp w

theorem inward :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < first n a s := by
  have c : Continuous (fun a => factor a) := by
    simp only [factor,common,Complex.normSq_apply]
    fun_prop
  filter_upwards [((c.tendsto 0).eventually (lt_mem_nhds fixedVersusTuned)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with a h v
  have p := (show 0 < a from v).ne'
  have t : 0 < factor a * Collective.gain :=
    mul_pos (lt_trans zero_lt_one h) Collective.gain_pos
  filter_upwards [(inverseSquare p).eventually (lt_mem_nhds t),eventually_gt_atTop 0] with n g r
  have z : 0 < deriv (first n a) 0 := pos_of_mul_pos_right g (sq_nonneg _)
  obtain ⟨d,b⟩ := slopeLaw p r
  rw [d.deriv] at z
  exact rightward d b z

end LeanNewton.Electron
end
