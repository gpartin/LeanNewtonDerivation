import Companion.CollectiveResponse
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 180000

open private square_rate from Companion.Differential


private theorem upSlope (f : ℝ → ℂ) {v y : ℂ} (b : HasDerivAt f v 0)
    (g : 0 < ns (f 0) v) (eq : Complex.normSq (f 0) = Complex.normSq y) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Complex.normSq y < Complex.normSq (f a) := by
  rw [← eq]
  have t := (square_rate f b).tendsto_slope_zero_right.eventually (lt_mem_nhds g)
  filter_upwards [t,self_mem_nhdsWithin] with a q ha
  have h : 0 < (Complex.normSq (f a) - Complex.normSq (f 0))/a := by
    simpa only [zero_add,smul_eq_mul,div_eq_inv_mul,Set.mem_Ioi] using q
  have pos := (lt_div_iff₀ (show 0 < a from ha)).mp h
  rw [zero_mul] at pos
  exact sub_pos.mp pos

private theorem derivTrial (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (i : CubicSite) :
    HasDerivAt (fun a => (skyRun A s a (pulse u) (sizeAt η a) 2).chi i 2)
      ((η:ℂ)*(history s 0).chi i 2) 0 := by
  let f (a : ℝ) := (skyRun A s a (pulse u) (sizeAt η a) 2).chi i 2
  have d := (Packet.centered_tangent (initial A s 0) (initial A s 1) i 2).2
  change HasDerivAt (fun a => (native A s a 2).chi i 2) (0:ℂ) 0 at d
  have b : HasDerivAt f ((η:ℂ)*(history s 0).chi i 2) 0 := by
    have ofR : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 0 := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
    have q := d.fun_add ((ofR.const_mul (η:ℂ)).mul_const ((history s 0).chi i 2))
    simp only [mul_one,zero_add] at q
    apply q.congr_of_eventuallyEq
    filter_upwards with a
    unfold f
    rw [nextAxial]
    simp only [sizeAt,Complex.ofReal_mul]
  exact b


private theorem axialRise (f : ℝ → ℂ) {r η : ℝ} (p : 0 < η) (ri : 0 < r)
    (df : HasDerivAt f ((η:ℂ)*↑r) 0)
    (z : f 0 = LeanMetric.alpha^2 * ↑r) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Complex.normSq (LeanMetric.alpha^1 * (r:ℂ)) < Complex.normSq (f a) := by
  apply upSlope f df
  · rw [z]
    have t : ns (LeanMetric.alpha^2 * ↑r) ((η:ℂ)*↑r) =
        2*(LeanMetric.alpha^2).re*(η*r^2) := by
      simp only [ns,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    rw [t]
    exact mul_pos (mul_pos (by norm_num) tilt) (mul_pos p (pow_pos ri _))
  · rw [z]
    simp only [map_pow,map_mul,LeanMetric.norm_unit LeanMetric.reference_rotors.1,one_pow]


private theorem zeroTrial (A : Patch) {s : ℝ} (h : Bath (history s)) (η : ℝ)
    (u : CubicSite → ℂ) (i : CubicSite) :
    (skyRun A s 0 (pulse u) (sizeAt η 0) 2).chi i 2 =
      LeanMetric.alpha^2 * (rad s i : ℂ) := by
  have eq : sizeAt η 0 = 0 := by ext <;> simp [sizeAt]
  rw [eq,zeroSky,baseline A h 2,clockMatch,axialC]

private theorem oneTrial (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (i : CubicSite) (a : ℝ) :
    (skyRun A s a (pulse u) (sizeAt η a) 1).chi i 2 = LeanMetric.alpha^1 * (rad s i : ℂ) := by
  have v : (skyRun A s a (pulse u) (sizeAt η a) 1).chi i 2 = (history s 1).chi i 2 := by
    simp [skyRun,evolve,start,initial,shrink,cut]
  exact v.trans (clockMatch 1 i s)


private theorem bothLayers (f g : ℝ → ℂ) {r η : ℝ} (p : 0 < η) (ri : 0 < r)
    (y : ℂ) (e : y = ↑r) (df : HasDerivAt f ((η:ℂ)*y) 0)
    (z : f 0 = LeanMetric.alpha^2 * ↑r)
    (o : ∀ a, g a = LeanMetric.alpha^1 * ↑r) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, Complex.normSq (g a) < Complex.normSq (f a) := by
  subst y
  filter_upwards [axialRise f p ri df z] with a t
  rw [o]
  exact t

/-- The radial recovery is an output at layer two. The entire trial,
including the prepared matter, is used here. -/
theorem recoveringTrial (A : Patch) {s η : ℝ} (h : Bath (history s))
    (p : 0 < η) (u : CubicSite → ℂ) (i : CubicSite) (ri : 0 < rad s i) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      let q := skyRun A s a (pulse u) (sizeAt η a)
      Complex.normSq ((q 1).chi i 2) < Complex.normSq ((q 2).chi i 2) := by
  have e : (history s 0).chi i 2 = ↑(rad s i) := by
    rw [clockMatch,axialC,pow_zero,one_mul]
  exact bothLayers
    (fun a => (skyRun A s a (pulse u) (sizeAt η a) 2).chi i 2)
    (fun a => (skyRun A s a (pulse u) (sizeAt η a) 1).chi i 2)
    p ri _ e (derivTrial A s η u i) (zeroTrial A h η u i) (oneTrial A s η u i)

end LeanNewton.Collective
end
