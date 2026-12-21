import Companion.WeakHistory
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift

open private smooth_rows smooth_mid from Companion.Source
open private per_source from Companion.Symmetry

private theorem regular_response (n : ℕ) (hn : 0 < n) (k : ℕ) :
    regular (fun s => responseState n s 0 k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact orbitSmooth 1
  | one => exact smooth_mid n hn
  | more k hx hy =>
    simp only [responseState]
    exact smooth_rows _ _ hx hy

def component (n k : ℕ) (i : CubicSite) (b : Fin 3) (s : ℝ) :=
  W (responseState n s 0 k) i b

/-- Both endpoints vary. The area with index zero has an extra factor
of the squared transverse amplitude in the exact rescaling. -/
def bondRate (n k : ℕ) (i j : CubicSite) (b : Fin 3) :=
  (star (deriv (component n k i b) 0) * component n k j b 0 +
    star (component n k i b 0) * deriv (component n k j b) 0).im

def layerRate (n k : ℕ) :=
  ∑ i ∈ reach (pair n) (k+1), ∑ d,
    c19Weight d * rel i (nb i d) *
      (bondRate n k i (nb i d) 1 + bondRate n k i (nb i d) 2)

theorem layer_derivative (n : ℕ) (hn : 0 < n) (k : ℕ) :
    HasDerivAt (fun s => unitFlow n s 0 k) (layerRate n k / 722) 0 := by
  have d (i b) : DifferentiableAt ℝ (component n k i b) 0 :=
    areaSmooth (regular_response n hn k) i b
  unfold layerRate unitFlow
  dsimp only
  simp only [Finset.sum_div]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro v _
  let j := nb i v
  have t := ((localVariation (d i 1) (d j 1)).fun_add
    (localVariation (d i 2) (d j 2))).const_mul (c19Weight v * rel i j / 722)
  convert t using 1
  · funext s
    simp only [bilinear, component, j, rel, inwardChart,
      zero_mul, zero_add]
    ring
  · unfold bondRate
    dsimp only [j]
    ring

def rateSum (n N : ℕ) := ∑ k ∈ Finset.range N, layerRate n k

theorem sum_derivative (n : ℕ) (hn : 0 < n) (N : ℕ) :
    HasDerivAt (fun s => weakSum n s N 0) (rateSum n N / 722) 0 := by
  rw [rateSum,Finset.sum_div]
  exact HasDerivAt.fun_sum (fun k _ => layer_derivative n hn k)

private theorem weak_zero (n N : ℕ) (u : 0 < After.load n 0) :
    weakSum n 0 N 0 = 0 := by
  have h := normalized n environment.self_of_nhds.1 N
  simp only [unforced_stationary,sub_self,zero_div] at h
  have e := tendsto_nhds_unique h (tendsto_const_nhds (x := (0:ℝ)))
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right u.ne')).resolve_left (by norm_num)

def comparison (n : ℕ) (s z : ℝ) :=
  weakSum n s 4 z - 2 * weakSum n s 2 z

/-- The derivative is taken from the actual fields before comparing signs. -/
theorem comparison_limit (n : ℕ) (hn : 0 < n) (u : 0 < After.load n 0) :
    Tendsto (fun s => comparison n s 0 / s) (𝓝[>] 0)
      (𝓝 ((rateSum n 4 - 2 * rateSum n 2) / 722)) := by
  have h : HasDerivAt (fun s => comparison n s 0)
      (rateSum n 4 / 722 - 2 * (rateSum n 2 / 722)) 0 :=
    (sum_derivative n hn 4).fun_sub ((sum_derivative n hn 2).const_mul 2)
  have e : comparison n 0 0 = 0 := by simp [comparison,weak_zero n _ u]
  have v := per_source _ h.differentiableAt e
  rw [h.deriv] at v
  convert v using 2
  ring

/-- The one spatial estimate left to verify. -/
def positiveScore (n : ℕ) := 2 * rateSum n 2 < rateSum n 4

theorem fourth_inward (n : ℕ) (hn : 2 ≤ n) (score : positiveScore n)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧
      track n a s 0 < track n a s 2 ∧ track n a s 3 < track n a s 0 ∧
      2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0 := by
  obtain ⟨e,_⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n (by omega))
  have u : 0 < After.load n 0 := by
    rw [After.load,R.trial,LightDeflection.Release.trial,pair,LightDeflection.Release.pairSet,
      (chargePair e _ _).self_of_nhds]
    exact div_pos (add_pos (positiveDose hi).self_of_nhds (positiveDose hj).self_of_nhds)
      (by norm_num)
  have lim := comparison_limit n (by omega) u
  have z := div_pos (sub_pos.mpr score) (by norm_num : (0:ℝ) < 722)
  filter_upwards [lim.eventually (lt_mem_nhds z),self_mem_nhdsWithin,
    prepared n (by omega),overshoot n hn ε he] with s pos hs data o
  obtain ⟨h,_,_,l,_⟩ := data
  have g : 0 < comparison n s 0 := by
    simpa using (lt_div_iff₀ (show 0 < s from hs)).mp pos
  have c : Continuous (fun a : ℝ => comparison n s (a^2)) := by
    have y := sum_continuous n s
    unfold comparison
    fun_prop
  have small : ∀ᶠ a : ℝ in 𝓝 0, 0 < comparison n s (a^2) :=
    c.continuousAt.eventually (lt_mem_nhds (by simpa using g))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,o] with a t ha r
  obtain ⟨f,_,_,_,_,b,w,_,i,_,j⟩ := r
  refine ⟨f,b,w,i,j,?_⟩
  have pa : 0 < a := ha
  rw [factor_center n a h,factor_center n a h]
  have y := mul_lt_mul_of_pos_left (sub_pos.mp t) (show (0:ℝ) < 1/19*a^2 by positivity)
  rw [← mul_div_assoc,mul_left_comm (2:ℝ)]
  exact div_lt_div_of_pos_right y l

end Drift
end LeanNewton.Weak
end
