import Companion.BandBias
import Companion.ClockLoss
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

open private state_cont from Companion.WeakHistory
open private continuous_pair continuous_w from Companion.WeakFlow

/-- The whole local charge change factors, even where different currents
cancel in the center. No division by a zero amplitude is involved. -/
theorem local_factor (n k : ℕ) {s : ℝ} (h : Bath (history s)) (i : CubicSite) :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∀ a,
      weight n a s k i = weight n 1 s 0 i + a^2 * f (a^2) := by
  induction k with
  | zero => exact ⟨fun _ => 0, continuous_const, fun a => by rw [initial, mul_zero, add_zero]⟩
  | succ k ih =>
    obtain ⟨f,c,e⟩ := ih
    let u := fun z => responseState n s z k
    let g (d : C19Neighbor) (z : ℝ) := bilinear z (W (u z) i) (W (u z) (nb i d))
    have w (j) := continuous_w u j (state_cont n s k j)
    have v (d) : Continuous (g d) :=
      continuous_pair _ _ (w i) (w (nb i d))
    refine ⟨fun z => f z + (1/19)*∑ d, -2*c19Weight d*g d z, ?_, ?_⟩
    · have wsum : Continuous (fun z => ∑ d, -2*c19Weight d*g d z) := by
        apply continuous_finsetSum _
        intro d _
        exact continuous_const.mul (v d)
      exact c.add (continuous_const.mul wsum)
    intro a
    have r := excessStep (dressed_pair n a h) k i
    change weight n a s (k+1) i - weight n a s k i = _ at r
    have b : (∑ d, -2*c19Weight d*flow (q n a s (k+1)) i (nb i d)) =
        a^2 * ∑ d, -2*c19Weight d*g d (a^2) := by
      rw [live_state n a h k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [split_flow]
      exact mul_left_comm _ _ _
    rw [sub_eq_iff_eq_add.mp r, e, b]
    ring

def arm (n : ℕ) (i : CubicSite) := inwardChart i - inwardChart (outward (diagonal n))

def outside (n k : ℕ) := reach (pair n) k \ pair n

/-- Absolute leakage and its absolute first moment. -/
def escape (n : ℕ) (a s : ℝ) (k : ℕ) :=
  ∑ i ∈ outside n k, (1 + |arm n i|) * |weight n a s k i|

theorem off_launch (n : ℕ) {s : ℝ} (h : Bath (history s)) {i : CubicSite}
    (m : i ∉ pair n) : weight n 1 s 0 i = 0 := by
  obtain ⟨b,c⟩ := (dressed_pair n 1 h).support i m
  simp only [weight,excess,charge,LeanGauge.Matter.charge,asState,b.1,c.1,sub_self]

theorem off_support (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (k : ℕ)
    {i : CubicSite} (m : i ∉ reach (pair n) k) : weight n a s k i = 0 := by
  have b := dressed_pair n a h
  obtain ⟨x,y⟩ := footprint b.body b.background b.support k i m
  simp only [weight,excess,charge,LeanGauge.Matter.charge,asState,x.1,y.1,sub_self]

theorem local_cont (n k : ℕ) {s : ℝ} (h : Bath (history s)) (i : CubicSite) :
    Continuous (fun a => weight n a s k i) ∧ weight n 0 s k i = weight n 1 s 0 i := by
  obtain ⟨f,c,e⟩ := local_factor n k h i
  simp only [e, zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,and_true]
  fun_prop

def Confined (n N : ℕ) (s a ε : ℝ) : Prop :=
  ∀ k ≤ N, (∀ i ∈ pair n, 0 < weight n a s k i) ∧
    escape n a s k < ε * After.load n s ∧
    ∀ i ∉ reach (pair n) k, weight n a s k i = 0

/-- Any prescribed finite window, one neighborhood of amplitudes for the
entire window. Absolute leakage includes the chart lever arm of each site. -/
theorem confined_window (n N : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (init : ∀ i ∈ pair n, 0 < weight n 1 s 0 i)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝 0, Confined n N s a ε := by
  have one (k : ℕ) : ∀ᶠ a : ℝ in 𝓝 0, (∀ i ∈ pair n, 0 < weight n a s k i) ∧
      escape n a s k < ε * After.load n s := by
    apply Filter.Eventually.and
    · apply (Finset.eventually_all _).mpr
      intro i m
      apply (local_cont n k h i).1.continuousAt.eventually
      exact lt_mem_nhds ((init i m).trans_eq (local_cont n k h i).2.symm)
    · have z : escape n 0 s k = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [(local_cont n k h i).2,off_launch n h (Finset.mem_sdiff.mp hi).2,abs_zero,mul_zero]
      have c : Continuous (fun a => escape n a s k) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (local_cont n k h i).1.abs
      exact c.continuousAt.eventually (gt_mem_nhds (z.trans_lt (mul_pos he u)))
  filter_upwards [(Finset.eventually_all (Finset.range (N+1))).mpr (fun k _ => one k)] with a r
  intro k hk
  obtain ⟨p,b⟩ := r k (Finset.mem_range.mpr (by omega))
  exact ⟨p,b,fun _ m => off_support n h a k m⟩

end LeanNewton.Weak.Drift
end
