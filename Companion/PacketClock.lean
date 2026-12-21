import Companion.PacketLeading
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 300000

open LeanNewton.Weak LeanNewton.Weak.Drift

/-- A second material clock on the very same perturbed history.
Only the second and third coordinates of the original clock are swapped. -/
def other (n : ℕ) := c19SwapSite 1 (detector n)
def secondTick (n : ℕ) (a s : ℝ) (k : ℕ) :=
  (1/19:ℝ) * (V37CycleClockLoad.clock (q n a s k) (other n) / (χref/19))

theorem separation (n : ℕ) : Drift.arm n (other n) = 2*(n:ℝ)+1 := by
  have y : lateral (other n) = -(n:ℤ) - (n:ℤ) := by rfl
  have r := (radialLink (diagonal n)).2
  have z : lateral (diagonal n) = (n:ℤ) - (-(n:ℤ)) := by rfl
  unfold Drift.arm inwardChart
  unfold inwardChart at r
  rw [z] at r
  rw [y]
  push_cast at r ⊢
  linarith only [r]

theorem remote (n k : ℕ) (hk : k < 2*n) :
    other n ∉ reach (pair n) k := by
  intro m
  have b := Secular.reach_arm n k (other n) m
  rw [separation,abs_of_nonneg (by positivity)] at b
  have u : (k:ℝ) < 2*(n:ℝ) := by exact_mod_cast hk
  linarith only [b,u]

/-- The equality follows from finite propagation and symmetry of the
source kernel. The clock continues to evolve under the native equations. -/
theorem clock_control (n : ℕ) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < tick n 1 s 2 ∧ ∀ a : ℝ,
      tick n a s 1 = tick n 1 s 2 ∧ tick n a s 2 = tick n 1 s 2 ∧
      ∀ k < 2*n, secondTick n a s (k+1) = tick n 1 s 2 := by
  filter_upwards [clock_pair n 1,environment,point_histories] with s w env back
  obtain ⟨_,one,two,pos⟩ := w
  refine ⟨two.symm ▸ mul_pos (by norm_num) pos,?_⟩
  intro a
  have first : tick n a s 1 = tick n 1 s 1 := rfl
  refine ⟨first.trans (one.trans two.symm), first_tick n a s env.1,?_⟩
  intro k hk
  have b := dressed_pair n a env.1
  have eq := (footprint b.body b.background b.support k _ (remote n k hk)).2
  have read : V37CycleClockLoad.clock (q n a s (k+1)) (other n) =
      V37CycleClockLoad.clock (history s (k+1)) (other n) := by
    unfold V37CycleClockLoad.clock V37CycleClockLoad.y
    rw [eq.2]
  rw [secondTick,read,(back.2 _).2.1,other,c19_slice_kernel_swap,two]
  unfold rate
  ring

def observedSpeed (n : ℕ) (a s : ℝ) (k : ℕ) :=
  (track n a s (k+1) - track n a s k) / secondTick n a s (k+1)

def rebound (n : ℕ) (a s : ℝ) :=
  (observedSpeed n a s 3 - observedSpeed n a s 1) /
    (secondTick n a s 3 + secondTick n a s 4)

private theorem compare (x y z w t : ℝ) (ht : 0 < t) (d : 0 < y-x)
    (drop : (y-x)/20 < x-z) (up : 2*(y-x) < w-x) :
    (w-z)/t > 41/20 * ((y-x)/t) ∧ (z-y)/t < 0 ∧
    21/40 * (2*((y-x)/t-(x-x)/t)/(t+t)) <
      ((w-z)/t - (y-x)/t)/(t+t) := by
  have m : 41/20*((y-x)/t) < (w-z)/t := by
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right ht]
    linarith only [drop,up]
  refine ⟨m,div_neg_of_neg_of_pos (by linarith only [drop,d]) ht,?_⟩
  rw [sub_self,zero_div,sub_zero,← mul_div_assoc,div_lt_div_iff_of_pos_right (add_pos ht ht)]
  linarith only [m]

attribute [local irreducible] track tick secondTick

theorem measured_rebound (n : ℕ) (hn : 2 ≤ n) {s a ε η : ℝ} {N : ℕ}
    (j : Joint n 4 N s a ε η) (t : 0 < tick n 1 s 2)
    (one : tick n a s 1 = tick n 1 s 2) (two : tick n a s 2 = tick n 1 s 2)
    (read : ∀ k < 2*n, secondTick n a s (k+1) = tick n 1 s 2) :
    0 < observedSpeed n a s 1 ∧ observedSpeed n a s 2 < 0 ∧
    41/20 * observedSpeed n a s 1 < observedSpeed n a s 3 ∧
    21/40 * timed n a s < rebound n a s := by
  obtain ⟨_,_,_,_,rest,d,drop,_,up,_⟩ := j.1
  have b := compare _ _ _ _ _ t d drop (up 2 (by decide) (by decide))
  have r2 : secondTick n a s 2 = tick n 1 s 2 := read 1 (by omega)
  have r3 : secondTick n a s 3 = tick n 1 s 2 := read 2 (by omega)
  have r4 : secondTick n a s 4 = tick n 1 s 2 := read 3 (by omega)
  unfold rebound observedSpeed timed
  simp only [Nat.reduceAdd,r2,r3,r4,one,two,rest]
  exact ⟨div_pos d t,b.2.1,b.1,b.2.2⟩

def scaledRebound (n : ℕ) (s a : ℝ) :=
  (latticeRadius (diagonal n))^2 * (Real.sqrt 2 * rebound n a s) / (s*a^2)

/-- Same release and same substrate-built reference clock for both
velocity readings. Excludes the initial kick from the velocity change.
The scaled conclusion is a lower bound, not an asymptotic equality. -/
theorem joint_rebound (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Joint n 4 N s a ε η ∧
      (∀ k < 2*n, secondTick n a s (k+1) = tick n 1 s 2) ∧
      0 < tick n 1 s 2 ∧
      floorCoeff n * s * a^2 < signal n a s 1 ∧ signal n a s 1 < correction n a s 1 ∧
      0 < observedSpeed n a s 1 ∧ observedSpeed n a s 2 < 0 ∧
      41/20 * observedSpeed n a s 1 < observedSpeed n a s 3 ∧
      21/40 * timed n a s < rebound n a s ∧
      21/40 * (gravityScale - η) < scaledRebound n s a := by
  filter_upwards [eventually_ge_atTop (2:ℕ), common_six N he e] with n hn family
  filter_upwards [family,(clock_control n).filter_mono nhdsWithin_le_nhds,
    (leading_obstruction n hn ε he).2,self_mem_nhdsWithin] with s b c lead hs
  obtain ⟨d,hd,j⟩ := b
  filter_upwards [lead,self_mem_nhdsWithin,(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds]
    with a L ha lo
  have apos : 0 < a := ha
  have spos : 0 < s := hs
  have J := j a apos lo
  obtain ⟨one,two,agree⟩ := c.2 a
  obtain ⟨pos,neg,gain,acc⟩ := measured_rebound n hn J c.1 one two agree
  obtain ⟨_,_,_,low,loss,_⟩ := L
  refine ⟨J,agree,c.1,low,loss,pos,neg,gain,acc,?_⟩
  have err := (abs_lt.mp J.2.2.2.1).1
  have small : gravityScale - η < scaledFall n s a := by linarith only [err]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_left small (by norm_num : (0:ℝ) < 21/40)) ?_
  unfold scaledFall scaledRebound
  rw [← mul_div_assoc, mul_left_comm (21/40:ℝ) _ _,mul_left_comm (21/40:ℝ) _ _]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left acc.le (by positivity)) (sq_nonneg _)) (by positivity)

end LeanNewton.Packet
end
