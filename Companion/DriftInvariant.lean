import Companion.DriftCone
import Companion.DriftRelease
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 220000
namespace Secular

/-- The natural number only bounds the summation domain. The two
committed field layers are the only inputs to the v40.5 update. -/
abbrev Frame := ℕ × Q × Q

def frame (n : ℕ) (a s : ℝ) (i : ℕ) : Frame :=
  (i, q n a s (i+1), q n a s (i+2))

def shift (y : Frame) : Frame :=
  (y.1+1, y.2.2, LightDeflection.Dynamic.advance (1/19) y.2.1 y.2.2)

def duration (n : ℕ) (y : Frame) :=
  (1/19:ℝ) * (V37CycleClockLoad.clock y.2.2 (detector n) / (χref/19))

def transport (n : ℕ) (s : ℝ) (y : Frame) :=
  8 * LightDeflection.Matter.drift (reach (pair n) (y.1+2)) inwardChart y.2.2 /
    (152 * After.load n s)

def velocity (n : ℕ) (s : ℝ) (y : Frame) := transport n s y / duration n y

theorem next_frame (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (i : ℕ) :
    frame n a s (i+1) = shift (frame n a s i) := by
  have w : q n a s (i+1+2) =
      LightDeflection.Dynamic.advance (1/19) (q n a s (i+1)) (q n a s (i+2)) :=
    forced (dressed_pair n a h).body (i+1)
  unfold frame shift
  rw [w]

theorem from_fields (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (i : ℕ) :
    transport n s (frame n a s i) = flow n a s i ∧
    velocity n s (frame n a s i) = After.speed n a s (i+1) := by
  have move : transport n s (frame n a s i) = flow n a s i := by
    rw [flow,full_current]
    rfl
  refine ⟨move,?_⟩
  rw [velocity,move,flow_eq n h u]
  rfl

/-- A one-step state inequality can handle a nonuniform inward pull.
The proposed lower acceleration g is a test of the free solution only.
It never enters shift. B is paid once per window, regardless of length. -/
def impulse (n : ℕ) (a s : ℝ) (g : Frame → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, g (frame n a s i) * tick n a s (i+3)

theorem frame_tick (n : ℕ) (a s : ℝ) (i : ℕ) :
    duration n (frame n a s i) = tick n a s (i+2) := rfl

attribute [local irreducible] frame shift duration velocity After.speed tick impulse

/-- Telescoping the state inequality retains the exact endpoint
correction. g is a proposed bound on the response, never a force. -/
theorem balance (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (P : Frame → Prop) (f g : Frame → ℝ)
    (init : P (frame n a s 0)) (closed : ∀ y, P y → P (shift y))
    (step : ∀ y, P y → g y * duration n (shift y) + f (shift y) - f y ≤
      velocity n s (shift y) - velocity n s y) :
    (∀ i, P (frame n a s i)) ∧
    Monotone (fun i => After.speed n a s (i+1) - f (frame n a s i) - impulse n a s g i) := by
  have ok (i) : P (frame n a s i) := by
    induction i with
    | zero => exact init
    | succ i ih => rw [next_frame n h]; exact closed _ ih
  refine ⟨ok,monotone_nat_of_le_succ ?_⟩
  intro i
  have d := step _ (ok i)
  rw [← next_frame n h, (from_fields n h u a (i+1)).2,
    (from_fields n h u a i).2, frame_tick] at d
  have eq : impulse n a s g (i+1) = impulse n a s g i +
      g (frame n a s i) * tick n a s (i+1+2) := by
    unfold impulse
    exact Finset.sum_range_succ _ i
  change After.speed n a s (i+1) - f (frame n a s i) - impulse n a s g i ≤
    After.speed n a s (i+1+1) - f (frame n a s (i+1)) - impulse n a s g (i+1)
  rw [eq]
  linarith only [d]

theorem field_rule (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a B : ℝ) (P : Frame → Prop) (f g : Frame → ℝ)
    (init : P (frame n a s 0)) (closed : ∀ y, P y → P (shift y))
    (clock : ∀ y, P y → 0 < duration n y)
    (bound : ∀ y, P y → 0 ≤ f y ∧ f y ≤ B)
    (step : ∀ y, P y → g y * duration n (shift y) + f (shift y) - f y ≤
      velocity n s (shift y) - velocity n s y) :
    (∀ i, 0 < tick n a s (i+2)) ∧
    ∀ i j, i ≤ j → impulse n a s g j - impulse n a s g i - B ≤
      After.speed n a s (j+1) - After.speed n a s (i+1) := by
  obtain ⟨ok,mono⟩ := balance n h u a P f g init closed step
  refine ⟨fun i => ?_,?_⟩
  · rw [← frame_tick]
    exact clock _ (ok i)
  intro i j le
  have d := mono le
  change After.speed n a s (i+1) - f (frame n a s i) - impulse n a s g i ≤
    After.speed n a s (j+1) - f (frame n a s j) - impulse n a s g j at d
  linarith only [d,(bound _ (ok i)).2,(bound _ (ok j)).1]

/-- If the oscillatory correction is at the same phase at both
endpoints, even a very small positive integrated pull gives a strict
gain in inward velocity. No constant lower acceleration is required. -/
theorem phase_gain (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (P : Frame → Prop) (f g : Frame → ℝ)
    (init : P (frame n a s 0)) (closed : ∀ y, P y → P (shift y))
    (clock : ∀ y, P y → 0 < duration n y)
    (step : ∀ y, P y → g y * duration n (shift y) + f (shift y) - f y ≤
      velocity n s (shift y) - velocity n s y)
    (p r : ℕ) (le : p ≤ r) (matchPhase : f (frame n a s p) ≤ f (frame n a s r))
    (positive : impulse n a s g p < impulse n a s g r) :
    0 < tick n a s (p+2) ∧ 0 < tick n a s (r+2) ∧
    After.speed n a s (p+1) < After.speed n a s (r+1) := by
  obtain ⟨ok,mono⟩ := balance n h u a P f g init closed step
  rw [← frame_tick n a s p,← frame_tick n a s r]
  refine ⟨clock _ (ok p),clock _ (ok r),?_⟩
  have d := mono le
  change After.speed n a s (p+1) - f (frame n a s p) - impulse n a s g p ≤
    After.speed n a s (r+1) - f (frame n a s r) - impulse n a s g r at d
  linarith only [d,positive,matchPhase]

/-- A state certificate suffices at every return to the same correction
level. Gains may tend to zero. This does not assume a fixed period,
a uniform acceleration floor or any computed layer values. -/
theorem advancing_turns (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (P : Frame → Prop) (f g : Frame → ℝ)
    (init : P (frame n a s 0)) (closed : ∀ y, P y → P (shift y))
    (clock : ∀ y, P y → 0 < duration n y)
    (step : ∀ y, P y → g y * duration n (shift y) + f (shift y) - f y ≤
      velocity n s (shift y) - velocity n s y)
    (positive : ∀ y, P y → 0 < g y)
    (turn : ℕ → ℕ) (later : StrictMono turn)
    (cancel : ∀ i, f (frame n a s (turn i)) = f (frame n a s (turn (i+1)))) :
    StrictMono (fun i => After.speed n a s (turn i + 1)) := by
  have ok (i) : P (frame n a s i) := by
    induction i with
    | zero => exact init
    | succ i ih => rw [next_frame n h]; exact closed _ ih
  have inc : StrictMono (impulse n a s g) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have t := clock _ (ok (i+1))
    rw [frame_tick] at t
    unfold impulse
    rw [Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (mul_pos (positive _ (ok i)) t)
  apply strictMono_nat_of_lt_succ
  intro i
  have r := later (Nat.lt_succ_self i)
  exact (phase_gain n h u a P f g init closed clock step _ _ r.le
    (cancel i).le (inc r)).2.2

end Secular
end LeanNewton.Weak.Drift
end
