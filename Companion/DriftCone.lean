import Companion.DriftLaw
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 250000
namespace Secular

/-- One C19 step changes the diagonal coordinate by at most one.
This is support geometry, independent of the amplitude or phase. -/
theorem reach_arm (n k : ℕ) (i : CubicSite) (hi : i ∈ reach (pair n) k) :
    |arm n i| ≤ (k : ℝ) + 1 := by
  induction k generalizing i with
  | zero =>
    simp only [reach,pair,LightDeflection.Release.pairSet,Finset.mem_insert,
      Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [arm]
    · simp [arm,(radialLink (diagonal n)).2]
  | succ k ih =>
    rw [reach,expand,Finset.mem_union] at hi
    rw [Nat.cast_succ]
    rcases hi with old | fresh
    · exact (ih i old).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨j,hj,b⟩ := Finset.mem_biUnion.mp fresh
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp b
    have x : |LightDeflection.Dynamic.skew d| ≤ 2 :=
      (show ∀ t, |LightDeflection.Dynamic.skew t| ≤ 2 by decide) d
    have y : |(LightDeflection.Dynamic.skew d : ℝ)| ≤ 2 := by exact_mod_cast x
    have base := abs_le.mp (ih j hj)
    unfold arm inwardChart at base ⊢
    rw [lateralStep,Int.cast_add]
    obtain ⟨l,r⟩ := abs_le.mp y
    exact abs_le.mpr ⟨by linarith only [base.1,r],by linarith only [base.2,l]⟩

/-- Includes both signs of the excess, including the entire exterior. -/
def variation (n : ℕ) (a s : ℝ) (k : ℕ) :=
  ∑ i ∈ reach (pair n) k, |weight n a s k i|

theorem positive_total (n : ℕ) {s : ℝ} (h : Bath (history s))
    (a : ℝ) (k : ℕ) (pos : ∀ i ∈ reach (pair n) k, 0 ≤ weight n a s k i) :
    variation n a s k = After.load n s := by
  have e := bodyConserved (dressed_pair n a h) (n:=k) (le_refl _)
  simp only [LightDeflection.Matter.moment,one_mul] at e
  change (∑ i ∈ reach (pair n) k, weight n a s k i) = ∑ i ∈ pair n, weight n a s 0 i at e
  rw [initial n a s] at e
  have r : variation n a s k = ∑ i ∈ reach (pair n) k, weight n a s k i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (pos i hi)
  rw [r]
  simpa only [After.load,amount,LightDeflection.Matter.moment,one_mul,weight,q] using e

def relative (n : ℕ) (a s : ℝ) (k : ℕ) :=
  track n a s k - inwardChart (outward (diagonal n))

theorem cone (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (k : ℕ) :
    |relative n a s k| * After.load n s ≤ ((k : ℝ) + 1) * variation n a s k := by
  have m : track n a s k * After.load n s =
      LightDeflection.Matter.moment (reach (pair n) k) inwardChart (q n a s) (history s) k :=
    div_mul_cancel₀ _ u.ne'
  have norm (x : ℝ) : |x| * After.load n s = |x * After.load n s| := by rw [abs_mul, abs_of_pos u]
  rw [norm, relative, sub_mul, m, ← arms n h a k,
    variation,Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (reach_arm n k i hi) (abs_nonneg _)

/-- Exact discrete integration. Using the end of each time interval
gives a lower bound by the continuous quadratic, even with uneven ticks.
Only windows starting at zero are needed for this obstruction. -/
theorem quadratic {X T V : ℕ → ℝ} {g C : ℝ} (hg : 0 < g) (z : T 0 = 0)
    (mono : ∀ i, T i ≤ T (i+1))
    (vel : ∀ i, X (i+1) - X i = V i * (T (i+1) - T i))
    (acc : ∀ i, g * T (i+1) - C ≤ V i) (k : ℕ) :
    g / 2 * T k ^ 2 - C * T k ≤ X k - X 0 := by
  induction k with
  | zero => simp [z]
  | succ k ih =>
    have w := mul_le_mul_of_nonneg_right (acc k) (sub_nonneg.mpr (mono k))
    have r := mul_nonneg hg.le (sq_nonneg (T (k+1) - T k))
    linarith only [w,r,ih,vel k]

/-- Even outward rebounds are allowed. A positive mean acceleration
forces arbitrarily high speed, hence eventually breaks every linear
position bound in elapsed clock time. -/
theorem beyond_linear {X T V : ℕ → ℝ} {g C : ℝ} (hg : 0 < g) (z : T 0 = 0)
    (mono : ∀ i, T i ≤ T (i+1))
    (vel : ∀ i, X (i+1) - X i = V i * (T (i+1) - T i))
    (acc : ∀ i, g * T (i+1) - C ≤ V i)
    (runs : Tendsto T atTop atTop) (A D : ℝ) :
    ∀ᶠ k in atTop, A * T k + D < X k := by
  filter_upwards [runs.eventually (eventually_gt_atTop (1:ℝ)),
    runs.eventually (eventually_gt_atTop ((C + A + |D - X 0|) / (g / 2)))] with k one big
  have r := (div_lt_iff₀ (by positivity : 0 < g / 2)).mp big
  have p := mul_lt_mul_of_pos_right r (show 0 < T k by linarith only [one])
  have q := mul_le_mul_of_nonneg_left one.le (abs_nonneg (D - X 0))
  linarith only [quadratic hg z mono vel acc k,p,q,le_abs_self (D - X 0)]

/-- For the same free history, sustained positive acceleration would
require the sum of absolute excesses to diverge relative to the conserved
total, even if the probe is allowed to leave its launch pair. The clock
may fluctuate but must have a positive lower average rate. -/
theorem acceleration_cost (n : ℕ) {a s g B c : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (hg : 0 < g) (hc : 0 < c)
    (ticks : ∀ i, 0 < tick n a s (i+2))
    (pace : ∀ k : ℕ, c * k ≤ time n a s k)
    (law : LowerRate (fun i => After.speed n a s (i+1)) (fun i => time n a s (i+1)) g B)
    (M : ℝ) (hm : 0 ≤ M) :
    ∀ᶠ k in atTop, M * After.load n s < variation n a s (k+1) := by
  let T := time n a s
  let X := fun i => track n a s (i+1)
  let V := fun i => After.speed n a s (i+1)
  let o := inwardChart (outward (diagonal n))
  have z : T 0 = 0 := by simp [T,time]
  have inc (i) : T (i+1) = T i + tick n a s (i+2) := Finset.sum_range_succ _ _
  have mono (i) : T i ≤ T (i+1) := by
    rw [inc]
    exact le_add_of_nonneg_right (ticks i).le
  have vel (i) : X (i+1) - X i = V i * (T (i+1) - T i) := by
    rw [inc,add_sub_cancel_left]
    exact (div_mul_cancel₀ _ (ticks i).ne').symm
  have acc (i) : g * T (i+1) - (g * T 1 + B - V 0) ≤ V i := by
    have d : g * (T (i+1) - T 1) - B ≤ V i - V 0 := law 0 i (Nat.zero_le _)
    linarith only [d]
  have runs : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨m,lt⟩ := exists_nat_gt (b / c)
    filter_upwards [eventually_ge_atTop m] with k hk
    exact ((div_lt_iff₀' hc).mp (lt.trans_le (Nat.cast_le.mpr hk))).le.trans (pace k)
  filter_upwards [beyond_linear hg z mono vel acc runs (M / c) (o + 2*M)] with k big
  have sc : M * (k : ℝ) ≤ M / c * T k := by
    calc
      _ = M / c * (c * k) := by rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (pace k) (div_nonneg hm hc.le)
  have lo : (((k+1:ℕ) : ℝ) + 1) * M < relative n a s (k+1) := by
    change _ < X k - o
    rw [Nat.cast_succ]
    linarith only [sc,big]
  have hi := (mul_lt_mul_of_pos_right (lo.trans_le (le_abs_self _)) u).trans_le
    (cone n h u a (k+1))
  rw [mul_assoc] at hi
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < ((k+1:ℕ) : ℝ) + 1)).mp hi

theorem nonnegative_obstruction (n : ℕ) {a s g B c : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (hg : 0 < g) (hc : 0 < c)
    (ticks : ∀ i, 0 < tick n a s (i+2))
    (pace : ∀ k : ℕ, c * k ≤ time n a s k)
    (pos : ∀ k, ∀ i ∈ reach (pair n) k, 0 ≤ weight n a s k i) :
    ¬ LowerRate (fun i => After.speed n a s (i+1)) (fun i => time n a s (i+1)) g B := by
  intro law
  obtain ⟨k,more⟩ := (acceleration_cost n h u hg hc ticks pace law 1 zero_le_one).exists
  rw [one_mul,positive_total n h a (k+1) (pos _)] at more
  exact lt_irrefl _ more

end Secular
end LeanNewton.Weak.Drift
end
