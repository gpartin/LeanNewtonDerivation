import Electron.LimitBound
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- One fixed release, observed for t native intervals. -/
def mean (o : CubicSite) (a s : ℝ) (t : ℕ) := net o a s t / t

def recorded (o : CubicSite) (a s : ℝ) (t : ℕ) :=
  ∀ m < t, window o a s m

/-- A lower bound on the native disturbance required to sustain a
specified mean, without presupposing a time-uniform bound. -/
theorem cost (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) {t : ℕ} (ht : 0 < t)
    (h : recorded o a s t) {P : ℝ} (p : HasSum (intensity (trial o a s (t+1))) P)
    {g : ℝ} (e : g ≤ mean o a s t) :
    19 * total a * g * t ≤ 10 * P := by
  have z := (le_div_iff₀ (show (0:ℝ) < t by exact_mod_cast ht)).mp e
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (z.trans (le_abs_self _))
    (mul_pos (by norm_num) (totalPos ha)).le).trans (finiteBudget o ha s t h p)

theorem meanBound (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ) (t : ℕ)
    (h : recorded o a s t) {P : ℝ} (p : HasSum (intensity (trial o a s (t+1))) P) :
    |mean o a s t| ≤ (10/(19*total a)) * (P/t) := by
  have b := finiteBudget o ha s t h p
  have z : |net o a s t| ≤ 10 * P / (19 * total a) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) (totalPos ha)),mul_comm]
    exact b
  rw [mean,abs_div,abs_of_nonneg (show (0:ℝ) ≤ t from Nat.cast_nonneg _)]
  apply (div_le_div_of_nonneg_right z (Nat.cast_nonneg t)).trans
  exact le_of_eq (by ring)

/-- A fixed release cannot maintain nonzero long-time mean acceleration
if its integrated squared area grows sublinearly. Spreading is permitted. -/
theorem sublinearZero (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ)
    (h : ∀ t, recorded o a s t) {P : ℕ → ℝ}
    (p : ∀ t, HasSum (intensity (trial o a s (t+1))) (P t))
    (r : Tendsto (fun t : ℕ => P t / t) atTop (𝓝 0)) :
    Tendsto (mean o a s) atTop (𝓝 0) := by
  have z := r.const_mul (10/(19*total a))
  rw [mul_zero] at z
  have y := z.neg
  rw [neg_zero] at y
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' y z
    (Eventually.of_forall fun t => (abs_le.mp (meanBound o ha s t (h t) (p t))).1)
    (Eventually.of_forall fun t => (abs_le.mp (meanBound o ha s t (h t) (p t))).2)

def boundedArea (o : CubicSite) (a s : ℝ) :=
  ∃ B : ℝ, ∀ t : ℕ, ∃ P : ℝ, HasSum (intensity (trial o a s (t+1))) P ∧ P ≤ B

theorem boundedZero (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ)
    (h : ∀ t, recorded o a s t) (b : boundedArea o a s) :
    Tendsto (mean o a s) atTop (𝓝 0) := by
  obtain ⟨B,r⟩ := b
  choose P p u using r
  apply sublinearZero o ha s h p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=B)).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
  · apply Eventually.of_forall
    intro t
    have pos : 0 ≤ P t := by
      rw [← (p t).tsum_eq]
      exact tsum_nonneg (fun i => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _))
    exact div_nonneg pos (Nat.cast_nonneg t)
  · exact Eventually.of_forall fun t => div_le_div_of_nonneg_right (u t) (Nat.cast_nonneg t)

theorem noPersistentMean (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ)
    (h : ∀ t, recorded o a s t) (b : boundedArea o a s) {g : ℝ} (hg : 0 < g) :
    ¬ ∀ᶠ t in atTop, g ≤ mean o a s t := by
  intro r
  exact hg.not_ge (ge_of_tendsto (boundedZero o ha s h b) r)

/-- The test uses a positive source and positive initial separation. -/
theorem noFixedInverseSquare {n : ℕ} (hn : 0 < n) {a s K : ℝ}
    (ha : a ≠ 0) (hs : 0 < s) (hk : 0 < K)
    (h : ∀ t, recorded (diagonal n) a s t) (b : boundedArea (diagonal n) a s) :
    ¬ ∀ᶠ t in atTop, K * s / (n:ℝ)^2 ≤ mean (diagonal n) a s t :=
  noPersistentMean _ ha _ h b (by positivity)

/-!
This is the corresponding necessary-condition statement without selecting a
particular inverse-square coefficient. It is the strongest unconditional
long-time result available from the current native budget: a fixed release
with a positive sustained mean acceleration cannot have bounded integrated
area intensity. This is an obstruction to proving persistent attraction from
the present assumptions alone, not a replacement force law.
-/
theorem sustainedAcceleration_requires_unboundedArea
    (o : CubicSite) {a : ℝ} (ha : a ≠ 0) (s : ℝ)
    (h : ∀ t, recorded o a s t) {g : ℝ} (hg : 0 < g)
    (hsustain : ∀ᶠ t in atTop, g ≤ mean o a s t) :
    ¬ boundedArea o a s := by
  intro hb
  exact (noPersistentMean o ha s h hb hg) hsustain

end LeanNewton.Electron.Wave
end
