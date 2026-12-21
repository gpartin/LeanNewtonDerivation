import Electron.Epoch
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- The Green function enters only on the comparison side. -/
def grad (n : ℕ) := c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+1))

def green := 1 / (4*Real.pi*Real.sqrt 2)

theorem greenPos : 0 < green := by unfold green; positivity

theorem greenLimit :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * grad n) atTop (𝓝 green) := diagonal_gradient

/-- This ratio uses the final live layer, without summing a history
of accelerations. The amplitude and source can vary with distance. -/
def responseRatio (n : ℕ) (a s : ℝ) (t : ℕ) :=
  ((∑' i, 19 * momentumSite (diagonal n) a s t i) / total a / t / s) / grad n

def scaledMean (n : ℕ) (a s : ℝ) (t : ℕ) :=
  (n:ℝ)^2 * (net (diagonal n) a s t / t / s)

def admissible (n : ℕ) (a s : ℝ) (t : ℕ) :=
  a ≠ 0 ∧ 0 < s ∧ 0 < t ∧ ∀ k < t, window (diagonal n) a s k

theorem ratioLaw {n t : ℕ} {a s : ℝ} (h : admissible n a s t) (p : 0 < grad n) :
    scaledMean n a s t = ((n:ℝ)^2 * grad n) * responseRatio n a s t := by
  rw [scaledMean,responseRatio,(accumulated _ h.1 _ _ h.2.2.2).tsum_eq,
    mul_div_cancel_right₀ _ (totalPos h.1).ne',mul_assoc,mul_div_cancel₀ _ p.ne']

/-- Along any admissible family of time windows, inverse square scaling
of the mean acceleration per source strength is equivalent to a limit
of normalized mixed current. Neither convergence nor sign is assumed
by the native update. Radius here is in diagonal links. -/
theorem comparison {a s : ℕ → ℝ} {t : ℕ → ℕ} (k : ℝ)
    (h : ∀ᶠ n in atTop, admissible n (a n) (s n) (t n)) :
    Tendsto (fun n => scaledMean n (a n) (s n) (t n)) atTop (𝓝 (green*k)) ↔
    Tendsto (fun n => responseRatio n (a n) (s n) (t n)) atTop (𝓝 k) := by
  have g := greenLimit.eventually (lt_mem_nhds greenPos)
  constructor
  · intro l
    have q := l.div greenLimit greenPos.ne'
    rw [mul_div_cancel_left₀ _ greenPos.ne'] at q
    apply q.congr'
    filter_upwards [g,h] with n p v
    change 0 < (n:ℝ)^2 * grad n at p
    simp only [Pi.div_apply]
    rw [ratioLaw v (pos_of_mul_pos_right p (sq_nonneg _)),mul_div_cancel_left₀ _ p.ne']
  · intro l
    apply (greenLimit.mul l).congr'
    filter_upwards [g,h] with n p v
    exact (ratioLaw v (pos_of_mul_pos_right p (sq_nonneg _))).symm

end LeanNewton.Electron.Wave
end
