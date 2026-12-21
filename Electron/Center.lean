import Electron.Skew
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

theorem axialControl (o : CubicSite) (s : ℝ) (m : ℕ) :
    ∀ i, axial (trial o 0 s m) i := by
  induction m using Nat.twoStepInduction with
  | zero => simp [trial,evolve,older,LightDeflection.Matter.before,axial]
  | one => simp [trial,evolve,newer,now,axial]
  | more m p q =>
    rw [forced (released o 0 s).1 m]
    exact axialStep p q

theorem sourceStill (o : CubicSite) (s : ℝ) (m : ℕ) (i k : CubicSite) :
    flow (trial o 0 s m) i k = 0 := by
  rw [flowArea,axialArea (axialControl o s m i)]
  simp

def siteMoment (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :=
  ((i j:ℝ) - o j) * weight o a s m i

/-- The sum includes bonds leaving the region of measurement. -/
def rate (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :=
  ((i j:ℝ) - o j) * ∑ d, 2*c19Weight d * flow (trial o a s (m+1)) i (nb i d)

theorem pointLaw (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :
    rate o a s m j i = 19 * (siteMoment o a s (m+1) j i - siteMoment o a s m j i) := by
  unfold rate siteMoment
  rw [← mul_sub,changeWeight]
  simp only [sourceStill,sub_zero]
  ring

def kick (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :=
  19 * (rate o a s (m+1) j i - rate o a s m j i)

def second (x : ℕ → ℝ) (m : ℕ) := 361 * (x (m+2) - 2*x (m+1) + x m)

theorem liveAcceleration (D : Patch) (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) :
    second (fun n => center D o a s n j) m = (∑ i ∈ D, kick o a s m j i) / total a := by
  simp only [second,center,kick,pointLaw,siteMoment,← Finset.mul_sum,Finset.sum_sub_distrib]
  ring

/-!
The exact motion bridge. This is a kinematic statement about the native
current, not a gravitational sign claim. Once the full directed C19 current
has a nonzero signed first moment, the normalized center necessarily moves.
-/

theorem centerAcceleration_ne_zero
    (D : Patch) (o : CubicSite) {a s : ℝ} (ha : a ≠ 0)
    (m : ℕ) (j : Fin 3)
    (hcurrent : ∑ i ∈ D, kick o a s m j i ≠ 0) :
    second (fun n => center D o a s n j) m ≠ 0 := by
  rw [liveAcceleration]
  exact div_ne_zero hcurrent (totalPos ha).ne'

theorem centerAcceleration_pos
    (D : Patch) (o : CubicSite) {a s : ℝ} (ha : a ≠ 0)
    (m : ℕ) (j : Fin 3)
    (hcurrent : 0 < ∑ i ∈ D, kick o a s m j i) :
    0 < second (fun n => center D o a s n j) m := by
  rw [liveAcceleration]
  exact div_pos hcurrent (totalPos ha)

theorem centerAcceleration_neg
    (D : Patch) (o : CubicSite) {a s : ℝ} (ha : a ≠ 0)
    (m : ℕ) (j : Fin 3)
    (hcurrent : ∑ i ∈ D, kick o a s m j i < 0) :
    second (fun n => center D o a s n j) m < 0 := by
  rw [liveAcceleration]
  exact div_neg_of_neg_of_pos hcurrent (totalPos ha)

/-!
Background sensitivity: at any fixed finite layer, the exact center
acceleration is a continuous function of the source/background parameter.
This does not assert an attraction sign; it says that a strict sign, once
proved at a particular background, persists under sufficiently small changes
of that background.
-/

theorem centerAcceleration_continuous
    (D : Patch) (o : CubicSite) (a : ℝ) (m : ℕ) (j : Fin 3) :
    Continuous (fun s : ℝ => second (fun n => center D o a s n j) m) := by
  unfold second center weight trial evolve
  fun_prop

theorem positive_background_stable
    (D : Patch) (o : CubicSite) (a : ℝ) (m : ℕ) (j : Fin 3)
    {s₀ : ℝ}
    (h₀ : 0 < second (fun n => center D o a s₀ n j) m) :
    ∀ᶠ s : ℝ in 𝓝 s₀,
      0 < second (fun n => center D o a s n j) m := by
  exact (centerAcceleration_continuous D o a m j).continuousAt.eventually
    (gt_mem_nhds h₀)

theorem negative_background_stable
    (D : Patch) (o : CubicSite) (a : ℝ) (m : ℕ) (j : Fin 3)
    {s₀ : ℝ}
    (h₀ : second (fun n => center D o a s₀ n j) m < 0) :
    ∀ᶠ s : ℝ in 𝓝 s₀,
      second (fun n => center D o a s n j) m < 0 := by
  exact (centerAcceleration_continuous D o a m j).continuousAt.eventually
    (lt_mem_nhds h₀)

theorem zero_background_centerAcceleration
    {D : Patch} {o : CubicSite} (hs : ∀ i ∈ D, flip o i ∈ D)
    (a : ℝ) (m : ℕ) (j : Fin 3) :
    second (fun n => center D o a 0 n j) m = 0 := by
  unfold second
  rw [noDrift hs a (m+2) j, noDrift hs a (m+1) j, noDrift hs a m j]
  ring

/-- These are summability and normalization requirements, with no sign
requirement on motion or sitewise excess. -/
def measurable (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) :=
  HasSum (weight o a s m) (total a) ∧ Summable (siteMoment o a s m j)

theorem early (o : CubicSite) (a : ℝ) {s : ℝ} (p : ∀ i, 0 ≤ pop s i) (j : Fin 3) :
    ∀ m ≤ 2, measurable o a s m j := by
  intro m hm
  have z : ∀ i, i ∉ region o → weight o a s m i = 0 := by
    intro i h
    interval_cases m
    · rw [launchWeight,ite_eq_right (outNe h)]
    · rw [stillWeight,ite_eq_right (outNe h)]
    · exact outside h p a
  constructor
  · have h : ∑ i ∈ region o, weight o a s m i = total a := by
      interval_cases m
      · simp [launchWeight,belongs]
      · simp [stillWeight,belongs]
      · exact conserved p a
    rw [← h]
    exact hasSum_sum_of_ne_finset_zero z
  · refine (hasSum_sum_of_ne_finset_zero (s:=region o) ?_).summable
    intro i hi
    rw [siteMoment,z i hi,mul_zero]

theorem wholeAcceleration (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3)
    (u : measurable o a s m j) (v : measurable o a s (m+1) j)
    (w : measurable o a s (m+2) j) :
    Summable (kick o a s m j) ∧
    second (fun n => full o a s n j) m = (∑' i, kick o a s m j i) / total a := by
  have f := ((w.2.hasSum.sub v.2.hasSum).mul_left 19).sub
    ((v.2.hasSum.sub u.2.hasSum).mul_left 19)
  have g := (f.mul_left 19).congr_fun (g:=kick o a s m j)
    (fun i => by simp only [kick,pointLaw])
  refine ⟨g.summable,?_⟩
  simp only [second,full,w.1.tsum_eq,v.1.tsum_eq,u.1.tsum_eq,g.tsum_eq,siteMoment]
  ring

end LeanNewton.Electron.Wave
end
