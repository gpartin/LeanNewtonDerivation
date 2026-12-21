import Companion.CollectiveReading
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


/-- The reference normalization is read from actual control matter.
The chi background may contain an arbitrary transverse signal. -/
theorem chargeReading {A : Patch} {i : CubicSite} (hi : i ∈ A)
    (s a : ℝ) (w : Sky) (b : Size) :
    (1/19:ℝ) * excess (skyRun A s a w b) (skyRun A s 0 w b) 0 i = a^2 * pitch i s := by
  simp [excess,skyRun,evolve,start,initial,shrink,cut,hi,charge,LeanGauge.Matter.charge,
    LeanGauge.Matter.cross,asState,Fin.sum_univ_succ,tuned,Complex.mul_im,Complex.mul_re]
  ring

theorem controlCharge (n : ℕ) {a : ℝ} (ha : 0 < a) (w : Sky) (b : Size) :
    let z := (1/19:ℝ) * excess (skyRun (patch n) 0 a w b) (skyRun (patch n) 0 0 w b)
      0 (diagonal n)
    z = a^2*S ∧ 0 < z := by
  have i : diagonal n ∈ patch n := reachMono (After.pair n) (Nat.zero_le _)
    (by simp [reach,After.pair,LightDeflection.Release.pairSet])
  dsimp only
  rw [chargeReading i,pitchZero]
  exact ⟨rfl,mul_pos (by positivity) positiveS⟩

/-- A transverse disturbance on the earlier layer and a radial
depression. Neither is prescribed on any future layer. -/
def pulse (u : CubicSite → ℂ) : Sky := ⟨u,fun _ => 0,fun _ => 1⟩

theorem nextAxial (A : Patch) (s a : ℝ) (u : CubicSite → ℂ) (b : Size)
    (i : CubicSite) :
    (skyRun A s a (pulse u) b 2).chi i 2 =
    (native A s a 2).chi i 2 + ↑b.2 * (history s 0).chi i 2 := by
  have e : start A s a (pulse u) b 1 = shrink a (initial A s 1) := by
    unfold start shrink
    dsimp only
    congr 1
    funext j l
    obtain ⟨v,w,_⟩ := gravityAxial s 1 j
    fin_cases l <;> simp [initial,cut,pulse,v,w]
  unfold skyRun native
  rw [e]
  simp only [evolve, advance,advanceRow]
  have z : (start A s a (pulse u) b 0).chi i 2 =
      (↑(1-b.2):ℂ) * (history s 0).chi i 2 := by simp [start,pulse,shrink,initial,cut]
  rw [z]
  have r : (shrink a (initial A s 0)).chi i 2 = (history s 0).chi i 2 := rfl
  rw [r]
  push_cast
  ring

theorem tilt : 0 < (LeanMetric.alpha ^ 2).re := by
  have h : 9/10 < LeanMetric.alpha.re := by
    change 9/10 < 1 - (1/19:ℝ)^2 * LeanMetric.massA LeanMetric.radius0 LeanMetric.pop0 / 2
    linarith only [LeanMetric.reference_data.2.2.2.2.2.1]
  have t := LeanMetric.norm_unit LeanMetric.reference_rotors.1
  rw [Complex.normSq_apply] at t
  rw [pow_two,Complex.mul_re]
  nlinarith only [h,t]

/-- At every site on the matched ambient history the axial magnitude
rises on the first *computed* layer even with a transverse disturbance. -/
theorem recovery (A : Patch) {s : ℝ} (h : Bath (history s)) (r : ∀ i, 0 < rad s i) (u : CubicSite → ℂ)
    {b : Size} (p : 0 < b.2) (i : CubicSite) :
    let q := skyRun A s 0 (pulse u) b
    Complex.normSq ((q 1).chi i 2) < Complex.normSq ((q 2).chi i 2) := by
  have old : (skyRun A s 0 (pulse u) b 1).chi i 2 = (history s 1).chi i 2 := by
    simp [skyRun,evolve,start,initial,shrink,cut]
  have u1 := LeanMetric.norm_unit LeanMetric.reference_rotors.1
  have ri := r i
  dsimp only
  rw [old,nextAxial,baseline _ h,clockMatch,clockMatch,clockMatch]
  simp only [axialC,pow_zero,pow_one,one_mul,← add_mul,map_mul,u1]
  have big : 1 < Complex.normSq (LeanMetric.alpha ^ 2 + ↑b.2) := by
    have t : Complex.normSq (LeanMetric.alpha ^ 2) = 1 := by rw [map_pow,u1,one_pow]
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,add_zero] at t ⊢
    nlinarith only [t,mul_pos p tilt,sq_nonneg b.2]
  simpa only [one_mul] using mul_lt_mul_of_pos_right big (show 0 < Complex.normSq (rad s i : ℂ) by rw [Complex.normSq_ofReal]; positivity)

end LeanNewton.Collective
end
