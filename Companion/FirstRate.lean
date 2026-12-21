import Companion.Reversal
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/-- Recover the first flux coefficient from the already proved release
response, undoing the conserved amount and the two time factors. -/
theorem first_flux_rate (n : ℕ) (hn : 0 < n) :
    deriv (base n) 0 = (fallScale 1 / χref * (2*bath*S)) * G n := by
  obtain ⟨e,u⟩ := radialLink (home n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have slope₁ := (sourceSlope e hi hj u 1).fun_mul
    ((loadContinuous _ hi).2.hasDerivAt.fun_add (loadContinuous _ hj).2.hasDerivAt)
  have eq : base n =ᶠ[𝓝 0] fun s => raw n 1 s * (dose (far n) s + dose (home n) s) := by
    filter_upwards [environment,dynamics e hi hj u 1 0, chargePair e (driveAt (home n) 0) 1,
      positiveDose hi,positiveDose hj] with s env m h p t
    have pos := add_pos p t
    have l : After.load n s = (dose (far n) s + dose (home n) s)/(1/19) := h
    have v : (track n 1 s 2-track n 1 s 1)/(1/19) = raw n 1 s/19 := by
      exact m.2.1.trans (congrArg (fun x : ℝ => x/19) m.2.2.symm)
    have f : flux n (R.trial (diagonal n) 1 s 2) = base n s := by
      simpa only [q,one_pow,one_mul] using first_flux n 1 env.1
    rw [distance n 1 env.1 1 (by decide),f,l] at v
    have z : 0 < dose (far n) s + dose (home n) s := pos
    field_simp at v
    linarith only [v]
  rw [(slope₁.congr_of_eventuallyEq eq).deriv,startingRest e hi hj u 1]
  simp only [dose,popZero,pitchZero,dclock,zero_mul,add_zero]
  change fallScale 1 * (c19SliceKernel (home n)/χref-c19SliceKernel (far n)/χref) *
    (bath*S+bath*S) = _ * (c19SliceKernel (home n)-c19SliceKernel (far n))
  ring

theorem first_bound (n : ℕ) (hn : 0 < n) :
    722 * deriv (base n) 0 ≤ 24.65 * G n := by
  have z : S ≤ 0.8032 := by nlinarith [Ssq,rangeU.2]
  rw [first_flux_rate n hn,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gap_pos n hn).le
  norm_num [fallScale,H,g,bath,Stage2.slope,w]
  linarith only [z]

end LeanNewton.Weak
end
