import Companion.CollectiveJoint
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


private theorem emptyStart (A : Patch) (s a : ℝ) (w : Sky) (b : Size) :
    skyRun A s 0 w b = skyRun ∅ s a w b := by
  have h (m) : start A s 0 w b m = start ∅ s a w b m := by
    have eq {x y : Q} (p : x.psi = y.psi) (c : x.chi = y.chi) : x=y := by
      cases x; cases y; congr
    apply eq
    · funext i j; fin_cases j <;> simp [start,shrink,cut,initial]
    rfl
  unfold skyRun
  rw [h,h]

private theorem silentEmpty {s : ℝ} (h : Bath (history s)) (i j : CubicSite) (k : ℕ) :
    raw ∅ i j k s 0 = 0 := by
  apply tendsto_nhds_unique (normalized i j k s)
  have z (a : ℝ) : native ∅ s a k = history s k := by
    have e := emptyStart ∅ s a (pulse 0) 0
    rw [zeroSky,zeroSky] at e
    rw [← e,baseline _ h]
  simp only [z,flowArea,axialArea (h.axis k i)]
  simp

theorem skyLimit (n k : ℕ) (η : ℝ) (u : CubicSite → ℂ) :
    ∀ᶠ s : ℝ in 𝓝 0, Tendsto (fun a => net n k s a (pulse u) (sizeAt η a))
      (𝓝[>] 0) (𝓝 (smallSignal n k s)) := by
  filter_upwards [environment,clockBase n 0 (pulse u),clockBase n (k+1) (pulse u)]
    with s env r t
  have b := onLimit ∅ n k s η u
  rw [silentEmpty env.1,silentEmpty env.1,sub_zero] at b
  have f : Tendsto (sizeAt η) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (sizeAt η) := by unfold sizeAt; fun_prop
    simpa [sizeAt] using! (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have d (m) : Tendsto (fun a => clock n m s (pulse u) (sizeAt η a)) (𝓝[>] 0)
      (𝓝 (clock n m s (pulse u) 0)) := (clockContinuous n m s (pulse u)).continuousAt.tendsto.comp f
  have z := ((onLimit (patch n) n k s η u).sub b).mul ((d 0).div (d (k+1)) t.2.ne')
  rw [sub_zero,r.1.trans t.1.symm,div_self t.2.ne',mul_one] at z
  apply z.congr
  intro a
  rw [net,emptyStart (patch n) s a,sub_div]
  rfl

end LeanNewton.Collective
end
