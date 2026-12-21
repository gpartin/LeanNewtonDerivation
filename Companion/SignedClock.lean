import Companion.JetShells
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def clockJ (k : ℕ) : Jet := ⟨A0^k*χref,-(A0^k)⟩

/-- Even if the outer spring touches the source, untouched axial chi
is the actual running clock. Its derivative needs no off-source rotor. -/
theorem exact_bath (n : ℕ) (hn : 0 < n) (i : CubicSite) (m : i ∉ expand (pair n)) :
    (jets n 2 i).c = (clockJ 3).radial (ker i) := by
  have e : (fun s => (responseState n s 0 2).chi i 2) =ᶠ[𝓝 0]
      fun s => A0^3*(rad s i:ℂ) := by
    filter_upwards [environment] with s hs
    have a : same (shrink 0 (history s 1)) (history s 1) i := by
      obtain ⟨u,v,p,q⟩ := gravityAxial s 1 i
      constructor <;> funext k <;> fin_cases k <;> simp [shrink,cut,u,v,p,q]
    have b (j) (h : j ∉ pair n) : same (shrink 0 (middle (pair n) s 1)) (history s 2) j := by
      obtain ⟨u,v,p,q⟩ := gravityAxial s 2 j
      constructor <;> funext k <;> fin_cases k <;>
        simp [shrink,cut,middle,h,u,v,p,q,clockMatch,axialC]
    have w := (locality (1/19) a (b _ (smaller m)) (fun d => b _ (around m d))).2
    rw [advance_cut,show (0:ℝ)^2 = 0 by norm_num] at w
    have free : Stage1.FreelyEvolves (1/19) (history s) := hs.1.free
    rw [← forced free 1] at w
    exact (congrFun w 2).trans (clockMatch 3 i s)
  have r : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
  have t := ((r.ofReal_comp.const_mul (A0^3)).congr_of_eventuallyEq e)
  have w := (jets_track n hn 2 i).2.1.eq
  rw [← w,Jet.atZero,t.deriv]
  have y : (responseState n 0 0 2).chi i 2 = A0^3*χref := by
    simpa [rad,radius] using e.self_of_nhds
  simp only [clockJ,Jet.radial,y,Complex.ofReal_neg]
  apply congrArg₂ Jet.mk
  · rfl
  ring

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
