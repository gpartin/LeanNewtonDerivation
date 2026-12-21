import Companion.RadiusAlgebra

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

/-- Support of the zero-amplitude response in the same free background.
The spring may touch the source. No off-source assumption is needed here. -/
theorem off_state (n : ℕ) {s : ℝ} (h : Bath (history s)) (k : ℕ) (i : CubicSite)
    (hi : i ∉ reach (pair n) (k-1)) :
    same (shrink 0 (responseState n s 0 k)) (history s (k+1)) i := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    obtain ⟨u,v,p,q⟩ := gravityAxial s 1 i
    constructor <;> funext j <;> fin_cases j <;> simp [responseState,shrink,cut,u,v,p,q]
  | one =>
    obtain ⟨u,v,p,q⟩ := gravityAxial s 2 i
    change i ∉ pair n at hi
    constructor <;> funext j <;> fin_cases j <;>
      simp [responseState,shrink,cut,middle,hi,u,v,p,q,clockMatch,axialC]
  | more k hx hy =>
    have sub : i ∉ reach (pair n) k := smaller (A := reach (pair n) k) hi
    have y := locality (1/19)
      (hx i (fun p => sub (reachMono (pair n) (by omega : k-1 ≤ k) p)))
      (hy i sub) (fun d => hy _ (around (A := reach (pair n) k) hi d))
    have free : Stage1.FreelyEvolves (1/19) (history s) := h.free
    rw [advance_cut, show (0:ℝ)^2 = 0 by norm_num, ← forced free (k+1)] at y
    exact y

theorem bath_outside (n : ℕ) (hn : 0 < n) (k : ℕ) (i : CubicSite)
    (m : i ∉ reach (pair n) k) :
    extra n (k+1) (clockJ (k+2)) i = zz := by
  have e : (fun s => (responseState n s 0 (k+1)).chi i 2) =ᶠ[𝓝 0]
      fun s => A0^(k+2)*(rad s i:ℂ) := by
    filter_upwards [environment] with s hs
    exact (congrFun (off_state n hs.1 (k+1) i m).2 2).trans (clockMatch (k+2) i s)
  have r : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
  have t := ((r.ofReal_comp.const_mul (A0^(k+2))).congr_of_eventuallyEq e)
  have w := (jets_track n hn (k+1) i).2.1.eq
  have y : (responseState n 0 0 (k+1)).chi i 2 = A0^(k+2)*χref := by
    simpa [rad,radius] using e.self_of_nhds
  rw [extra,← w,Jet.atZero,t.deriv]
  simp [clockJ,Jet.radial,y,Jet.sub,zz,baseJet]
  ring

theorem misses_source (n R : ℕ) (hn : R < n) (i : CubicSite)
    (hi : i ∈ reach (pair n) R) : i ≠ 0 := by
  have b (k : ℕ) (j : CubicSite) (h : j ∈ reach (pair n) k) :
      2 * (n:ℤ) - 2 * k ≤ lateral j := by
    induction k generalizing j with
    | zero =>
      simp only [reach,pair,LightDeflection.Release.pairSet,Finset.mem_insert,
        Finset.mem_singleton,Motion.next] at h
      rcases h with rfl|rfl <;> simp [lateral,diagonal] <;> omega
    | succ k ih =>
      rcases Finset.mem_union.mp h with m|m
      · have := ih j m
        omega
      obtain ⟨l,p,v⟩ := Finset.mem_biUnion.mp m
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp v
      have z := (show ∀ d : C19Neighbor, -2 ≤ c19Coord 1 d-c19Coord 2 d by decide) d
      have := ih l p
      simp only [lateral,stepAt] at this ⊢
      omega
  rintro rfl
  have := b R 0 hi
  simp [lateral] at this
  omega

end Drift.Certificate.Cert
end LeanNewton.Weak
end
