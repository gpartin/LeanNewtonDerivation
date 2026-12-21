import Companion.RemoveBath
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

/-- The axial chi background remains differentiable even at the
source. No differentiability of the matter rotor there is required. -/
theorem unmarked (n : ℕ) (i : CubicSite) (m : i ∉ pair n) :
    (jets n 1 i).c = bath2.radial (ker i) := by
  have r : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
  have h : HasDerivAt (mc 0 i) ((ker i:ℂ)*mc1 0) 0 := by
    convert r.ofReal_comp.const_mul (A0^2) using 1
    · funext s; simp [mc]
    · simp [mc1]; ring
  have c : (fun s => (middle (pair n) s 1).chi i 2) = mc 0 i := by
    funext s; simp [middle,mc,m,A0]
  rw [jets,seed,bath2_eq]
  simp only [c,Jet.atZero,h.deriv,secondSeed]
  exact congrArg₂ Jet.mk ((congrFun c 0).trans (origin_c 0 i)) rfl

def extra (n k : ℕ) (b : Jet) (i : CubicSite) :=
  ((jets n k i).c).sub (b.radial (ker i))

theorem extra2_off (n : ℕ) (i : CubicSite) (m : i ∉ pair n) :
    extra n 1 bath2 i = ⟨0,0⟩ := by
  simp [extra,unmarked n i m,Jet.sub]

theorem extra3_off (n : ℕ) (i : CubicSite) (hi : i ≠ 0) (m : i ∉ expand (pair n)) :
    extra n 2 bath3 i = ⟨0,0⟩ := by
  have u : Jet.L (fun j => (jets n 1 j).c) i = ⟨0,0⟩ := by
    rw [← Jet.remove_radial i hi bath2]
    change Jet.L (extra n 1 bath2) i = _
    simp [Jet.L,extra2_off n i (smaller m),fun d => extra2_off n _ (around m d)]
  have a : (jets n 2 i).c = bath3.radial (ker i) := by
    rw [jets,bath3_eq]
    dsimp only [advanceJet]
    rw [u,first_seed n i hi,second_seed n i hi,show mask n i = 0 by simp [mask,tag,smaller m]]
    simp only [Jet.scale,Jet.sub,mul_zero,sub_zero]
  simp [extra,a,Jet.sub]

theorem third_edge (n : ℕ) (hn : 3 ≤ n) (i : CubicSite)
    (m : i ∈ reach (pair n) 2) (o : i ∉ expand (pair n)) :
    Jet.L (fun j => (jets n 1 j).c) i = ⟨0,0⟩ ∧ extra n 2 bath3 i = ⟨0,0⟩ := by
  refine ⟨?_,extra3_off n i (away n hn i m) o⟩
  rw [← (remove_bath n hn i m).1]
  change Jet.L (extra n 1 bath2) i = _
  simp [Jet.L,extra2_off n i (smaller o),fun d => extra2_off n _ (around o d)]

end Drift.Certificate
end LeanNewton.Weak
end
