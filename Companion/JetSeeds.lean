import Companion.ThirdFormula
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

/-- No unknown derivatives in the two initial layers off the source. -/
def firstSeed (k : ℝ) : Quad :=
  ⟨⟨B0*b0,(k:ℂ)*(slopeB*b0+B0*slopeb)⟩,⟨A0*χref,(k:ℂ)*(-A0)⟩,
    ⟨0,0⟩,⟨0,0⟩⟩
def secondSeed (u k : ℝ) : Quad :=
  ⟨⟨mp0 u,(k:ℂ)*mp1 u⟩,⟨mc0 u,(k:ℂ)*mc1 u⟩,⟨u,0⟩,⟨0,0⟩⟩

theorem first_seed (n : ℕ) (i : CubicSite) (hi : i ≠ 0) :
    jets n 0 i = firstSeed (ker i) := by
  have b : HasDerivAt (fun s => (history s 1).chi i 2) ((ker i:ℂ)*(-A0)) 0 := by
    have t : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
      simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
    simp only [clockMatch,axialC,pow_one]
    convert t.ofReal_comp.const_mul A0 using 1
    push_cast; ring
  have p : (history 0 1).psi i 2 = B0*b0 := by
    rw [(bathMatter i 1).self_of_nhds,popZero,tuned,turnZero,pitchZero,pow_one]; rfl
  have c : (history 0 1).chi i 2 = A0*χref := by simp [clockMatch,axialC,rad,radius,A0]
  have y : (fun s => (history s 1).chi i 0) = fun _ => 0 :=
    funext fun s => (gravityAxial s 1 i).1
  have z : (fun s => (history s 1).psi i 0) = fun _ => 0 :=
    funext fun s => (gravityAxial s 1 i).2.2.1
  rw [jets,seed,firstSeed,y,z]
  simp only [Jet.atZero,(first_rate i hi).deriv,b.deriv,p,c,deriv_const']

theorem second_seed (n : ℕ) (i : CubicSite) (hi : i ≠ 0) :
    jets n 1 i = secondSeed (mask n i) (ker i) := by
  have p : (fun s => (middle (pair n) s 1).psi i 2) = mp (mask n i) i := by
    funext s; by_cases m : i ∈ pair n <;> simp [middle,mp,mask,tag,m]
  have c : (fun s => (middle (pair n) s 1).chi i 2) = mc (mask n i) i := by
    funext s; by_cases m : i ∈ pair n <;> simp [middle,mc,mask,tag,m,A0]
  have u : (fun s => (middle (pair n) s 1).chi i 0) = fun _ => (mask n i:ℂ) := by
    funext s; by_cases m : i ∈ pair n <;> simp [middle,mask,tag,m]
  have v : (fun s => (middle (pair n) s 1).psi i 0) = fun _ => 0 := rfl
  rw [jets,seed,secondSeed,p,c,u,v]
  simp only [Jet.atZero,(mp_rate _ i hi).deriv,(mc_rate _ i hi).deriv,
    origin_p,origin_c,deriv_const']

theorem away (n : ℕ) (hn : 3 ≤ n) (i : CubicSite) (hi : i ∈ reach (pair n) 2) :
    i ≠ 0 := by
  have base (j) (m : j ∈ pair n) : 6 ≤ lateral j := by
    simp only [pair,LightDeflection.Release.pairSet,Finset.mem_insert,Finset.mem_singleton,
      Motion.next] at m
    rcases m with rfl|rfl <;> simp [lateral,diagonal] <;> omega
  have step (A : Patch) (r : ℤ) (h : ∀ j ∈ A, r ≤ lateral j) :
      ∀ j ∈ expand A, r-2 ≤ lateral j := by
    intro j m
    rcases Finset.mem_union.mp m with m|m
    · exact le_trans (by omega) (h j m)
    obtain ⟨l,p,b⟩ := Finset.mem_biUnion.mp m
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp b
    have z := (show ∀ d : C19Neighbor, -2 ≤ c19Coord 1 d-c19Coord 2 d by decide) d
    have := h l p
    simp only [lateral,stepAt] at this ⊢
    omega
  have a := step _ _ (step _ 6 base) i hi
  intro e
  rw [e] at a
  norm_num [lateral] at a

end Drift.Certificate
end LeanNewton.Weak
end
