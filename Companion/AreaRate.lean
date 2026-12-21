import Companion.Witness
import Companion.Wing
import Companion.Total
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def grad (n : ℕ) (i : CubicSite) :=
  changeAt (mask n i) (count n i) (ker i) (side n i)
def oddG (n : ℕ) (i : CubicSite) := grad n i - grad n (flip n i)

theorem reflected_grad (n : ℕ) (i : CubicSite) :
    oddG n i = changeAt (mask n i) (count n i) (gap n i) (sector n i) := by
  unfold oddG grad
  rw [count_flip,mask_flip,change_split,change_split _ _ (ker (flip n i)),change_split _ _ (gap n i)]
  simp only [gap,greenDiff,ker,sector,Complex.ofReal_sub,flip]
  ring

theorem outside_side (n : ℕ) {i : CubicSite} (m : i ∉ expand (pair n)) :
    side n i = 0 ∧ mask n i = 0 := by
  simp [side,rawL,mask,nbr,tag,smaller m,around m]
theorem outside_grad (n : ℕ) {i : CubicSite} (m : i ∉ expand (pair n)) :
    grad n i = 0 := by
  rw [grad,(outside_side n m).1,(outside_side n m).2,out_count m,change_split,wing_change]
  simp

theorem avoids (n : ℕ) (hn : 2 ≤ n) (i : CubicSite) :
    i ≠ 0 ∨ i ∉ expand (pair n) := by
  by_cases h : i ≠ 0
  · exact .inl h
  right
  intro m
  have big (j) (p : j ∈ pair n) : 4 ≤ lateral j := by
    simp only [pair,LightDeflection.Release.pairSet,Finset.mem_insert,Finset.mem_singleton,
      Motion.next] at p
    rcases p with rfl|rfl <;> simp [lateral,diagonal] <;> omega
  have a : lateral i = 0 := by rw [not_ne_iff.mp h]; rfl
  rcases Finset.mem_union.mp m with u|u
  · have := big _ u; omega
  obtain ⟨j,p,b⟩ := Finset.mem_biUnion.mp u
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp b
  have z := (show ∀ d : C19Neighbor, -2 ≤ c19Coord 1 d-c19Coord 2 d by decide) d
  have := big _ p
  simp only [lateral,stepAt] at a this
  omega

attribute [local irreducible] dc

theorem amplitude_rate (n : ℕ) (hn : 2 ≤ n) (i : CubicSite) :
    HasDerivAt (amp n i) (grad n i) 0 := by
  rcases avoids n hn i with hi|hi
  · have a := first_rate i hi
    have b : HasDerivAt (fun s => (history s 1).chi i 2) ((ker i:ℂ)*(-A0)) 0 := by
      have t : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
        simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
      simp only [clockMatch,axialC,pow_one]
      convert t.ofReal_comp.const_mul A0 using 1
      push_cast; ring
    have d (j : CubicSite) (hj : j ≠ 0) :
        HasDerivAt (liftC j) ((ker j:ℂ)*(A0^2*slopeD)) 0 := by
      convert (supp_rate j hj).ofReal_comp.const_mul (A0^2) using 1
      · rfl
      · push_cast; ring
    have o (j) : liftC j 0 = A0^2*offset := by
      simp [liftC,supplement,dose,offset,popZero,pitchZero,rad,radius]
    obtain ⟨f,hf⟩ := marked_rate n (by omega) i _ _ _ (origin_p 1) (mp_rate 1)
    obtain ⟨l,hl⟩ := marked_rate n (by omega) i _ _ _ o d
    have h := cell_rate (1/361) (3/19^8) (mask n i) (24*mask n i-count n i)
      a b (mp_rate (mask n i) i hi) (mc_rate (mask n i) i hi) hf hl
    have z : (history 0 1).psi i 2 = B0*b0 := by
      rw [(bathMatter i 1).self_of_nhds,popZero,tuned,turnZero,pitchZero,pow_one]; rfl
    have y : (history 0 1).chi i 2 = A0*χref := by simp [clockMatch,axialC,rad,radius,A0]
    rw [f,l,origin_p,origin_c,z,y] at h
    simp only [mp0,mp1,mc0,mc1,Complex.ofReal_one] at h
    exact h
  · have e : amp n i = fun _ => 0 := by
      funext s
      have v : weightedC n (mp 1) s i = 0 := by
        simp [weightedC,stencilC,mask,tag,smaller hi,around hi]
      simp [amp,cell,v,(outside_side n hi).2,out_count hi]
    rw [e,outside_grad n hi]
    exact hasDerivAt_const 0 0

end LeanNewton.Weak
end
