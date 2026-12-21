import Companion.CoupledTangent
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 450000

/-- Compact real envelope in the area coordinate, even if axial chi
has a different phase at every site. Only initial Psi is changed. -/
def seed (A : Patch) (y : Q) (i : CubicSite) : ℂ :=
  if i ∈ A then star (y.chi i 2) else 0

def layer (b : ℕ → Q) (A : Patch) (k : ℕ) (r : ℂ) : Q :=
  ⟨fun i => ![r * seed A (b 1) i,0,(b k).psi i 2], (b k).chi⟩

def trial (b : ℕ → Q) (A : Patch) (a : ℝ) :=
  evolve (1/19) (shrink a (layer b A 0 (star z))) (shrink a (layer b A 1 1))

variable {b : ℕ → Q} (h : Bath b) (A : Patch) (a : ℝ)
include h

theorem aligned_control (k : ℕ) (r : ℂ) :
    shrink 0 (layer b A k r) = b k := by
  have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
    cases u; cases v; congr
  apply eq <;> funext i j <;> obtain ⟨u,v,p,w⟩ := h.axis k i <;>
    fin_cases j <;> simp [layer,shrink,cut,u,v,p,w]

theorem compact_release : Dressed (trial b A a) b A := by
  refine ⟨free _ _ _,h.free,h.axis,?_⟩
  intro i hi
  have sameAt (k : ℕ) (r : ℂ) : same (shrink a (layer b A k r)) (b k) i := by
    obtain ⟨u,v,p,w⟩ := h.axis k i
    constructor <;> funext j <;> fin_cases j <;> simp [layer,shrink,cut,seed,hi,u,v,p,w]
  exact ⟨sameAt 0 (star z),sameAt 1 1⟩

theorem at_rest (i j : CubicSite) : flow (trial b A a 1) i j = 0 := by
  have realArea (l : CubicSite) (k : Fin 3) : (W (trial b A a 1) l k).im = 0 := by
    obtain ⟨u,v,_,_⟩ := h.axis 1 l
    change (W (shrink a (layer b A 1 1)) l k).im = 0
    rw [cut_area]
    fin_cases k <;> by_cases t : l ∈ A <;>
      simp [c3ScaleReal,areaCut,W,wedge,layer,seed,t,u,v,Complex.mul_im,Complex.mul_re]
    right
    ring
  rw [flowArea]
  simp [Complex.mul_im,realArea]

theorem initial_excess (i : CubicSite) :
    excess (trial b A a) b 0 i =
      a^2 * (z.im * Complex.normSq (seed A (b 1) i) / (1/19)) := by
  have f := split_charge (layer b A 0 (star z)) (layer b A 1 1) i a
  rw [aligned_control h,aligned_control h] at f
  refine f.trans ?_
  simp [timeLink,layer,LeanGauge.Matter.cross,Complex.mul_im,Complex.mul_re,
    Complex.normSq_apply]
  left
  ring

theorem released_at_rest (i : CubicSite) :
    excess (trial b A a) b 1 i = excess (trial b A a) b 0 i := by
  apply sub_eq_zero.mp
  rw [excessStep (compact_release h A a) 0 i]
  simp [at_rest h]

theorem positive_conserved (ha : a ≠ 0) (ne : A.Nonempty) (n : ℕ) :
    0 < moment (reach A n) (fun _ => 1) (trial b A a) b n := by
  rw [bodyConserved (compact_release h A a) (Finset.Subset.refl _)]
  apply Finset.sum_pos _ ne
  intro i hi
  have av : (b 1).chi i 2 ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) (h.radius 1 i).1)
  have sq : 0 < Complex.normSq (seed A (b 1) i) := by
    rw [Complex.normSq_pos]
    simp [seed,hi,av]
  have p : 0 < z.im := by have f := sine_pos; unfold sine at f; linarith
  rw [initial_excess h]
  positivity

end LeanNewton.Packet
end
