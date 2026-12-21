import Companion.FoldSupport
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

/-- The transverse pair of entries labelled j is empty at a given site. -/
def emptyAt (x : Q) (i : CubicSite) (j : Fin 3) :=
  x.chi i j = 0 ∧ x.psi i j = 0

theorem pass_empty (x y : Q) (i : CubicSite) (j : Fin 3) (hj : j = 0 ∨ j = 1)
    (hx : emptyAt x i j) (hy : emptyAt y i j)
    (hs : ∀ d, emptyAt y (nb i d) j) : emptyAt (rows 0 x y) i j := by
  have c : lap y.chi i j = 0 := by
    simp [lap,scalarC19Laplacian,hy.1,fun d => (hs d).1]
  obtain ⟨a,b⟩ := hx
  obtain ⟨f,g⟩ := hy
  rcases hj with rfl|rfl
  · have w : lap (W y) i 1 = 0 := by
      simp [lap,scalarC19Laplacian,W,wedge,f,g,fun d => (hs d).1,fun d => (hs d).2]
    simp [emptyAt,rows,twist,a,b,c,f,g,w]
  · have w : lap (W y) i 2 = 0 := by
      simp [lap,scalarC19Laplacian,W,wedge,f,g,fun d => (hs d).1,fun d => (hs d).2]
    simp [emptyAt,rows,twist,a,b,c,f,g,w]

theorem transverse_zero (n : ℕ) (s : ℝ) (k : ℕ) (i : CubicSite) (j : Fin 3)
    (hj : j = 0 ∨ j = 1) (m : j = 1 ∨ i ∉ reach (pair n) (k-1)) :
    emptyAt (responseState n s 0 k) i j := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    obtain ⟨a,b,c,d⟩ := gravityAxial s 1 i
    rcases hj with rfl|rfl <;> simp [responseState,emptyAt,a,b,c,d]
  | one =>
    rcases hj with rfl|rfl <;> simp [reach] at m <;> simp [responseState,emptyAt,middle, *]
  | more k hx hy =>
    rw [responseState]
    apply pass_empty _ _ _ _ hj
    · exact hx _ (m.imp_right (fun h a => h (reachMono (pair n) (by omega : k-1 ≤ k+2-1) a)))
    · exact hy _ (m.imp_right (fun h a => h (reachMono (pair n) (by omega : k+1-1 ≤ k+2-1) a)))
    · intro d
      exact hy _ (m.imp_right (fun h => around (A := reach (pair n) k) h d))

theorem dead_channel (n k : ℕ) (i : CubicSite) :
    component n k i 2 = 0 := by
  funext s
  obtain ⟨a,b⟩ := transverse_zero n s k i 1 (Or.inr rfl) (Or.inl rfl)
  simp [component,W,wedge,a,b]

theorem dead_outside (n k : ℕ) (i : CubicSite) (m : i ∉ reach (pair n) (k-1)) :
    component n k i 1 = 0 := by
  funext s
  obtain ⟨a,b⟩ := transverse_zero n s k i 0 (Or.inl rfl) (Or.inr m)
  simp [component,W,wedge,a,b]

end Drift.Certificate
end LeanNewton.Weak
end
