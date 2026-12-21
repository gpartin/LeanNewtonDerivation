import Electron.Center
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- A half turn of the two transverse components, leaving the populated
axial background fixed. The bivector indices use order 01,02,12. -/
def half (p : C3) : C3 := ![-p 0,-p 1,p 2]
def halfArea (g : C3) : C3 := ![g 0,-g 1,-g 2]

theorem halfDensity (p : C3) : density (half p) = density p := by
  simp [density,half,Fin.sum_univ_succ]

theorem halfWedge (p c : C3) : wedge (half c) (half p) = halfArea (wedge c p) := by
  funext k
  fin_cases k <;> simp [wedge,half,halfArea] <;> ring

theorem halfAdj (p g : C3) : adj (half p) (halfArea g) = half (adj p g) := by
  funext k
  fin_cases k <;> simp [adj,half,halfArea] <;> ring

theorem halfLap (p : CubicSite → C3) (i : CubicSite) :
    lap (fun x => half (p x)) i = half (lap p i) ∧
    lap (fun x => halfArea (p x)) i = halfArea (lap p i) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [lap,scalarC19Laplacian,half,halfArea] <;>
    rw [← Finset.sum_neg_distrib] <;> apply Finset.sum_congr rfl <;> intros <;> ring

theorem halfKicks (p c g l : C3) :
    kickP (half p) (half c) (halfArea g) = half (kickP p c g) ∧
    kickC (half p) (half c) (halfArea g) (half l) = half (kickC p c g l) := by
  simp only [kickP,kickC,halfDensity,halfAdj]
  constructor <;> funext j <;> fin_cases j <;>
    simp [half,c3Add,c3ScaleReal] <;> ring

theorem halfRow (h : ℝ) (x y a : C3) :
    advanceRow h (half x) (half y) (half a) = half (advanceRow h x y a) := by
  funext j
  fin_cases j <;> simp [advanceRow,half] <;> ring

def rotated (x y : Q) := ∀ i, x.psi i = half (y.psi i) ∧ x.chi i = half (y.chi i)

theorem halfStep {x y p q : Q} (h : ℝ) (u : rotated x p) (v : rotated y q) :
    rotated (advance h x y) (advance h p q) := by
  have w : W y = fun i => halfArea (W q i) := by
    funext i
    simp only [W,(v i).1,(v i).2,halfWedge]
  have c : y.chi = fun i => half (q.chi i) := funext fun i => (v i).2
  intro i
  have k := halfKicks (q.psi i) (q.chi i) (lap (W q) i) (lap q.chi i)
  simp only [advance,(u i).1,(u i).2,(v i).1,w,c,(halfLap (W q) i).2,
    (halfLap q.chi i).1,k.1,k.2,halfRow,and_self]

theorem halfTrial (o : CubicSite) (a s : ℝ) (m : ℕ) :
    rotated (trial o (-a) s m) (trial o a s m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro i
    simp [trial,evolve,older,LightDeflection.Matter.before,half]
  | one =>
    intro i
    simp [trial,evolve,newer,now,half]
  | more m u v =>
    rw [forced (released o (-a) s).1 m,forced (released o a s).1 m]
    exact halfStep _ u v

theorem unchangedWeight (o : CubicSite) (a s : ℝ) (m : ℕ) (i : CubicSite) :
    weight o (-a) s m i = weight o a s m i := by
  simp [weight,excess,charge,LeanGauge.Matter.charge,asState,(halfTrial o a s m i).1,
    (halfTrial o a s (m+1) i).1,half,Fin.sum_univ_succ,LeanGauge.Matter.cross]

theorem unchangedCenter (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) :
    full o (-a) s m j = full o a s m j := by
  simp only [full,unchangedWeight]

theorem oppositeSkew (n : ℕ) (a : ℝ) : slopeAt n (-a) = -slopeAt n a := by
  rw [slopeEq,slopeEq]
  unfold scale
  ring

end LeanNewton.Electron.Wave
end
