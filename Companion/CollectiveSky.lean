import Companion.CollectiveLimit
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

/-- Arbitrary transverse chi disturbances on both initial layers.
rho gives a spatially varying radial deficit on the older layer.
The two real sizes vary independently. -/
structure Sky where
  old : CubicSite → ℂ
  now : CubicSite → ℂ
  rho : CubicSite → ℝ

abbrev Size := ℝ × ℝ

def start (A : Patch) (s a : ℝ) (w : Sky) (b : Size) (k : ℕ) : Q :=
  let x := shrink a (initial A s k)
  ⟨x.psi,fun i => ![↑b.1 * (if k = 0 then w.old i else w.now i),0,
    ↑(1 - b.2 * (if k = 0 then w.rho i else 0) : ℝ) * x.chi i 2]⟩

def skyRun (A : Patch) (s a : ℝ) (w : Sky) (b : Size) :=
  evolve (1/19) (start A s a w b 0) (start A s a w b 1)

theorem freeSky (A : Patch) (s a : ℝ) (w : Sky) (b : Size) :
    Stage1.FreelyEvolves (1/19) (skyRun A s a w b) := free _ _ _

theorem zeroSky (A : Patch) (s a : ℝ) (w : Sky) : skyRun A s a w 0 = native A s a := by
  have eq (k : ℕ) : start A s a w 0 k = shrink a (initial A s k) := by
    unfold start shrink
    dsimp only
    congr 1
    funext i j
    obtain ⟨u,v,_⟩ := gravityAxial s k i
    fin_cases j <;> simp [initial,cut,u,v]
  unfold skyRun native
  rw [eq,eq]

private def Regular (X : Size → Q) :=
  (∀ i k, Continuous (fun b => (X b).chi i k)) ∧
  (∀ i k, Continuous (fun b => (X b).psi i k))

private theorem adjC {f g : Size → C3}
    (u : ∀ k, Continuous (fun b => f b k)) (v : ∀ k, Continuous (fun b => g b k))
    (k : Fin 3) : Continuous (fun b => adj (f b) (g b) k) := by
  fin_cases k <;> simp [adj] <;> fun_prop

private theorem densC {f : Size → C3} (u : ∀ k, Continuous (fun b => f b k)) :
    Continuous (fun b => density (f b)) := by
  simp only [density,Complex.normSq_apply]
  fun_prop

/-- Generalizes PulseFar.contNext to independent radiation and radial inputs. -/
private theorem contNext {X Y : Size → Q} (x : Regular X) (y : Regular Y) :
    Regular (fun b => advance (1/19) (X b) (Y b)) := by
  obtain ⟨ac,ap⟩ := x
  obtain ⟨bc,bp⟩ := y
  have g (i k) : Continuous (fun b => W (Y b) i k) := by
    fin_cases k <;> simp [W,wedge] <;> fun_prop
  have u (i k) : Continuous (fun b => lap (W (Y b)) i k) := by
    unfold lap scalarC19Laplacian
    fun_prop
  have v (i k) : Continuous (fun b => lap (Y b).chi i k) := by
    unfold lap scalarC19Laplacian
    fun_prop
  constructor <;> intro i k
  all_goals
    have l := densC (f:=fun b => (Y b).chi i) (bc i)
    have p := densC (f:=fun b => (Y b).psi i) (bp i)
  · have j := adjC (f:=fun b => (Y b).psi i) (g:=fun b => lap (W (Y b)) i) (bp i) (u i) k
    simp only [advance,advanceRow,kickC,c3Add,c3ScaleReal]
    fun_prop
  · have j := adjC (f:=fun b => (Y b).chi i) (g:=fun b => lap (W (Y b)) i) (bc i) (u i) k
    simp only [advance,advanceRow,kickP,c3Add,c3ScaleReal]
    fun_prop

private theorem regularRun (A : Patch) (s a : ℝ) (w : Sky) (n : ℕ) :
    Regular (fun b => skyRun A s a w b n) := by
  have h (k : ℕ) : Regular (fun b => start A s a w b k) := by
    constructor
    · intro i l
      have u (x : ℂ) : Continuous (fun b : Size => (b.1:ℂ)*x) :=
        (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
      have v (r : ℝ) (x : ℂ) : Continuous (fun b : Size => (↑(1-b.2*r):ℂ)*x) :=
        (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_snd.mul continuous_const))).mul continuous_const
      fin_cases l
      · exact u (if k = 0 then w.old i else w.now i)
      · exact continuous_const
      · exact v (if k = 0 then w.rho i else 0) ((shrink a (initial A s k)).chi i 2)
    exact fun _ _ => continuous_const
  induction n using Nat.twoStepInduction with
  | zero => exact h 0
  | one => exact h 1
  | more n x y => exact contNext x y

theorem currentContinuous (n k : ℕ) (s a : ℝ) (w : Sky) :
    Continuous (fun b => currentStep n k (skyRun (patch n) s a w b)) := by
  have t (m : ℕ) (i j : CubicSite) :
      Continuous (fun b => flow (skyRun (patch n) s a w b m) i j) := by
    obtain ⟨c,p⟩ := regularRun (patch n) s a w m
    have g (l r) : Continuous (fun b => W (skyRun (patch n) s a w b m) l r) := by
      fin_cases r <;> simp [W,wedge] <;> fun_prop
    simp only [flowArea,Complex.mul_im]
    fun_prop
  exact (t (k+1) _ _).sub (t k _ _)

theorem clockContinuous (n k : ℕ) (s : ℝ) (w : Sky) :
    Continuous (fun b => V37CycleClockLoad.clock (skyRun (patch n) s 0 w b k) (diagonal n)) :=
  (densC (f:=fun b => (skyRun (patch n) s 0 w b k).chi (diagonal n))
    ((regularRun (patch n) s 0 w k).1 _)).sqrt.div_const _

end LeanNewton.Collective
end
