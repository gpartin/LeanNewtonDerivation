import Companion.WeakScale

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

def bilinear (z : ℝ) (u v : C3) : ℝ :=
  -(1/361)*(z*(star (u 0)*v 0).im + (star (u 1)*v 1).im + (star (u 2)*v 2).im)

theorem split_flow (a : ℝ) (y : Q) (i j : CubicSite) :
    flow (shrink a y) i j = a^2 * bilinear (a^2) (W y i) (W y j) := by
  rw [flowArea,cut_area,cut_area]
  simp [bilinear,Fin.sum_univ_succ,c3ScaleReal,areaCut,Complex.mul_re,Complex.mul_im]
  ring

def stream (n : ℕ) (s z : ℝ) (i j : CubicSite) :=
  bilinear z (W (reduced n s z) i) (W (reduced n s z) j)

def deposit (n : ℕ) (s z : ℝ) (i : CubicSite) :=
  (1/19)*∑ d, -2*c19Weight d*stream n s z i (nb i d)

def inward (n : ℕ) (s z : ℝ) :=
  ∑ i ∈ reach (pair n) 3, ∑ d,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d*stream n s z i (nb i d)

def weight (n : ℕ) (a s : ℝ) (k : ℕ) := excess (q n a s) (history s) k

theorem dressed_pair (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    Dressed (q n a s) (history s) (pair n) := pairDressed _ _ _ h

theorem weak_current (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (i j : CubicSite) :
    flow (q n a s 3) i j = a^2*stream n s (a^2) i j := by
  rw [at_three n a h,split_flow]; rfl

theorem deposit_eq (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (i : CubicSite) :
    weight n a s 3 i = weight n a s 2 i + a^2*deposit n s (a^2) i := by
  rw [add_comm,← sub_eq_iff_eq_add]
  unfold weight
  rw [excessStep (dressed_pair n a h) 2 i,deposit,mul_left_comm (a^2)]
  refine congrArg (fun w : ℝ => (1/19)*w) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [weak_current n a h]
  ring

theorem inward_eq (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    flux n (q n a s 3) = a^2*inward n s (a^2) := by
  simp only [flux,LightDeflection.Matter.drift,inward,Finset.mul_sum,weak_current n a h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem row_cont (x y : Q) (i : CubicSite) (k : Fin 3) :
    Continuous (fun z => (rows z x y).psi i k) ∧
    Continuous (fun z => (rows z x y).chi i k) := by
  have m (v : C3) : Continuous (fun z => mass z v) := by unfold mass; fun_prop
  have t (v g : C3) : Continuous (fun z => twist z v g k) := by
    fin_cases k <;> simp [twist] <;> fun_prop
  constructor <;> simp only [rows] <;> fun_prop

private theorem continuous_pair (u v : ℝ → C3)
    (hu : ∀ k, Continuous (fun z => u z k)) (hv : ∀ k, Continuous (fun z => v z k)) :
    Continuous (fun z => bilinear z (u z) (v z)) := by
  unfold bilinear
  fun_prop

private theorem continuous_w (y : ℝ → Q) (i : CubicSite)
    (h : ∀ k, Continuous (fun z => (y z).psi i k) ∧ Continuous (fun z => (y z).chi i k))
    (k : Fin 3) : Continuous (fun z => W (y z) i k) := by
  have u (m) := (h m).1
  have v (m) := (h m).2
  fin_cases k <;> simp [W,wedge] <;> fun_prop

theorem stream_cont (n : ℕ) (s : ℝ) (i j : CubicSite) :
    Continuous (fun z => stream n s z i j) := by
  have c (l : CubicSite) := continuous_w (reduced n s) l
    (row_cont (history s 1) (middle (pair n) s 1) l)
  exact continuous_pair (fun z => W (reduced n s z) i)
    (fun z => W (reduced n s z) j) (c i) (c j)

private theorem sum_cont (f : ℝ → CubicSite → CubicSite → ℝ)
    (h : ∀ i j, Continuous (fun z => f z i j)) (i : CubicSite) :
    Continuous (fun z => (1/19:ℝ)*∑ d, -2*c19Weight d*f z i (nb i d)) := by
  fun_prop

theorem deposit_cont (n : ℕ) (s : ℝ) (i : CubicSite) :
    Continuous (fun z => deposit n s z i) := by
  exact sum_cont (stream n s) (stream_cont n s) i

theorem inward_cont (n : ℕ) (s : ℝ) : Continuous (inward n s) := by
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _
    (fun d _ => continuous_const.mul (stream_cont n s i (nb i d))))

end LeanNewton.Weak
end
