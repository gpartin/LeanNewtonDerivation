import Electron.Tail
import Electron.Control
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- The source site is included even if the release is far away.
Outside this region the tails can carry field amplitude. -/
def core (o : CubicSite) : Patch := insert 0 (expand {o})
def region (o : CubicSite) : Patch := expand (core o)

theorem outNe {i o : CubicSite} (u : i ∉ region o) : i ≠ o := by
  have miss := smaller (A:=core o) u
  simp only [core,Finset.mem_insert,not_or] at miss
  simpa only [Finset.mem_singleton] using smaller miss.2

theorem belongs (o : CubicSite) : o ∈ region o := by
  by_contra h
  exact outNe (i:=o) (o:=o) h rfl

private theorem tailPair (z x y : ℂ) (b c a : ℝ) (p : x.re = 0) (q : y.re = 0) :
    (star (z * ↑b * ((a:ℂ)*x)) * (z * ↑c * ((a:ℂ)*y))).im = 0 := by
  simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,p,q]
  ring

theorem tailFlow {o i j : CubicSite} (u : i ∉ core o) (v : j ∉ core o)
    {s : ℝ} (pos : ∀ l, 0 ≤ pop s l) (a : ℝ) :
    flow (trial o a s 2) i j = 0 := by
  simp only [core,Finset.mem_insert,not_or] at u v
  rw [flowArea,farArea u.2 u.1 a s (pos i),farArea v.2 v.1 a s (pos j)]
  have e := tailPair (common 0) _ _ (rad s i) (rad s j) a (realTail u.2) (realTail v.2)
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  change -(1/361:ℝ) * ((star (0:ℂ)*0).im + ((star (common 0 * ↑(rad s i) * ((a:ℂ)*packet 0 (i-o))) * (common 0 * ↑(rad s j) * ((a:ℂ)*packet 0 (j-o)))).im + ((star (0:ℂ)*0).im + 0))) = 0
  rw [e]
  simp

theorem outside {o i : CubicSite} (u : i ∉ region o)
    {s : ℝ} (pos : ∀ l, 0 ≤ pop s l) (a : ℝ) :
    weight o a s 2 i = 0 := by
  have e := changeWeight o a s 1 i
  have g : i ≠ o := by
    have miss := smaller (A:=core o) u
    simp only [core,Finset.mem_insert,not_or] at miss
    simpa only [Finset.mem_singleton] using smaller miss.2
  rw [stillWeight,ite_eq_right g,sub_zero] at e
  have v (t) (d) := tailFlow (o:=o) (i:=i) (j:=nb i d) (smaller (A:=core o) u) (around (A:=core o) u d) pos t
  simpa only [v,sub_zero,mul_zero,Finset.sum_const_zero] using e

theorem closed {o : CubicSite} {s : ℝ} (pos : ∀ l, 0 ≤ pop s l) (a : ℝ) :
    across (region o) (flow (trial o a s 2)) = 0 := by
  unfold across
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro d _
  split
  · rfl
  next h =>
    have x : i ∉ core o := by
      simpa only [reverseSite] using around h (c19Reverse d)
    rw [tailFlow x (smaller h) pos a,mul_zero]

theorem conserved {o : CubicSite} {s : ℝ} (pos : ∀ l, 0 ≤ pop s l) (a : ℝ) :
    ∑ i ∈ region o, weight o a s 2 i = total a := by
  have e (t : ℝ) := LightDeflection.Matter.transfer (region o) (trial o t s 1) (trial o t s 2)
  have b (t : ℝ) :
      ∑ i ∈ region o, charge (trial o t s 2) (trial o t s 3) i =
      ∑ i ∈ region o, charge (trial o t s 1) (trial o t s 2) i := by
    apply sub_eq_zero.mp
    rw [forced (released o t s).1 1,e t,closed pos t,mul_zero]
  have c : ∑ i ∈ region o, weight o a s 2 i = ∑ i ∈ region o, weight o a s 1 i := by
    simp only [weight,excess,Finset.sum_neg_distrib,Finset.sum_sub_distrib,b]
  rw [c]
  simp [stillWeight,belongs]

/-- All sites, not just the core or a chosen observation window. -/
theorem firstFull {o : CubicSite} {s : ℝ} (pos : ∀ l, 0 ≤ pop s l) (a : ℝ)
    {D : Patch} (cover : region o ⊆ D) (j : Fin 3) :
    center D o a s 2 j = center (region o) o a s 2 j := by
  unfold center
  apply congrArg (fun x : ℝ => x / total a)
  symm
  refine Finset.sum_subset cover ?_
  intro i _ h
  rw [outside h pos a,mul_zero]

theorem weakSources : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 0 ≤ pop s i := by
  filter_upwards [environment] with s h
  intro i
  rw [← (h.2 0 i).2]
  positivity

end LeanNewton.Electron.Wave
end
