import Electron.Rest
noncomputable section
namespace LeanNewton.Electron
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 400000

/-- Sum at an empty site next to a real nonnegative envelope. -/
def feed (v : Shape) (a s : ℝ) (i : CubicSite) :=
  ∑ d, c19Weight d * (rad s (nb i d) * (a * v (nb i d)))

theorem edgeLaw {v : Shape} (a s : ℝ) {i : CubicSite} (off : v i = 0) :
    (run v a s 2).psi i 0 = ↑(H * (2/361) * rad s i * feed v a s i) ∧
    (run v a s 2).chi i 0 = ↑(-(H * (2/361) * Real.sqrt (pop s i) * feed v a s i)) := by
  have l : lap (W (now v a s)) i 1 = ↑(feed v a s i) := by
    simp [lap,scalarC19Laplacian,W,wedge,now,off,feed,nb]
  have c : lap (now v a s).chi i 0 = 0 := by
    simp [lap,scalarC19Laplacian,now]
  dsimp only [run,probe,evolve,advance,advanceRow,kickP,kickC,c3Add,c3ScaleReal,adj]
  rw [l,c]
  simp [H,now,LightDeflection.Matter.before,off]
  constructor <;> ring

theorem spill {v : Shape} (nonneg : ∀ j, 0 ≤ v j) {i : CubicSite} (off : v i = 0)
    (d : C19Neighbor) (on : 0 < v (nb i d)) {a : ℝ} (p : 0 < a) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < ((run v a s 2).psi i 0).re ∧ ((run v a s 2).chi i 0).re < 0 := by
  have u : ContinuousAt (fun s => pop s i) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have z : 0 < pop 0 i := by simpa [pop,population,radius,K] using background_interior.1
  filter_upwards [environment,u.eventually (lt_mem_nhds z)] with s h q
  have pos (l) : 0 < rad s l := by
    rw [← (h.2 0 l).1]
    linarith only [(h.1.radius 0 l).1]
  have wgt (r : C19Neighbor) : 0 < c19Weight r := by
    unfold c19Weight
    split <;> norm_num
  have f : 0 < feed v a s i := by
    apply Finset.sum_pos'
    · intro r _
      exact mul_nonneg (wgt r).le (mul_nonneg (pos _).le (mul_nonneg p.le (nonneg _)))
    · exact ⟨d,Finset.mem_univ _,mul_pos (wgt d) (mul_pos (pos _) (mul_pos p on))⟩
  obtain ⟨x,y⟩ := edgeLaw a s off
  rw [x,y,Complex.ofReal_re,Complex.ofReal_re]
  have pr : 0 < pop s i := q
  have b := pos i
  unfold H
  constructor
  · positivity
  · rw [neg_lt_zero]
    positivity

end LeanNewton.Electron
end
