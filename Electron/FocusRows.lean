import Electron.Extract
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

open LightDeflection.Dynamic.Flyby.Modes

def coupling : ℝ := H * (2/361) * 24

theorem noSelf (o : CubicSite) (d : C19Neighbor) : nb o d ≠ o := by
  have h : ∃ j, c19Coord j d ≠ 0 := by
    have all : ∀ k : C19Neighbor, ∃ j, c19Coord j k ≠ 0 := by decide
    exact all d
  obtain ⟨j,u⟩ := h
  intro e
  have b : o j + c19Coord j d = o j := congrFun e j
  omega

theorem focusArea (o : CubicSite) (a s : ℝ) :
    lap (W (newer o a s)) o 1 = -24 * (rad s o:ℂ) * a := by
  have g (d) : delta (nb o d - o) = 0 := by
    simp [delta,sub_eq_zero,noSelf]
  have h : delta 0 = 1 := by simp [delta]
  have z : (∑ d : C19Neighbor, (c19Weight d:ℂ)) = 24 := by
    norm_num [Fin.sum_univ_succ,c19Weight]
  simp only [lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl]
  simp [W,wedge,newer,now,g,h,← Finset.sum_mul,z]
  ring

theorem axialBalance {o : CubicSite} (e : o ≠ 0) (s : ℝ) :
    pop s o + 3*(rad s o ^ 2-361)^5/19^8 = K := by
  rw [pop,population,show FlatClock.L c19SliceKernel o = _ from
    c19_slice_kernel_fundamental o,ite_eq_right e]
  unfold rad w
  ring

theorem chiEdge {o i : CubicSite} (u : i ≠ o) (e : i ≠ 0) (a s : ℝ)
    (p : 0 ≤ pop s i) :
    (trial o a s 2).chi i 2 = LeanMetric.alpha * (rad s i:ℂ) := by
  have z : delta (i-o) = 0 := by simp [delta,sub_eq_zero,u]
  have m : density ((newer o a s).psi i) = pop s i := by
    simp [density,newer,now,z,Fin.sum_univ_succ,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt p]
  have b : density ((newer o a s).chi i) = rad s i ^ 2 := by
    simp [density,newer,now,Fin.sum_univ_succ,Complex.normSq_ofReal,pow_two]
  have c : lap (newer o a s).chi i 2 = 0 := harmonic s e
  have spin := LeanMetric.reference_rotors.2.2.2.2.2.2.1
  rw [base.2.1] at spin
  unfold LeanMetric.dt at spin
  push_cast at spin
  change LeanMetric.alpha + starRingEnd ℂ LeanMetric.alpha = _ at spin
  dsimp only [trial,evolve,advance,advanceRow,kickC,c3Add,c3ScaleReal,adj]
  rw [m,b,axialBalance e,c]
  simp [newer,older,LightDeflection.Matter.before,now,z]
  linear_combination -(rad s i:ℂ) * spin

def shifted (a : ℝ) := LeanMetric.alpha - ↑((H+coupling)*a^2)
def driven (a r t : ℝ) := (↑(2*t-H*a^2-coupling*r^2 : ℝ):ℂ) - packet 0 0
def axialPsi (o : CubicSite) (a s : ℝ) :=
  (↑(2*LightDeflection.Matter.turn o s-H*a^2 : ℝ):ℂ) - star (V2.harmonicPhaseStep (1/19) (LightDeflection.Matter.load o s))

theorem focusRows {o : CubicSite} (e : o ≠ 0) (a s : ℝ) (p : 0 ≤ pop s o) :
    let q := trial o a s 2
    q.psi o 0 = a * driven a (rad s o) (turn o s) ∧
    q.psi o 2 = Real.sqrt (pop s o) * axialPsi o a s ∧
    q.chi o 0 = ↑(coupling * a * rad s o * Real.sqrt (pop s o)) ∧
    q.chi o 2 = rad s o * shifted a := by
  have z : delta 0 = 1 := by simp [delta]
  have m : density ((newer o a s).psi o) = a^2 + pop s o := by
    simp [density,newer,now,z,Fin.sum_univ_succ,Complex.normSq_ofReal,← pow_two,Real.sq_sqrt p]
  have b : density ((newer o a s).chi o) = rad s o ^ 2 := by
    simp [density,newer,now,Fin.sum_univ_succ,Complex.normSq_ofReal,pow_two]
  have c : lap (newer o a s).chi o 2 = 0 := harmonic s e
  have d : lap (newer o a s).chi o 0 = 0 := by simp [lap,scalarC19Laplacian,newer,now]
  have spin := LeanMetric.reference_rotors.2.2.2.2.2.2.1
  rw [base.2.1] at spin
  unfold LeanMetric.dt at spin
  push_cast at spin
  change LeanMetric.alpha + starRingEnd ℂ LeanMetric.alpha = _ at spin
  dsimp only [trial,evolve,advance,advanceRow,kickP,kickC,c3Add,c3ScaleReal,adj]
  simp only [m,b,c,d,focusArea,add_assoc (a^2),axialBalance e]
  simp [newer,older,LightDeflection.Matter.before,now,delta,driven,axialPsi,
    shifted,coupling,LightDeflection.Matter.turn,H,LightDeflection.Matter.load]
  refine ⟨?_,?_,?_,?_⟩
  · ring
  · ring
  · ring
  · linear_combination -(rad s o:ℂ) * spin

end LeanNewton.Electron.Wave
end
