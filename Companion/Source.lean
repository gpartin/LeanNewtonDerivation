import Companion.WeakLimit

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

private theorem smooth_mid (n : ℕ) (hn : 0 < n) :
    regular (fun s => middle (pair n) s 1) := by
  have nz (i : CubicSite) (m : i ∈ pair n) : i ≠ 0 := by
    obtain ⟨a,b,_⟩ := nearer (exterior n hn)
    simp only [pair,LightDeflection.Release.pairSet,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with e|e <;> rw [e] <;> assumption
  constructor
  · intro i k
    have r : DifferentiableAt ℝ (fun s => rad s i) 0 := by unfold rad radius; fun_prop
    have d : DifferentiableAt ℝ
        (fun s => if i ∈ pair n then supplement i s else 0) 0 := by
      by_cases m : i ∈ pair n
      · have t := (loadContinuous i (nz i m)).2
        have p : 0 < LeanMetric.alpha.im := LeanMetric.reference_rotors.2.2.2.1
        simp only [ite_eq_left m,supplement]
        exact t.div (r.mul_const _) (by simp [rad,radius,p.ne'])
      · simp [m]
    fin_cases k <;> simp [middle]
    fun_prop
  · intro i k
    have r := (orbitSmooth 2).2 i 2
    have d : DifferentiableAt ℝ
        (fun s => if i ∈ pair n then (Real.sqrt (pop s i):ℂ) else 0) 0 := by
      by_cases m : i ∈ pair n
      · have t := (loadContinuous i (nz i m)).1.sqrt
          (show pop 0 i ≠ 0 by rw [popZero]; exact background_interior.1.ne')
        simp only [ite_eq_left m]
        fun_prop
      · simp [m]
    fin_cases k <;> simp [middle]
    fun_prop

private theorem smooth_mass (x : ℝ → C3)
    (h : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0) :
    DifferentiableAt ℝ (fun s => mass 0 (x s)) 0 := by
  simp only [mass,Complex.normSq_apply]
  fun_prop

private theorem smooth_twist (x y : ℝ → C3)
    (a : ∀ k, DifferentiableAt ℝ (fun s => x s k) 0)
    (b : ∀ k, DifferentiableAt ℝ (fun s => y s k) 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun s => twist 0 (x s) (y s) k) 0 := by
  fin_cases k <;> simp [twist] <;> fun_prop

private theorem smooth_rows (x y : ℝ → Q) (h : regular x) (g : regular y) :
    regular (fun s => rows 0 (x s) (y s)) := by
  have w := lapSmooth (x:=fun s => W (y s)) (areaSmooth g)
  have l := lapSmooth (x:=fun s => (y s).chi) g.1
  obtain ⟨ac,ap⟩ := h
  obtain ⟨bc,bp⟩ := g
  constructor <;> intro i k
  all_goals
    have c := smooth_mass (fun s => (y s).chi i) (bc i)
    have p := smooth_mass (fun s => (y s).psi i) (bp i)
  · have z := smooth_twist (fun s => (y s).psi i) (fun s => lap (W (y s)) i) (bp i) (w i) k
    simp only [rows]
    fun_prop
  · have z := smooth_twist (fun s => (y s).chi i) (fun s => lap (W (y s)) i) (bc i) (w i) k
    simp only [rows]
    fun_prop

theorem smooth_reduced (n : ℕ) (hn : 0 < n) :
    regular (fun s => reduced n s 0) :=
  smooth_rows (fun s => history s 1) (fun s => middle (pair n) s 1)
    (orbitSmooth 1) (smooth_mid n hn)

private theorem smooth_flux (x : ℝ → Q) (h : regular x) (i j : CubicSite) :
    DifferentiableAt ℝ (fun s => bilinear 0 (W (x s) i) (W (x s) j)) 0 := by
  have w := areaSmooth h
  unfold bilinear
  fun_prop

theorem smooth_stream (n : ℕ) (hn : 0 < n) (i j : CubicSite) :
    DifferentiableAt ℝ (fun s => stream n s 0 i j) 0 :=
  smooth_flux (fun s => reduced n s 0) (smooth_reduced n hn) i j

theorem smooth_deposit (n : ℕ) (hn : 0 < n) (i : CubicSite) :
    DifferentiableAt ℝ (fun s => deposit n s 0 i) 0 := by
  have f (d : C19Neighbor) (_ : d ∈ (Finset.univ : Finset C19Neighbor)) :=
    (smooth_stream n hn i (nb i d)).hasDerivAt.const_mul (-2*c19Weight d)
  exact (HasDerivAt.fun_sum f).differentiableAt.const_mul (1/19)

theorem smooth_base (n : ℕ) (hn : 0 < n) : DifferentiableAt ℝ (base n) 0 := by
  have w := areaSmooth (x:=fun s => middle (pair n) s 1) (smooth_mid n hn)
  unfold base flux LightDeflection.Matter.drift
  simp only [flowArea]
  fun_prop

end LeanNewton.Weak
end
