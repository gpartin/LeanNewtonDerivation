import Companion.PacketClock
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 450000

/-- The longitudinal entry has zero derivative. The other entries are
the transverse amplitudes before scaling. -/
def variation (v : C3) (k : Fin 3) : ℂ := if k = 2 then 0 else v k

private theorem scaled (f : ℝ → ℂ) (df : DifferentiableAt ℝ f 0) :
    HasDerivAt (fun a : ℝ => f (a^2)) 0 0 ∧
    HasDerivAt (fun a : ℝ => (a:ℂ) * f (a^2)) (f 0) 0 := by
  have sq : HasDerivAt (fun a : ℝ => a^2) 0 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).pow 2
  have atSq : DifferentiableAt ℝ f ((fun a : ℝ => a^2) 0) := by simpa
  have d : HasDerivAt (fun a : ℝ => f (a^2)) 0 0 := by
    simpa [Function.comp_def] using atSq.hasDerivAt.scomp 0 sq
  have ofR : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 0 := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
  exact ⟨d,by simpa [Pi.mul_def] using ofR.mul d⟩

private theorem cut_deriv (f : ℝ → C3) (k : Fin 3)
    (hf : DifferentiableAt ℝ (fun r => f r k) 0) :
    HasDerivAt (fun a : ℝ => cut a (f (a^2)) k) (variation (f 0) k) 0 := by
  have b := scaled _ hf
  fin_cases k <;> simp [cut,variation] at b ⊢ <;> first | exact b.1 | exact b.2

/-- Differentiate the actual native step. Both old layers can have
arbitrary transverse entries. Both axial components are stationary
to first order, even when the underlying axial fields vary in space. -/
theorem centered_tangent (x y : Q) (i : CubicSite) (k : Fin 3) :
    HasDerivAt (fun a => (advance (1/19) (shrink a x) (shrink a y)).psi i k)
      (variation ((rows 0 x y).psi i) k) 0 ∧
    HasDerivAt (fun a => (advance (1/19) (shrink a x) (shrink a y)).chi i k)
      (variation ((rows 0 x y).chi i) k) 0 := by
  simp only [advance_cut]
  have p (v : C3) : DifferentiableAt ℝ (fun r => mass r v) 0 := by unfold mass; fun_prop
  have t (v g : C3) : DifferentiableAt ℝ (fun r => twist r v g k) 0 := by
    fin_cases k <;> simp [twist] <;> fun_prop
  constructor
  · apply cut_deriv (fun r => (rows r x y).psi i)
    simp only [rows]
    fun_prop
  · apply cut_deriv (fun r => (rows r x y).chi i)
    simp only [rows]
    fun_prop

/-- W uses the (01,02,12) exterior coordinates. -/
theorem area_first_variation (y : Q) (i : CubicSite) (k : Fin 3) :
    HasDerivAt (fun a => W (shrink a y) i k) (areaCut 0 (W y i) k) 0 := by
  have ofR : HasDerivAt (fun a : ℝ => (a:ℂ)) 1 0 := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))
  have d : DifferentiableAt ℝ (fun a => areaCut a (W y i) k) 0 := by
    fin_cases k <;> simp [areaCut]; fun_prop
  simp only [cut_area,c3ScaleReal]
  simpa [Pi.mul_def] using ofR.mul d.hasDerivAt

/-- A pure transverse Psi disturbance generally excites chi. Even with
two zero transverse chi layers and zero transverse spring, the area
force is active. No choice of temporal phase removes this product. -/
theorem substrate_response (x y : Q) (i : CubicSite) (old : x.chi i 0 = 0)
    (now : y.chi i 0 = 0) (spring : lap y.chi i 0 = 0) :
    HasDerivAt (fun a => (advance (1/19) (shrink a x) (shrink a y)).chi i 0)
      (-(2/361^2:ℂ) * star (y.psi i 2) * lap (W y) i 1) 0 ∧
    (variation ((rows 0 x y).chi i) 0 ≠ 0 ↔ y.psi i 2 ≠ 0 ∧ lap (W y) i 1 ≠ 0) := by
  have id : variation ((rows 0 x y).chi i) 0 =
      -(2/361^2:ℂ) * star (y.psi i 2) * lap (W y) i 1 := by
    simp [variation,rows,twist,old,now,spring]
    ring
  rw [← id]
  refine ⟨(centered_tangent x y i 0).2,?_⟩
  rw [id]
  simp


/-- Initial time-link coefficient for a purely transverse perturbation
of both committed layers, with identical longitudinal data. -/
def timeLink (x y : Q) (i : CubicSite) :=
  (LeanGauge.Matter.cross (x.psi i 0) (y.psi i 0) +
   LeanGauge.Matter.cross (x.psi i 1) (y.psi i 1)) / (1/19:ℝ)

theorem split_charge (x y : Q) (i : CubicSite) (a : ℝ) :
    charge (shrink a x) (shrink a y) i - charge (shrink 0 x) (shrink 0 y) i =
    a^2 * timeLink x y i := by
  simp [timeLink,charge,LeanGauge.Matter.charge,LeanGauge.Matter.cross,asState,
    shrink,cut,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

/-- Next charge includes the longitudinal response of the full update.
This is exact for every amplitude, including zero. -/
theorem charge_after_release (x y : Q) (i : CubicSite) (a : ℝ) :
    charge (shrink a y) (advance (1/19) (shrink a x) (shrink a y)) i -
      charge (shrink 0 y) (advance (1/19) (shrink 0 x) (shrink 0 y)) i =
    a^2 * (timeLink x y i + (1/19) * ∑ d,
      -2 * c19Weight d * bilinear (a^2) (W y i) (W y (nb i d))) := by
  have step (b : ℝ) := LightDeflection.Matter.continuity (shrink b x) (shrink b y) i
  rw [sub_eq_iff_eq_add.mp (step a),sub_eq_iff_eq_add.mp (step 0)]
  simp only [split_flow,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,Finset.sum_const_zero]
  have f : ∀ d, -2 * c19Weight d * (a^2 * bilinear (a^2) (W y i) (W y (nb i d))) =
      a^2 * (-2 * c19Weight d * bilinear (a^2) (W y i) (W y (nb i d))) := by
    intro d
    ring
  simp only [f,← Finset.mul_sum]
  rw [sub_eq_iff_eq_add.mp (split_charge x y i a)]
  ring

end LeanNewton.Packet
end
