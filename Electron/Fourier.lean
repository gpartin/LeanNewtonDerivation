import Electron.Spectrum
import Mathlib.MeasureTheory.Integral.Pi
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open LeanDirac MeasureTheory Set

open private c19_frequency_integral_cos from LeanGravityDerivation.Stage2.C19GreenSlices

abbrev K3 := LeanDirac.LatticeMomentum
def box : Set K3 := Set.univ.pi (fun _ => c19FrequencyInterval)
def μ : Measure K3 := volume.restrict box
def vol := (2 * Real.pi)^3
theorem volPos : 0 < vol := by unfold vol; positivity

theorem integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : K3 → E} (h : Continuous f) : Integrable f μ :=
  h.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

private theorem sinIntegral (n : ℤ) :
    (∫ x in c19FrequencyInterval, Real.sin ((n : ℝ)*x)) = 0 := by
  have h : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [c19FrequencyInterval,setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le h]
  by_cases hn : n = 0
  · simp [hn]
  have d (x : ℝ) : HasDerivAt
      (fun y => -Real.cos ((n:ℝ)*y)/(n:ℝ)) (Real.sin ((n:ℝ)*x)) x := by
    have ne : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    convert (((Real.hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul (n:ℝ))).neg).div_const
      (n:ℝ) using 1
    · rfl
    · simp only [id_eq]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

def axis (n : ℤ) (x : ℝ) := Complex.exp (Complex.I * ↑(x * (n:ℝ)))

theorem axisIntegral (n : ℤ) :
    (∫ x in c19FrequencyInterval, axis n x) = if n = 0 then (↑(2*Real.pi):ℂ) else 0 := by
  have h : IntegrableOn (axis n) c19FrequencyInterval :=
    (show Continuous (axis n) by unfold axis; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have f (x) : axis n x = ↑(Real.cos ((n:ℝ)*x)) + ↑(Real.sin ((n:ℝ)*x))*Complex.I := by
    rw [axis,mul_comm x,mul_comm Complex.I,Complex.exp_ofReal_mul_I]
  have r (x) : RCLike.re (axis n x) = Real.cos ((n:ℝ)*x) := by
    change (axis n x).re = _
    rw [f,Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have t (x) : RCLike.im (axis n x) = Real.sin ((n:ℝ)*x) := by
    change (axis n x).im = _
    rw [f,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  apply Complex.ext
  · refine (integral_re h).symm.trans ?_
    simp_rw [r,c19_frequency_integral_cos]
    split <;> simp
  · refine (integral_im h).symm.trans ?_
    simp_rw [t,sinIntegral]
    split <;> simp

def delta (i : CubicSite) : ℝ := if i = 0 then 1 else 0

theorem point (i : CubicSite) :
    (∫ k, cubicLatticeCharacter k i ∂μ) = ↑(vol * delta i) := by
  have m : μ = Measure.pi (fun _ : Fin 3 => volume.restrict c19FrequencyInterval) := by
    rw [μ,box,volume_pi,Measure.restrict_pi_pi]
  have f (k : K3) : cubicLatticeCharacter k i = ∏ j, axis (i j) (k j) := by
    simp only [cubicLatticeCharacter,latticePhase,Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum,axis]
  simp_rw [f]
  rw [m,integral_fintype_prod_eq_prod (fun j : Fin 3 => axis (i j))]
  simp_rw [axisIntegral]
  by_cases h : i = 0
  · simp [h,delta,vol]
  obtain ⟨j,hj⟩ : ∃ j, i j ≠ 0 := not_forall.mp (fun g => h (funext g))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
  simp [delta,h]

end LeanNewton.Electron.Wave
end
