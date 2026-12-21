import Electron.Fourier
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open LeanDirac MeasureTheory Set

/-- The native mass and all 18 C19 bonds keep the whole band below
the centered time stability threshold at tick 1/19. -/
theorem band (k : K3) : energy k ^ 2 < 1444 := by
  rw [modeSquare]
  have t : c19TransportSymbol k ≤ ∑ d : LeanDirac.C19Neighbor, LeanDirac.c19Weight d * 4 := by
    apply Finset.sum_le_sum
    intro d _
    apply mul_le_mul_of_nonneg_left _ (LeanDirac.c19_weight_positive d).le
    rw [c19Character,LeanDirac.normSq_one_sub_exp_I]
    linarith only [Real.neg_one_le_cos (LeanDirac.c19PhaseAngle k d)]
  have s : (∑ d : LeanDirac.C19Neighbor, LeanDirac.c19Weight d * 4) = 96 := by
    norm_num [LeanDirac.c19Weight,Fin.sum_univ_succ]
  linarith only [t,s]

def basis (i : CubicSite) (k : K3) := (cubicLatticeCharacter k i).re

theorem cb (i : CubicSite) : Continuous (basis i) := by
  unfold basis cubicLatticeCharacter latticePhase
  fun_prop

theorem cs : Continuous step := by
  have c : Continuous (fun k => energy k ^ 2) := by
    simp only [modeSquare,c19TransportSymbol,c19Character,LeanDirac.c19PhaseAngle,
      Complex.normSq_apply]
    fun_prop
  let f (x : ℝ) := 1 - (1/19:ℝ)^2*x/2
  let g (x : ℝ) := 1/19 * Real.sqrt (x*(1-(1/19:ℝ)^2*x/4))
  have e : (fun x : ℝ => V2.harmonicPhaseStep (1/19) x) =
      fun x => (f x : ℂ) + ↑(g x) * Complex.I := by
    funext x
    exact (Complex.re_add_im _).symm
  have h : Continuous (fun x : ℝ => V2.harmonicPhaseStep (1/19) x) := by
    rw [e]
    unfold f g
    fun_prop
  exact (h.comp c).star

theorem basisMean (i : CubicSite) : (∫ k, basis i k ∂μ) = vol * delta i := by
  have c : Continuous (fun k => cubicLatticeCharacter k i) := by
    unfold cubicLatticeCharacter latticePhase
    fun_prop
  refine (integral_re (integrable c)).trans ?_
  rw [point]
  simp

def term (m : ℕ) (i : CubicSite) (k : K3) :=
  (basis i k : ℂ) * (star (step k) * step k ^ m)

/-- The packet focuses on site zero at the second input layer. -/
def packet (m : ℕ) (i : CubicSite) : ℂ := (∫ k, term m i k ∂μ) / ↑vol

theorem ct (m : ℕ) (i : CubicSite) : Continuous (term m i) :=
  (Complex.continuous_ofReal.comp (cb i)).mul (cs.star.mul (cs.pow m))

theorem unit (k : K3) : star (step k) * step k = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,(centeredMode (band k)).1]
  simp

theorem focus (i : CubicSite) : packet 1 i = ↑(delta i) := by
  simp only [packet,term,pow_one,unit,mul_one,integral_complex_ofReal,basisMean,
    Complex.ofReal_mul]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr volPos.ne')

theorem priorPositive : 0 < (packet 0 0).im := by
  have u : (∫ k, basis 0 k ∂μ) = vol := by simp [basisMean,delta]
  have b : basis 0 = fun _ => 1 := by
    funext k
    simp [basis,cubicLatticeCharacter,latticePhase]
  have m : 0 < μ Set.univ := by
    by_contra! g
    have e : μ = 0 := by
      ext s _
      exact le_antisymm ((measure_mono (subset_univ s)).trans g) (bot_le)
    rw [e] at u
    simp at u
    exact volPos.ne u
  have p : 0 < ∫ k, (term 0 0 k).im ∂μ := by
    have t (k) : 0 < (term 0 0 k).im := by
      simpa [term,b] using (centeredMode (band k)).2.1
    rw [integral_pos_iff_support_of_nonneg (fun k => (t k).le) (integrable (Complex.continuous_im.comp (ct 0 0)))]
    rwa [show Function.support (fun k => (term 0 0 k).im) = univ from
      Set.eq_univ_of_forall fun k => (t k).ne']
  have e : (∫ k, (term 0 0 k).im ∂μ) = (∫ k, term 0 0 k ∂μ).im :=
    integral_im (integrable (ct 0 0))
  rw [e] at p
  rw [packet,Complex.div_ofReal_im]
  exact div_pos p volPos

end LeanNewton.Electron.Wave
end
