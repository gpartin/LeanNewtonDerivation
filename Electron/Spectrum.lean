import Electron.Rest
import LeanDirac.BrillouinZoneAudit
import LeanDirac.SpectralTails
noncomputable section
namespace LeanNewton.Electron
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 400000

open LeanDirac

/-- The free positive branch uses one frequency per momentum. -/
def energy (k : LatticeMomentum) := freeFermionExactC19PositiveEnergy 19 k
def step (k : LatticeMomentum) := star (V2.harmonicPhaseStep (1/19) (energy k ^ 2))

theorem modal (k : LatticeMomentum) (q : UniformCell2) :
    let p := uniformPositiveFrequencyPhase (energy k) q
    uniformVacuumNativeGenerator 19 k p =
      ((fun i => -Complex.I * (energy k:ℂ) * p.1 i),
       (fun i => -Complex.I * (energy k:ℂ) * p.2 i)) :=
  positive_native_generator k q

theorem modeSquare (k : LatticeMomentum) :
    energy k ^ 2 = 361 + c19TransportSymbol k := by
  rw [energy,free_fermion_exact_c19_positive_energy_square,
    freeFermionExactC19EnergySq,uniformVacuumModalSquare]
  norm_num

theorem centeredMode {k : LatticeMomentum} (h : energy k ^ 2 < 1444) :
    Complex.normSq (step k) = 1 ∧ (step k).im < 0 ∧
    step k ^ 2 = ↑(2 - (1/19:ℝ)^2 * energy k ^ 2 : ℝ) * step k - 1 := by
  have t := free_fermion_exact_c19_positive_energy_ge_abs_mass 19 k
  have p : 0 < energy k := lt_of_lt_of_le (by norm_num : (0:ℝ) < |19|) t
  have b : 0 < V2.centeredPhaseRateSq (1/19) (energy k ^ 2) :=
    mul_pos (pow_pos p _) (by linarith only [h])
  have d := V2.harmonic_phase_step_laws (1/19) _ b.le
  refine ⟨?_,?_,?_⟩
  · simpa only [step,Complex.star_def,Complex.normSq_conj] using d.1
  · simp only [step,Complex.star_def,Complex.conj_im,V2.harmonicPhaseStep,neg_lt_zero]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr b)
  · have r := congrArg (star : ℂ → ℂ) d.2
    simpa [step,star_pow] using r

theorem samePhase (k : LatticeMomentum) :
    step k = root ↔ c19TransportSymbol k = 0 := by
  constructor
  · intro e
    have r := congrArg Complex.re e
    simp only [step,root,Complex.star_def,Complex.conj_re,V2.harmonicPhaseStep,
      LeanDirac.chi0,modeSquare] at r
    linarith only [r]
  · intro e
    unfold step root
    rw [modeSquare,e,LeanDirac.chi0]
    norm_num

/-- At the origin a one-site position has identical Fourier coefficients
at every k. A common rest multiplier is incompatible with the centered
positive branch even at the very first pair of samples. -/
theorem pointMismatch {a : ℂ} (p : a ≠ 0) :
    energy freeFermionPiAxisMomentum ^ 2 = 409 ∧
    step freeFermionPiAxisMomentum * a ≠ root * a := by
  rw [modeSquare,free_fermion_pi_axis_transport_exact]
  refine ⟨by norm_num,fun h => ?_⟩
  have z := (samePhase _).mp (mul_right_cancel₀ p h)
  rw [free_fermion_pi_axis_transport_exact] at z
  norm_num at z

theorem zeroMode : step (fun _ => 0) = root :=
  (samePhase _).mpr c19_transport_symbol_zero

/-- A spatially varying free positive packet cannot use one rest
multiplier on every active mode, even at arbitrarily small momentum. -/
theorem restOnly {k : LatticeMomentum} (box : InFundamentalBrillouinBox k)
    {a : ℂ} (p : a ≠ 0) (flat : step k * a = root * a) : k = fun _ => 0 :=
  c19_no_momentum_doublers k box ((samePhase k).mp (mul_right_cancel₀ p flat))

theorem releaseComponents (v : Shape) (a s : ℝ) (i : CubicSite) :
    let x := (↑(a * v i : ℝ) : ℂ)
    (run v a s 1).psi i 0 = x * FreeDiracSector.rest.1 0 ∧
    (run v a s 1).psi i 1 = x * FreeDiracSector.rest.1 1 ∧
    (run v a s 0).psi i 0 = star (step (fun _ => 0)) * x := by
  dsimp only
  rw [zeroMode,rootLaw.2.2.2.2.1,rootLaw.2.2.2.2.2.1,mul_one,mul_zero]
  exact ⟨rfl,rfl,rfl⟩

end LeanNewton.Electron
end
