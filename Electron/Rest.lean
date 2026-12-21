import Companion.CollectiveWitness
import FieldBridge
noncomputable section
namespace LeanNewton.Electron
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 400000

open FreeDiracSector

/-- The native signed phase charge is negative on the electron
positive-frequency convention. This is not an electric charge. -/
theorem restCharge :
    LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0 (fun _ => 0) rest = 4 ∧
    (∀ j, LeanDirac.uniformPhaseSpaceCurrent j LeanDirac.chi0 (fun _ => 0) rest = 0) ∧
    LeanDirac.uniformNativePhaseDensity rest.1 rest.2 = -19 := by
  obtain ⟨d,j,_⟩ := rest_mode
  have e := LeanDirac.uniform_positive_rest_density_noether_bridge LeanDirac.chi0
    (by norm_num [LeanDirac.chi0]) (![1,0] : LeanDirac.UniformCell2)
  change LeanDirac.chi0 * LeanDirac.uniformPhaseSpaceDensity LeanDirac.chi0
    (fun _ => 0) rest = -4 * LeanDirac.uniformNativePhaseDensity rest.1 rest.2 at e
  rw [d,LeanDirac.chi0] at e
  exact ⟨d,j,by linarith only [e]⟩

/-- Centered vacuum root in the orientation of the Dirac rest mode.
No substitution of a continuum exponential for the discrete step. -/
def root := star (V2.harmonicPhaseStep (1/19) (LeanDirac.chi0^2))
def prior : Prior := fun _ _ => root

theorem rootLaw :
    Complex.normSq root = 1 ∧ root^2 = root - 1 ∧ root.im < 0 ∧
    root.re = 1/2 ∧ rest.1 0 = 1 ∧ rest.1 1 = 0 ∧ rest.2 0 = -Complex.I * 19 := by
  have h := V2.harmonic_phase_step_laws (1/19) (LeanDirac.chi0^2)
    (by norm_num [V2.centeredPhaseRateSq,LeanDirac.chi0])
  have q := h.2
  norm_num [LeanDirac.chi0] at q
  refine ⟨?_,?_,?_,?_,rfl,rfl,?_⟩
  · simpa only [root,Complex.star_def,Complex.normSq_conj] using h.1
  · have b := congrArg (star : ℂ → ℂ) q
    norm_num [root,LeanDirac.chi0,star_pow] at b ⊢
    exact b
  · simp [root,V2.harmonicPhaseStep,V2.centeredPhaseRateSq,LeanDirac.chi0]
    norm_num
  · norm_num [root,V2.harmonicPhaseStep,LeanDirac.chi0]
  · norm_num [rest,LeanDirac.uniformRestPositivePhase,LeanDirac.chi0]

/-- The populated reference is different even at zero source. -/
theorem populatedMismatch (i : CubicSite) :
    root.im < 0 ∧ 0 < (tuned i 0).im ∧ root.re ≠ (tuned i 0).re := by
  refine ⟨rootLaw.2.2.1,by simpa [tuned,pitchZero] using positiveS,?_⟩
  simp only [rootLaw.2.2.2.1,tuned,turnZero]
  intro e
  have h := sinLaw
  rw [← e] at h
  linarith only [h,rangeU.2]

def run (v : Shape) (a s : ℝ) := probe v prior a s

def signed (v : Shape) (a s : ℝ) (i : CubicSite) :=
  (1/19:ℝ) * (charge (run v a s 0) (run v a s 1) i -
    charge (run v 0 s 0) (run v 0 s 1) i)

theorem release (v : Shape) (a s : ℝ) :
    Stage1.FreelyEvolves (1/19) (run v a s) ∧
    (∀ i j, flow (run v a s 1) i j = 0) ∧
    ∀ i, signed v a s i = root.im * (a*v i)^2 := by
  refine ⟨freeProbe _ _ _ _,still _ _ _,?_⟩
  intro i
  simp [signed,run,probe,evolve,charge,LeanGauge.Matter.charge,
    LeanGauge.Matter.cross,asState,LightDeflection.Matter.before,now,prior,Fin.sum_univ_succ,Complex.mul_im,Complex.mul_re]
  ring

end LeanNewton.Electron
end
