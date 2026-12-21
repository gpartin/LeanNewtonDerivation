import Electron.Evolution
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- Add only the transverse electron polarization to the populated source.
There is no truncation of the required older sample. -/
def older (o : CubicSite) (a s : ℝ) : Q :=
  let b := LightDeflection.Matter.before 0 prior 0 s
  ⟨fun i => ![(a:ℂ) * packet 0 (i-o),0,b.psi i 2],b.chi⟩

def newer (o : CubicSite) (a s : ℝ) := now (fun i => delta (i-o)) a s
def trial (o : CubicSite) (a s : ℝ) := evolve (1/19) (older o a s) (newer o a s)
def weight (o : CubicSite) (a s : ℝ) (n : ℕ) (i : CubicSite) :=
  -excess (trial o a s) (trial o 0 s) n i

theorem released (o : CubicSite) (a s : ℝ) :
    Stage1.FreelyEvolves (1/19) (trial o a s) ∧
    ∀ i, (trial o a s 0).psi i 0 = (a:ℂ)*packet 0 (i-o) ∧
      (trial o a s 1).psi i 0 = (a:ℂ)*packet 1 (i-o) :=
  ⟨free _ _ _,fun i => ⟨rfl, by rw [focus,← Complex.ofReal_mul]; rfl⟩⟩

def total (a : ℝ) := 19 * a^2 * (packet 0 0).im

theorem totalPos {a : ℝ} (p : a ≠ 0) : 0 < total a :=
  mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero p)) priorPositive

theorem launchWeight (o : CubicSite) (a s : ℝ) (i : CubicSite) :
    weight o a s 0 i = if i = o then total a else 0 := by
  by_cases b : i = o
  · subst i
    simp [weight,excess,trial,evolve,older,newer,charge,LeanGauge.Matter.charge,
      LeanGauge.Matter.cross,asState,now,Fin.sum_univ_succ,Complex.mul_im,delta,total]
    ring
  · simp [weight,excess,trial,evolve,older,newer,charge,LeanGauge.Matter.charge,
      LeanGauge.Matter.cross,asState,now,Fin.sum_univ_succ,delta,b,sub_eq_zero]

/-- Exact continuity without the earlier two-layer support assumption. -/
theorem changeWeight (o : CubicSite) (a s : ℝ) (n : ℕ) (i : CubicSite) :
    weight o a s (n+1) i - weight o a s n i =
      (1/19)*∑ d, 2*c19Weight d*(flow (trial o a s (n+1)) i (nb i d) -
        flow (trial o 0 s (n+1)) i (nb i d)) := by
  unfold weight excess
  rw [neg_sub_neg,forced (released o a s).1 n,forced (released o 0 s).1 n]
  rw [show ∀ x y u v : ℝ, x-y-(u-v)=(v-y)-(u-x) by intros; ring,
    continuity,continuity,← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem stillWeight (o : CubicSite) (a s : ℝ) (i : CubicSite) :
    weight o a s 1 i = if i = o then total a else 0 := by
  rw [← launchWeight o a s i]
  apply sub_eq_zero.mp
  rw [changeWeight]
  have z (t : ℝ) (j : CubicSite) : flow (trial o t s 1) i j = 0 := still _ _ _ _ _
  simp [z]

/-- The relative first moment is measured on every finite aperture. -/
def center (D : Patch) (o : CubicSite) (a s : ℝ) (n : ℕ) (axis : Fin 3) :=
  (∑ i ∈ D, ((i axis:ℝ) - o axis) * weight o a s n i) / total a

theorem startsAtRest (D : Patch) (o : CubicSite) (a s : ℝ) (j : Fin 3) :
    center D o a s 0 j = 0 ∧ center D o a s 1 j = 0 := by
  simp [center,launchWeight,stillWeight]

end LeanNewton.Electron.Wave
end
