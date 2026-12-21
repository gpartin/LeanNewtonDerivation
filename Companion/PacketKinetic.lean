import Companion.DriftInvariant
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LightDeflection.Dynamic.Flyby

def dot (x y : ℂ) : ℝ := (star x * y).re

/-- A one-bond margin around the current support. -/
def Inside (D : Patch) (F : CubicSite → C3) : Prop :=
  ∀ i, i ∉ D → F i = 0 ∧ ∀ d, F (nb i d) = 0

theorem live_inside {p b : ℕ → Q} {A D : Patch} (body : Dressed p b A) (n : ℕ)
    (cover : reach A (n+1) ⊆ D) : Inside D (W (p (n+1))) := by
  have off (i) (hi : i ∉ reach A n) : W (p (n+1)) i = 0 :=
    axialArea (toAxial (footprint body.body body.background body.support n i hi).2
      (body.aligned _ i))
  intro i hi
  have outside : i ∉ expand (reach A n) := fun h => hi (cover h)
  exact ⟨off _ (smaller outside), fun d => off _ (around outside d)⟩

def kinetic (F : CubicSite → C3) (i j : CubicSite) (k : Fin 3) :=
  dot (lap F i k) (F j k) - dot (F i k) (lap F j k)

private theorem expand_kinetic (F : CubicSite → C3) (i j : CubicSite) (k : Fin 3) :
    kinetic F i j k = ∑ e, c19Weight e *
      (dot (F i k) (F (nb j e) k) - dot (F (nb i e) k) (F j k)) := by
  simp only [kinetic,lap,scalarC19Laplacian,dot,star_sum,Finset.sum_mul,
    Finset.mul_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp [nb,Complex.mul_re,Complex.mul_im]
  ring

/-- The translation-invariant kinetic term exerts no net force.
No Fourier assumption or infinite-sum interchange is needed. -/
theorem kinetic_cancel {D : Patch} {F : CubicSite → C3} (inside : Inside D F)
    (d : C19Neighbor) (k : Fin 3) :
    ∑ i ∈ D, kinetic F i (nb i d) k = 0 := by
  let T : LightDeflection.Dynamic.Flyby.Bond := fun i e =>
    dot (F i k) (F (nb (nb i d) e) k) - dot (F (nb i e) k) (F (nb i d) k)
  have rev (i e) : T (nb i e) (c19Reverse e) = -T i e := by
    unfold T
    rw [commuteStep (nb i e) d _,reverseSite,commuteStep i e d,neg_sub]
  have hw : evenBond (fun _ e => c19Weight e) := fun _ e => weightBack e
  have a := bondInterior rev hw D
  simp only [LightDeflection.Dynamic.interior,Finset.sum_filter,Finset.sum_product] at a
  rw [← a]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_kinetic]
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : nb i e ∈ D
  · simp only [z,ite_true,T]
  have zi := (inside _ z).2 (c19Reverse e)
  rw [reverseSite] at zi
  simp [z,(inside _ z).1,zi,dot]

def dir (i : CubicSite) (d : C19Neighbor) :=
  (inwardChart (nb i d) - inwardChart i) * c19Weight d

def total (D : Patch) (f : CubicSite → CubicSite → Fin 3 → ℝ) :=
  ∑ i ∈ D, ∑ d, ∑ k, dir i d * f i (nb i d) k

theorem kinetic_zero {D : Patch} {F : CubicSite → C3} (inside : Inside D F) :
    total D (kinetic F) = 0 := by
  have eq (i d) : dir i d = -(LightDeflection.Dynamic.skew d : ℝ)/2 * c19Weight d := by
    rw [dir,inwardChart,inwardChart,lateralStep,Int.cast_add]
    ring
  unfold total
  simp only [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.mul_sum,kinetic_cancel inside,mul_zero]

end LeanNewton.Packet
end
