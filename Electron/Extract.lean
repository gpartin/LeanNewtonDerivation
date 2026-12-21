import Electron.PhasePair
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- All other terms in the folded sum. Preserve the other six directions
at the focus and all seven at every other site, including source sites. -/
def restLinks (o : CubicSite) (q : Q) :=
  (∑ d ∈ inwardDirections.erase 15,
    -(2 * projection d) * c19Weight d * mixedFlow o q o (nb o d)) +
  ∑ i ∈ (coverBoth o (region o)).erase o, spatial o q i

private theorem takeOne (R : CubicSite → Patch) (h : ∀ x, x ∈ R x) (o : CubicSite) (q : Q) :
    ∑ i ∈ coverBoth o (R o), spatial o q i =
    -(2 * projection 15) * c19Weight 15 * mixedFlow o q o (nb o 15) +
    ((∑ d ∈ inwardDirections.erase 15,
      -(2 * projection d) * c19Weight d * mixedFlow o q o (nb o d)) +
      ∑ i ∈ (coverBoth o (R o)).erase o, spatial o q i) := by
  have u : o ∈ coverBoth o (R o) := Finset.mem_union_left _ (h o)
  have v : (15:C19Neighbor) ∈ inwardDirections := by simp [inwardDirections]
  rw [← Finset.add_sum_erase _ _ u,← add_assoc]
  exact congrArg (fun x => x + ∑ i ∈ (coverBoth o (R o)).erase o, spatial o q i)
    (Finset.add_sum_erase _ (fun d => -(2*projection d)*c19Weight d*
      mixedFlow o q o (nb o d)) v).symm

theorem allLinks (n : ℕ) (a s : ℝ) :
    signedSum (diagonal (n+1)) a s =
      centerLink n a s + restLinks (diagonal (n+1)) (frame n a s) := by
  unfold signedSum centerLink restLinks frame
  refine takeOne region ?_ (diagonal (n+1)) (trial (diagonal (n+1)) a s 2)
  intro i
  simp only [belongs]

def pairTerm (n : ℕ) (a s : ℝ) :=
  phaseFactor (frame n a s) (diagonal (n+1)) (diagonal (n+2)) *
    (scale a * rad s (diagonal (n+1)) * s *
      (c19SliceKernel (diagonal n) - c19SliceKernel (diagonal (n+2))))

def balanceTerm (n : ℕ) (a s : ℝ) :=
  remainder (frame n a s) (diagonal (n+1)) (diagonal n) (diagonal (n+2)) +
    restLinks (diagonal (n+1)) (frame n a s)

theorem firstGravity (n : ℕ) (a : ℝ) {s : ℝ} (p : ∀ i, 0 ≤ pop s i) :
    second (toward (diagonal (n+1)) a s) 0 =
      19 * (pairTerm n a s + balanceTerm n a s) / total a := by
  rw [sevenDirections _ a p,allLinks,centerLinkLaw,add_assoc]
  rfl

theorem firstThreshold (n : ℕ) {a s : ℝ} (ha : a ≠ 0) (p : ∀ i, 0 ≤ pop s i) :
    0 < second (toward (diagonal (n+1)) a s) 0 ↔
      -pairTerm n a s < balanceTerm n a s := by
  rw [sevenSign _ ha p,allLinks,centerLinkLaw,add_assoc]
  unfold pairTerm balanceTerm
  exact (show ∀ x y : ℝ, 0 < x+y ↔ -x < y by intros; constructor <;> intro <;> linarith) _ _

end LeanNewton.Electron.Wave
end
