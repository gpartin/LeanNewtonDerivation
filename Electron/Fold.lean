import Electron.Radial
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

open LightDeflection.Dynamic.Flyby

def coord (o i : CubicSite) : ℝ :=
  (((i 2:ℝ) - o 2) - ((i 1:ℝ) - o 1))/2

def projection (d : C19Neighbor) : ℝ :=
  ((c19Coord 2 d:ℝ) - c19Coord 1 d)/2

theorem offsetLaw (o i : CubicSite) (d : C19Neighbor) :
    coord o (nb i d) = coord o i + projection d := by
  simp only [coord,projection]
  change (((↑(i 2 + c19Coord 2 d):ℝ) - o 2) - (↑(i 1 + c19Coord 1 d) - o 1))/2 = _
  push_cast
  ring

/-- Positive displacement is toward the origin. Four directions have
zero projection, and each of the other seven has a reverse partner. -/
def inwardDirections : Finset C19Neighbor := {3,4,6,8,11,13,15}

theorem directions (d : C19Neighbor) :
    d ∈ inwardDirections ↔ 0 < projection d := by
  fin_cases d <;> norm_num [inwardDirections,projection,c19Coord]

def spatial (o : CubicSite) (q : Q) (i : CubicSite) :=
  ∑ d ∈ inwardDirections, -(2 * projection d) * c19Weight d * mixedFlow o q i (nb i d)

/-- Reverse endpoints once. Does not require a compact field, only zero
mixed current across this particular boundary. -/
theorem foldLinks (o : CubicSite) (q : Q) (D : Patch)
    (closedEdge : ∀ i d, nb i d ∉ D → mixedFlow o q i (nb i d) = 0) :
    ∑ i ∈ D, coord o i * imbalance o q i = ∑ i ∈ D, spatial o q i := by
  let T : LightDeflection.Dynamic.Flyby.Bond := fun i d => c19Weight d * mixedFlow o q i (nb i d)
  have rev : ∀ i d, T (nb i d) (c19Reverse d) = -T i d := by
    intro i d
    unfold T
    rw [weightBack,reverseSite,reverseMixed o q i,mul_neg]
  have sym : evenBond (fun i d => 2 * max (coord o i) (coord o (nb i d))) := by
    intro i d
    simp only [reverseSite,max_comm]
  have z := bondInterior rev sym D
  simp only [LightDeflection.Dynamic.interior,Finset.sum_filter,Finset.sum_product] at z
  rw [← sub_zero (∑ i ∈ D, coord o i * imbalance o q i),← z,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have filt : inwardDirections = Finset.univ.filter (fun d => 0 < projection d) := by
    ext d
    simp [directions]
  rw [spatial,filt,Finset.sum_filter,imbalance,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : nb i d ∈ D
  · simp only [h,ite_true,T,offsetLaw]
    split
    next e => rw [max_eq_right (by linarith)]; ring
    next e => rw [max_eq_left (by linarith)]; ring
  · simp [h,closedEdge i d h]

end LeanNewton.Electron.Wave
end
