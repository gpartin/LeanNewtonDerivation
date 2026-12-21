import Electron.Fold
import Electron.HalfTurn
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

def coverBoth (o : CubicSite) (D : Patch) := D ∪ D.image (flip o)

private theorem miss {D : Patch} {o i : CubicSite} (h : i ∉ coverBoth o D) :
    i ∉ D ∧ flip o i ∉ D := by
  simp only [coverBoth,Finset.mem_union,not_or] at h
  exact ⟨h.1,fun u => h.2 (Finset.mem_image.mpr ⟨_,u,flipTwice o i⟩)⟩

theorem mixedOutside {o : CubicSite} (a : ℝ) {s : ℝ} (p : ∀ i, 0 ≤ pop s i)
    (i : CubicSite) (d : C19Neighbor) (h : i ∉ coverBoth o (region o)) :
    mixedFlow o (trial o a s 2) i (nb i d) = 0 := by
  obtain ⟨u,v⟩ := miss h
  rw [splitFlow,mirrorStep,tailFlow (o:=o) (smaller (A:=core o) u)
    (around (A:=core o) u d) p a,tailFlow (o:=o) (smaller (A:=core o) v)
    (around (A:=core o) v (c19Reverse d)) p a]
  norm_num

theorem firstSite (o : CubicSite) (a s : ℝ) (i : CubicSite) :
    radialKick o a s 0 i = 19 * (coord o i * imbalance o (trial o a s 2) i) := by
  have c (l k : CubicSite) : flow (trial o a s 1) l k = 0 := still _ _ _ _ _
  have z : imbalance o (trial o a s 1) i = 0 := by
    simp [imbalance,splitFlow,c]
  simp only [radialKick,pairedKick,coord,z]
  ring

def signedSum (o : CubicSite) (a s : ℝ) :=
  ∑ i ∈ coverBoth o (region o), spatial o (trial o a s 2) i

theorem sevenDirections (o : CubicSite) (a : ℝ) {s : ℝ} (p : ∀ i, 0 ≤ pop s i) :
    second (toward o a s) 0 = 19 * signedSum o a s / total a := by
  have edge (i d) (h : nb i d ∉ coverBoth o (region o)) :
      mixedFlow o (trial o a s 2) i (nb i d) = 0 := by
    have e := mixedOutside a p (nb i d) (c19Reverse d) h
    rwa [reverseSite,reverseMixed o _ i,neg_eq_zero] at e
  have insideSum : (∑' i, radialKick o a s 0 i) =
      ∑ i ∈ coverBoth o (region o), radialKick o a s 0 i := by
    apply tsum_eq_sum
    intro i hi
    rw [firstSite]
    simp only [imbalance,fun d => mixedOutside a p i d hi,mul_zero,Finset.sum_const_zero]
  rw [(radialLaw o a s 0 (firstWindow o a p)).2,insideSum]
  simp only [firstSite,← Finset.mul_sum,foldLinks o _ _ edge,signedSum]

theorem sevenSign (o : CubicSite) {a s : ℝ} (nz : a ≠ 0) (p : ∀ i, 0 ≤ pop s i) :
    0 < second (toward o a s) 0 ↔ 0 < signedSum o a s := by
  rw [sevenDirections o a p,lt_div_iff₀ (totalPos nz),zero_mul]
  exact mul_pos_iff_of_pos_left (by norm_num)

theorem unchangedMotion (o : CubicSite) (a s : ℝ) (n : ℕ) :
    second (toward o (-a) s) n = second (toward o a s) n := by
  simp only [second,toward,unchangedCenter]

theorem signTest {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < slopeAt n a ∧ slopeAt n (-a) < 0 ∧
      ∀ s m, second (toward (diagonal (n+1)) (-a) s) m =
        second (toward (diagonal (n+1)) a s) m := by
  obtain ⟨pos,t⟩ := outwardSignal ha
  filter_upwards [t.eventually (lt_mem_nhds pos)] with n r
  have v : 0 < slopeAt n a := pos_of_mul_pos_right r (sq_nonneg _)
  exact ⟨v,by rw [oppositeSkew]; exact neg_neg_of_pos v,unchangedMotion _ a⟩

end LeanNewton.Electron.Wave
end
