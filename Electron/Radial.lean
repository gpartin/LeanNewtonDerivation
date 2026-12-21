import Electron.Interference
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

def reflectAt (o : CubicSite) : CubicSite ≃ CubicSite :=
  ⟨flip o,flip o,flipTwice o,flipTwice o⟩

private theorem reindex (e : CubicSite ≃ CubicSite) {f g : CubicSite → ℝ}
    (p : Summable f) (h : ∀ i, g i = (f i + f (e i))/2) :
    HasSum g (∑' i, f i) := by
  have q : HasSum (fun i => f (e i)) (∑' i, f i) := e.hasSum_iff.mpr p.hasSum
  have b := ((p.hasSum.add q).mul_left (1/2)).congr_fun
    (g:=g) (fun i => by rw [h]; ring)
  rwa [show (1/2:ℝ)*((∑' i, f i)+(∑' i, f i)) = ∑' i, f i by ring] at b

theorem reduceFull (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3)
    (u : measurable o a s m j) (v : measurable o a s (m+1) j)
    (w : measurable o a s (m+2) j) :
    Summable (pairedKick o a s m j) ∧
    second (fun n => full o a s n j) m = (∑' i, pairedKick o a s m j i) / total a := by
  obtain ⟨p,e⟩ := wholeAcceleration o a s m j u v w
  have b := reindex (reflectAt o) (g:=pairedKick o a s m j) p (reduceSite o a s m j)
  exact ⟨b.summable, by rw [e,b.tsum_eq]⟩

/-- Inward on the diagonal (0,n,-n), in units of one diagonal link. -/
def toward (o : CubicSite) (a s : ℝ) (n : ℕ) :=
  (full o a s n 2 - full o a s n 1)/2

def radialKick (o : CubicSite) (a s : ℝ) (m : ℕ) (i : CubicSite) :=
  (pairedKick o a s m 2 i - pairedKick o a s m 1 i)/2

def window (o : CubicSite) (a s : ℝ) (m : ℕ) :=
  ∀ j, ∀ k, m ≤ k → k ≤ m+2 → measurable o a s k j

theorem radialLaw (o : CubicSite) (a s : ℝ) (m : ℕ) (h : window o a s m) :
    Summable (radialKick o a s m) ∧
    second (toward o a s) m = (∑' i, radialKick o a s m i) / total a := by
  have r (j) := reduceFull o a s m j (h j m le_rfl (by omega))
    (h j (m+1) (by omega) (by omega)) (h j (m+2) (by omega) le_rfl)
  have t := (((r 2).1.hasSum.sub (r 1).1.hasSum).mul_left (1/2)).congr_fun
    (g:=radialKick o a s m) (fun i => by unfold radialKick; ring)
  refine ⟨t.summable,?_⟩
  rw [t.tsum_eq]
  have x := (r 2).2
  have y := (r 1).2
  unfold second at x y ⊢
  unfold toward
  linear_combination x/2 - y/2

theorem firstWindow (o : CubicSite) (a : ℝ) {s : ℝ} (p : ∀ i, 0 ≤ pop s i) :
    window o a s 0 := fun j k _ h => early o a p j k h

theorem inward_iff (o : CubicSite) {a s : ℝ} (nz : a ≠ 0) (m : ℕ)
    (h : window o a s m) :
    0 < second (toward o a s) m ↔ 0 < ∑' i, radialKick o a s m i := by
  rw [(radialLaw o a s m h).2,lt_div_iff₀ (totalPos nz),zero_mul]

/-- Symmetric disturbances and any part of the imbalance constant in
time drop out even if the underlying fields oscillate. -/
theorem noChange (o : CubicSite) (a s : ℝ) (m : ℕ) (h : window o a s m)
    (c : ∀ i, imbalance o (trial o a s (m+2)) i = imbalance o (trial o a s (m+1)) i) :
    second (toward o a s) m = 0 := by
  rw [(radialLaw o a s m h).2]
  simp [radialKick,pairedKick,c]

end LeanNewton.Electron.Wave
end
