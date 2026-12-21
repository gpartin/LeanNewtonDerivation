import Electron.Tail
import Electron.Boundary
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

def profile (o : CubicSite) : Shape := fun i => delta (i-o)
def links (o i : CubicSite) := ∑ d, c19Weight d * profile o (nb i d)

theorem linked {o i : CubicSite} {d : C19Neighbor} (e : nb i d = o) :
    0 < links o i := by
  have pos (k : C19Neighbor) : 0 < c19Weight k := by
    unfold c19Weight
    split <;> norm_num
  apply Finset.sum_pos'
  · intro k _
    exact mul_nonneg (pos k).le (by unfold profile delta; split <;> norm_num)
  · exact ⟨d,Finset.mem_univ _,by simpa [profile,delta,e] using pos d⟩

theorem side {o i : CubicSite} (off : i ≠ o) (a s : ℝ) :
    (trial o a s 2).psi i 0 =
      ↑(H * (2/361) * rad s i * feed (profile o) a s i) - (a:ℂ)*packet 0 (i-o) ∧
    (trial o a s 2).chi i 0 =
      ↑(-(H * (2/361) * Real.sqrt (pop s i) * feed (profile o) a s i)) := by
  have p : profile o i = 0 := by simp [profile,delta,sub_eq_zero,off]
  obtain ⟨x,y⟩ := edgeLaw a s p
  refine ⟨?_,y⟩
  rw [← x]
  change (advance (1/19) (older o a s) (newer o a s)).psi i 0 =
    (advance (1/19) (LightDeflection.Matter.before (profile o) prior a s)
      (newer o a s)).psi i 0 - _
  simp only [advance,advanceRow,older,LightDeflection.Matter.before,
    Matrix.cons_val_zero,p,mul_zero,Complex.ofReal_zero]
  ring

theorem contact (o i : CubicSite) (a s : ℝ) :
    feed (profile o) a s i = rad s o * a * links o i := by
  unfold feed links
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases on : nb i k = o
  · rw [on]; ring
  · simp [profile,delta,sub_eq_zero,on]

theorem freeSide {i o : CubicSite} (off : i ≠ o) :
    packet 2 (i-o) = (↑((2/361:ℝ) * links o i):ℂ) - packet 0 (i-o) := by
  have p : packet 1 (i-o) = 0 := by simp [focus,delta,sub_eq_zero,off]
  have f (d) : packet 1 (nb (i-o) d) = ↑(profile o (nb i d)) := by
    have t : nb (i-o) d = nb i d - o := by
      funext j
      change i j - o j + c19Coord j d = i j + c19Coord j d - o j
      ring
    rw [t,focus]; rfl
  have z : scalarC19Laplacian infiniteGeometry (packet 1) (i-o) = -(links o i:ℂ) := by
    simp [scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,p,f,
      links,Finset.sum_neg_distrib]
  have r := centeredPacket 0 (i-o)
  rw [p,z] at r
  rw [r]
  push_cast
  ring

theorem departure {o i : CubicSite} (off : i ≠ o) (a s : ℝ) :
    ((trial o a s 2).psi i 0 - (a:ℂ)*packet 2 (i-o)).re =
      a * (2/361) * links o i * (rad s i * rad s o / 361 - 1) := by
  rw [(side off a s).1,contact,freeSide off]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,H]
  ring

theorem mixed {o i : CubicSite} (off : i ≠ o) {d : C19Neighbor} (e : nb i d = o)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s : ℝ in 𝓝 0, ((trial o a s 2).psi i 0 - (a:ℂ)*packet 2 (i-o)).re < 0 ∧
      ((trial o a s 2).chi i 0).re < 0 := by
  have c : ContinuousAt (fun s => rad s i * rad s o / 361) 0 := by
    unfold rad radius
    fun_prop
  have h : rad 0 i * rad 0 o / 361 < 1 := by norm_num [rad,radius]
  have p : profile o i = 0 := by simp [profile,delta,sub_eq_zero,off]
  have u : ∀ k, 0 ≤ profile o k := by intro k; unfold profile delta; split <;> norm_num
  have r := spill u p d (by simp [e,profile,delta]) ha
  filter_upwards [c.eventually (gt_mem_nhds h),r] with s b t
  rw [departure off,(side off a s).2,← (edgeLaw a s p).2]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos (mul_pos ha (by norm_num)) (linked e))
    (sub_neg.mpr b),t.2⟩

end LeanNewton.Electron.Wave
end
