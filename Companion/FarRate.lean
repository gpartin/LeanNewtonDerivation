import Companion.FarJets
noncomputable section
namespace LeanNewton.Far
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LeanNewton.Weak LeanNewton.Weak.Drift LeanNewton.Weak.Drift.Certificate
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 700000

open LightDeflection.PairReflection
open LeanNewton.Weak.Drift.Certificate.Cert

private theorem mirrorRate (k : ℕ) (p : P) :
    HasFar (fun n => localRate n (k+1) (loc n p) +
      localRate n (k+1) (Weak.flip n (loc n p))) := by
  obtain ⟨l,t⟩ := (mirrorJets (k+1) p).area.2
  have v (d : C19Neighbor) := (mirrorJets (k+1) (shift p d)).area.1
  choose z hz using v
  let Z := ∑ d, ↑(c19Weight d * (jump d:ℝ) : ℝ) * z d
  have w : ∀ᶠ n in atTop, fluxR n k (loc n p) = Z := by
    filter_upwards [eventually_all.mpr hz] with n h
    apply Finset.sum_congr rfl
    intro d _
    have e : rel (loc n p) (nb (loc n p) d) = (jump d:ℝ) := by
      simp [jump,rel,lateral,stepAt]; ring
    rw [e,loc_step,(h d).1]
  refine ⟨_,((Complex.continuous_im.tendsto _).comp (t.star.mul_const Z)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop k,w] with n hn e
  rw [local_fluxR,local_fluxR,flip_fluxR hn k le_rfl,e]
  simp [Weak.skew,Complex.mul_re,Complex.mul_im,pow_two]
  ring

theorem farRate (k : ℕ) : HasFar (fun n => layerRate n k) := by
  cases k with
  | zero =>
    have z (n : ℕ) (i : CubicSite) (j : Fin 3) : component n 0 i j 0 = 0 := by
      change W (history 0 1) i j = 0
      rw [axialArea (gravityAxial 0 1 i)]
      rfl
    exact ⟨0,by simp [layerRate,bondRate,z]⟩
  | succ k =>
    let f (n : ℕ) (p : P) := localRate n (k+1) (loc n p) +
      localRate n (k+1) (Weak.flip n (loc n p))
    have sum (ps : List P) : HasFar (fun n => (ps.map (f n)).sum) := by
      induction ps with
      | nil => exact ⟨0,by simp⟩
      | cons p ps ih =>
        obtain ⟨x,t⟩ := mirrorRate k p
        obtain ⟨y,u⟩ := ih
        exact ⟨x+y,by simpa only [List.map_cons,List.sum_cons,mul_add,f] using t.add u⟩
    obtain ⟨l,t⟩ := sum (shell k)
    refine ⟨l,t.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [paired n k hn]

theorem farSum (k : ℕ) : HasFar (fun n => rateSum n k) := by
  induction k with
  | zero => exact ⟨0,by simp [rateSum]⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := ih
    obtain ⟨y,u⟩ := farRate k
    exact ⟨x+y,by simpa only [rateSum,Finset.sum_range_succ,mul_add] using t.add u⟩

end LeanNewton.Far
end
