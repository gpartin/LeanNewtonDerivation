import Companion.Overshoot
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

/-- The projected current on the *original bond*, without the shell.
Here the orientation is from the outer site to the inner site. -/
theorem link_rate (n : ℕ) (hn : 2 ≤ n) :
    722 * deriv (fun s => stream n s 0 (far n) (home n)) 0 ≤ -17.2 * G n := by
  have e : nb (far n) 15 = home n := (radialLink (home n)).1.near
  have y : rel (home n) (far n) = 2 := by
    simp [rel,lateral,far,outward,mirror]; ring
  have r : rel (far n) (home n) = -2 := by unfold rel at y ⊢; linarith only [y]
  have c : c19Weight 15 = 1 := by norm_num [c19Weight]
  have d := oriented n hn (far n) 15
  simp only [e,show inwardChart (home n) - inwardChart (far n) = 1 from (radialLink (home n)).2,c,one_mul] at d
  have h : imageAt n (home n) = inner 1 := core_image n
    (by simp [pair,LightDeflection.Release.pairSet,home])
  have f : imageAt n (far n) = inner 1 := core_image n
    (by simp [pair,LightDeflection.Release.pairSet,far,home])
  have v : grad n (home n) - grad n (far n) = (G n:ℂ) * changeAt 1 1 1 25 := by
    change oddG n (home n) = _
    rw [reflected_grad,mask_home,count_home,sector_home,change_split,change_split 1 1 1 25]
    simp only [G,Complex.ofReal_mul,Complex.ofReal_one]
    ring
  have a : skew (grad n (home n)) (inner 1) - skew (grad n (far n)) (inner 1) =
      G n * skew (changeAt 1 1 1 25) (inner 1) := by
    have t := congrArg (fun x => skew x (inner 1)) v
    simp [skew,Complex.mul_im,Complex.mul_re,sub_mul] at t ⊢
    linear_combination t
  have b : nb (home n) (c19Reverse 15) = far n := by
    exact (congrArg (fun j => nb j (c19Reverse 15)) e).symm.trans (reverseSite _ _)
  rw [d.deriv]
  simp only [part,b,weightBack,c,e,h,f,r,y]
  obtain ⟨u,_,z,_⟩ := constants 1 (by norm_num [Set.mem_Icc])
  linarith only [a,mul_le_mul_of_nonneg_left (hub_core z u) (gap_pos n (by omega)).le]

open private per_source from Companion.Symmetry

attribute [local irreducible] stream base flow

private theorem compare_flux {F p D J : ℝ} (hp : 0 < p) (hd : 0 < D)
    (hf : 1/19*(p*D) = 2/19*F) (hj : J + 0.695*D < 0) :
    0 < F ∧ p*J < -1.39 * F := by
  constructor
  · linarith only [hf,mul_pos hp hd]
  · linarith only [hf,mul_neg_of_pos_of_neg hp hj]


private theorem nearby {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (lim : Tendsto (fun s => f s 0 / s + 0.695 * (g s / s)) (𝓝[>] 0)
      (𝓝 (deriv (fun s => f s 0) 0 + 0.695 * deriv g 0)))
    (lt : deriv (fun s => f s 0) 0 + 0.695 * deriv g 0 < 0)
    (cont : ∀ s, Continuous (f s)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, f s (a^2) + 0.695*g s < 0 := by
  filter_upwards [lim.eventually (gt_mem_nhds lt),self_mem_nhdsWithin] with s v hs
  change f s 0 / s + 0.695 * (g s / s) < 0 at v
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (show 0 < s from hs),zero_mul] at v
  have c : Continuous (fun a : ℝ => f s (a^2) + 0.695*g s) :=
    ((cont s).comp (by fun_prop : Continuous (fun a : ℝ => a^2))).add continuous_const
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  exact c.continuousAt.eventually (gt_mem_nhds (by simpa using v))

/-- Compare actual directed currents on the same central link. -/
theorem link_turn (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < flow (q n a s 2) (far n) (home n) ∧
      flow (q n a s 3) (far n) (home n) < -1.39 * flow (q n a s 2) (far n) (home n) := by
  have p : 0 < n := by omega
  have z : stream n 0 0 (far n) (home n) = 0 := by
    have u : imageAt n (home n) = inner 1 := core_image n
      (by simp [pair,LightDeflection.Release.pairSet,home])
    have v : imageAt n (far n) = inner 1 := core_image n
      (by simp [pair,LightDeflection.Release.pairSet,far,home])
    simp [stream,bilinear,zero_image,u,v,Complex.mul_im]
    ring
  have lim := (per_source _ (smooth_stream n p (far n) (home n)) z).add
    ((per_source _ (smooth_base n p) (reference_zero n p).2).const_mul 0.695)
  have lt : deriv (fun s => stream n s 0 (far n) (home n)) 0 + 0.695 * deriv (base n) 0 < 0 := by
    linarith only [link_rate n hn,first_bound n p,gap_pos n p]
  have turn := nearby (f:=fun s z => stream n s z (far n) (home n)) (g:=base n)
    lim lt (fun s => stream_cont n s (far n) (home n))
  filter_upwards [turn,prepared n p] with s neg u
  obtain ⟨h,_,_,l,t⟩ := u
  filter_upwards [neg,self_mem_nhdsWithin] with a va ha
  obtain ⟨link,chart⟩ := radialLink (home n)
  have b : Dressed (q n a s) (history s) {far n,home n} := dressed_pair n a h
  have off : ∀ i ∉ ({far n,home n} : Patch), W (q n a s 2) i = 0 :=
    noOuter (pair n) (driveAt (home n) 0) a h
  have x := (shortCenter b link rfl off inwardChart).2
  rw [chart,mul_one] at x
  change track n a s 2 - track n a s 1 =
    (2/19)*flow (q n a s 2) (far n) (home n) / After.load n s at x
  rw [distance n a h 1 (by decide)] at x
  have f := (div_left_inj₀ l.ne').mp x
  change 1/19*flux n (q n a s 2) = _ at f
  rw [first_flux n a h] at f
  rw [weak_current n a h]
  have a2 := sq_pos_of_pos (show 0 < a from ha)
  exact compare_flux a2 t f va

end LeanNewton.Weak
end
