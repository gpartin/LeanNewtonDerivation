import Electron.PhaseCost
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 820000
open MeasureTheory

theorem sameLag (o : CubicSite) (a : ℝ) : quadrature o a 0 = quadrature 0 a 0 := by
  simp [quadrature,coefficient,axialPsi,turnZero,LightDeflection.Matter.load,
    rad,pop,population,radius,K]

theorem weakLag : ∀ᶠ a : ℝ in 𝓝[>] 0, quadrature 0 a 0 < 0 := by
  have c : Continuous (fun a => quadrature 0 a 0) := by
    simp only [quadrature,coefficient,axialPsi,driven,shifted,Complex.star_def]
    fun_prop
  exact (c.continuousAt.eventually (gt_mem_nhds (strictLag 0))).filter_mono nhdsWithin_le_nhds

theorem lagContinuous (o : CubicSite) (a : ℝ) :
    ContinuousAt (fun s => quadrature o a s) 0 := by
  have b : ContinuousAt (fun s => pop s o) 0 := by
    unfold pop population radius w
    fun_prop (disch := norm_num)
  have r : ContinuousAt (fun s => rad s o) 0 := by unfold rad radius; fun_prop
  have l : ContinuousAt (fun s => LightDeflection.Matter.load o s) 0 := by
    unfold LightDeflection.Matter.load
    fun_prop
  have v : ContinuousAt (fun s => LightDeflection.Matter.turn o s) 0 := by
    unfold LightDeflection.Matter.turn
    fun_prop
  let f (x : ℝ) := 1 - (1/19:ℝ)^2*x/2
  let g (x : ℝ) := 1/19 * Real.sqrt (x*(1-(1/19:ℝ)^2*x/4))
  have e : (fun x : ℝ => V2.harmonicPhaseStep (1/19) x) =
      fun x => (f x : ℂ) + ↑(g x) * Complex.I := by
    funext x
    exact (Complex.re_add_im _).symm
  have h : Continuous (fun x : ℝ => V2.harmonicPhaseStep (1/19) x) := by
    rw [e]
    unfold f g
    fun_prop
  have z : ContinuousAt (fun s => V2.harmonicPhaseStep (1/19) (LightDeflection.Matter.load o s)) 0 :=
    h.continuousAt.comp l
  have co {f : ℝ → ℝ} (d : ContinuousAt f 0) : ContinuousAt (fun s => (f s : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp d
  have x : ContinuousAt (fun s => axialPsi o a s) 0 :=
    (co ((continuousAt_const.mul v).sub continuousAt_const)).sub z.star
  have y : ContinuousAt (fun s => driven a (rad s o) (LightDeflection.Matter.turn o s)) 0 :=
    (co (((continuousAt_const.mul v).sub continuousAt_const).sub
      (continuousAt_const.mul (r.pow 2)))).sub continuousAt_const
  have m : ContinuousAt (fun s => coefficient o a s) 0 :=
    ((co (continuousAt_const.mul b)).mul x).sub (continuousAt_const.mul y)
  exact Complex.continuous_im.continuousAt.comp (m.star.mul continuousAt_const)

def lagScale (a : ℝ) := a * χref * χref * quadrature 0 a 0 / 361

theorem transferLimit (n : ℕ) (a : ℝ) :
    Tendsto (fun s : ℝ => pairTerm n a s / s) (𝓝[>] 0)
      (𝓝 (lagScale a * slopeAt n a)) := by
  let o := diagonal (n+1)
  let i := diagonal (n+2)
  have no (k : ℕ) : diagonal (k+1) ≠ 0 := by
    intro e
    have h := congrFun e 1
    simp [diagonal] at h
    omega
  have d : i ≠ o := by
    intro e
    have h := congrFun e 1
    simp [i,o,diagonal] at h
  let f (s : ℝ) :=
    (a * rad s o * rad s i * quadrature o a s / 361) *
      (scale a * rad s o * (c19SliceKernel (diagonal n) - c19SliceKernel i))
  have u : ContinuousAt f 0 := by
    have b := lagContinuous o a
    have r (j : CubicSite) : ContinuousAt (fun s => rad s j) 0 := by unfold rad radius; fun_prop
    unfold f
    fun_prop
  have z : f 0 = lagScale a * slopeAt n a := by
    simp only [f,i,o,rad,radius,zero_mul,sub_zero,sameLag,lagScale,slopeEq]
  rw [← z]
  apply (u.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))).congr'
  filter_upwards [weakSources.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s p e
  have nz : s ≠ 0 := (show 0 < s from e).ne'
  rw [pairTerm,frame,phaseLaw (no n) (no (n+1)) d a s p]
  unfold f o i
  field_simp

private theorem negativeTransfer {f : ℝ → ℝ} {c : ℝ}
    (t : Tendsto (fun s => f s / s) (𝓝[>] (0:ℝ)) (𝓝 c)) (g : c < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, f s < 0 := by
  filter_upwards [t.eventually (gt_mem_nhds g),self_mem_nhdsWithin] with s r k
  have z : f s / s < 0 := r
  by_contra! nn
  exact z.not_ge (div_nonneg nn (show 0 < s from k).le)

theorem signedInverseSquare : ∀ᶠ a : ℝ in 𝓝[>] 0,
    lagScale a * amplitudeGain a < 0 ∧
    Tendsto (fun n => latticeRadius (diagonal n)^2 * (lagScale a * slopeAt n a))
      atTop (𝓝 (lagScale a * amplitudeGain a)) := by
  filter_upwards [weakLag,self_mem_nhdsWithin] with a b e
  have ha : 0 < a := e
  have neg : lagScale a < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) b) (by norm_num)
  obtain ⟨p,l⟩ := outwardSignal ha
  refine ⟨mul_neg_of_neg_of_pos neg p,?_⟩
  apply (l.const_mul (lagScale a)).congr
  intro n
  ring

private theorem signFar {f r : ℕ → ℝ} {c : ℝ} (neg : c < 0)
    (h : Tendsto (fun n => r n ^ 2 * f n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, f n < 0 := by
  filter_upwards [h.eventually (gt_mem_nhds neg)] with n e
  by_contra! hn
  exact (show r n ^ 2 * f n < 0 from e).not_ge (mul_nonneg (sq_nonneg _) hn)

theorem pairOutward : ∀ᶠ a : ℝ in 𝓝[>] 0,
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      pairTerm n a s < 0 := by
  filter_upwards [signedInverseSquare] with a b
  have z := signFar (r := fun n => latticeRadius (diagonal n))
    (f := fun n => lagScale a * slopeAt n a) b.1 b.2
  exact z.mono (fun n h => negativeTransfer (f := pairTerm n a) (transferLimit n a) h)

end LeanNewton.Electron.Wave
end
