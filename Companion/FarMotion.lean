import Companion.FarRate
noncomputable section
namespace LeanNewton.Far
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LeanNewton.Weak LeanNewton.Weak.Drift LeanNewton.Weak.Drift.Certificate
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 700000

open LeanNewton.Packet
open private weak_zero from Companion.Fourth
open private per_source from Companion.Symmetry

private theorem loadAt (n : ℕ) (hn : 0 < n) :
    Tendsto (After.load n) (𝓝[>] 0) (𝓝 (After.load 1 0)) := by
  obtain ⟨e,_⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have u := (((loadContinuous _ hi).2.add (loadContinuous _ hj).2).div_const (1/19)).continuousAt
  have eq : (dose (outward (diagonal n)) 0 + dose (diagonal n) 0)/(1/19) = After.load 1 0 := by
    rw [After.load,R.trial,LightDeflection.Release.trial,pair,LightDeflection.Release.pairSet,
      (chargePair (radialLink _).1 _ _).self_of_nhds]
    simp only [dose,popZero,pitchZero]
  rw [← eq]
  exact (u.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (((chargePair e (driveAt (diagonal n) 0) 1).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.symm)

private theorem clockAt (n : ℕ) :
    Tendsto (fun s => tick n 1 s 2) (𝓝[>] 0) (𝓝 (1/19)) := by
  have u : Continuous (fun s => (1/19:ℝ)*rate n s) := by unfold rate radius; fun_prop
  have t := (u.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  rw [show (1/19:ℝ)*rate n 0 = 1/19 by norm_num [rate,radius]] at t
  exact t.congr' (((clock_pair n 1).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.2.2.1.symm)

private theorem currentAt (n k : ℕ) (hn : 0 < n) :
    Tendsto (fun s => weakSum n s k 0 / s) (𝓝[>] 0) (𝓝 (rateSum n k / 722)) := by
  have d := sum_derivative n hn k
  rw [← d.deriv]
  exact per_source _ d.differentiableAt (weak_zero n k (zero_load_pos n hn))

abbrev Sample := ℕ × ℝ × ℝ
abbrev weakFar : Filter Sample :=
  (atTop : Filter ℕ).curry ((𝓝[>] (0:ℝ)).curry (𝓝[>] (0:ℝ)))

instance weakFar_nonempty : weakFar.NeBot := by
  constructor
  intro e
  have h : ∀ᶠ _ in weakFar, False := by rw [e]; simp
  change ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ᶠ _ : ℝ in 𝓝[>] 0, False at h
  obtain ⟨_,r⟩ := h.exists
  obtain ⟨_,t⟩ := r.exists
  exact t.exists.choose_spec

private theorem nested {α β : Type} {A : Filter α} {B : Filter β}
    {f : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (h : Tendsto g A (𝓝 v))
    (k : ∀ᶠ x in A, Tendsto (fun y => f (x,y)) B (𝓝 (g x))) :
    Tendsto f (A.curry B) (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  change ∀ᶠ x in A, ∀ᶠ y in B, dist (f (x,y)) v < ε
  filter_upwards [k,Metric.tendsto_nhds.mp h _ (half_pos e)] with x hx b
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos e)] with y hy
  exact lt_of_le_of_lt (dist_triangle _ (g x) _) (by linarith only [b,hy])

def displacement (k : ℕ) (x : Sample) :=
  let (n,s,a) := x
  (latticeRadius (diagonal n))^2 * (Real.sqrt 2 * (track n a s k - track n a s 0)) /
    (s * a^2) / (tick n 1 s 2)^2

attribute [local irreducible] track tick After.load weakSum

theorem displacement_limit (k : ℕ) :
    ∃ l, Tendsto (displacement k) weakFar (𝓝 l) := by
  obtain ⟨v,h⟩ := farSum k
  let c := (Real.sqrt 2)^2 * Real.sqrt 2 * (1/19)
  let w (n : ℕ) (s : ℝ) :=
    c * ((n:ℝ)^2 * (weakSum n s k 0 / s)) / After.load n s / (tick n 1 s 2)^2
  refine ⟨_,nested ((((h.div_const 722).const_mul c).div_const (After.load 1 0)).div_const
    ((1/19:ℝ)^2)) ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply nested (g:=w n)
  · have d := ((((currentAt n k hn).const_mul ((n:ℝ)^2)).const_mul c).div
      (loadAt n hn) (zero_load_pos 1 (by decide)).ne').div ((clockAt n).pow 2) (by norm_num)
    simpa only [w,Pi.div_def,mul_div_assoc] using d
  filter_upwards [After.prepared n hn] with s env
  have t := (((normalized n env.1 k).const_mul ((latticeRadius (diagonal n))^2 * Real.sqrt 2)).div_const
    s).div_const ((tick n 1 s 2)^2)
  rw [show latticeRadius (diagonal n) = n*Real.sqrt 2 from LightDeflection.Release.radialSize n] at t
  convert t using 1
  · funext a
    simp only [displacement,show latticeRadius (diagonal n) = n*Real.sqrt 2 from
      LightDeflection.Release.radialSize n,div_eq_mul_inv,mul_inv_rev]
    ring
  · congr 1
    unfold w c
    simp only [div_eq_mul_inv]
    ring


/-- Change in measured speed over the elapsed reference ticks.
The two detectors agree throughout every fixed window sufficiently far out. -/
def windowResponse (i j : ℕ) (x : Sample) :=
  let (n,s,a) := x
  (latticeRadius (diagonal n))^2 * (Real.sqrt 2 *
    ((observedSpeed n a s j - observedSpeed n a s i) /
      (((j:ℝ)-i) * tick n 1 s 2))) / s

private theorem clocks (k : ℕ) :
    ∀ᶠ x in weakFar, secondTick x.1 x.2.2 x.2.1 (k+1) = tick x.1 1 x.2.1 2 := by
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
    secondTick n a s (k+1) = tick n 1 s 2
  filter_upwards [eventually_gt_atTop k] with n hn
  filter_upwards [(clock_control n).filter_mono nhdsWithin_le_nhds] with s h
  exact Eventually.of_forall fun a => (h.2 a).2.2 k (by omega)

attribute [local irreducible] secondTick

theorem window_limit (i j : ℕ) :
    ∃ L, Tendsto (fun x => windowResponse i j x / x.2.2^2) weakFar (𝓝 L) := by
  obtain ⟨_,a⟩ := displacement_limit (j+1)
  obtain ⟨_,b⟩ := displacement_limit j
  obtain ⟨_,c⟩ := displacement_limit (i+1)
  obtain ⟨_,d⟩ := displacement_limit i
  refine ⟨_,(((a.sub b).sub (c.sub d)).div_const ((j:ℝ)-i)).congr' ?_⟩
  filter_upwards [clocks j,clocks i] with x hj hi
  rcases x with ⟨n,s,r⟩
  simp only [displacement,windowResponse,observedSpeed,hj,hi,div_eq_mul_inv,mul_inv_rev]
  ring

theorem rebound_limit :
    ∃ L, 0 < L ∧ Tendsto (fun x : Sample => scaledRebound x.1 x.2.1 x.2.2) weakFar (𝓝 L) := by
  obtain ⟨L,t⟩ := window_limit 1 3
  have h : Tendsto (fun x : Sample => scaledRebound x.1 x.2.1 x.2.2) weakFar (𝓝 L) := by
    apply t.congr'
    filter_upwards [clocks 2,clocks 3] with x c d
    rcases x with ⟨n,s,a⟩
    change secondTick n a s 3 = tick n 1 s 2 at c
    change secondTick n a s 4 = tick n 1 s 2 at d
    simp only [scaledRebound,rebound,windowResponse,c,d,← two_mul,div_eq_mul_inv,mul_inv_rev]
    push_cast
    norm_num
    ring
  have p : 0 < gravityScale := positive_limit one_ne_zero
  have lower : ∀ᶠ x in weakFar, 21/40 * (gravityScale - gravityScale/2) <
      scaledRebound x.1 x.2.1 x.2.2 := by
    change ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      21/40 * (gravityScale - gravityScale/2) < scaledRebound n s a
    filter_upwards [joint_rebound 4 (show (0:ℝ) < 1 by norm_num) (half_pos p)] with n u
    filter_upwards [u] with s v
    filter_upwards [v] with a f
    exact f.2.2.2.2.2.2.2.2.2
  exact ⟨L,lt_of_lt_of_le (by linarith only [p] : 0 < 21/40 * (gravityScale - gravityScale/2))
    (ge_of_tendsto h (lower.mono fun _ r => r.le)),h⟩


/-- Without dividing by probe strength squared, every fixed-window
inverse-square coefficient vanishes in this ordered limit. -/
theorem no_common_positive (i j : ℕ) :
    Tendsto (windowResponse i j) weakFar (𝓝 0) ∧
    ¬ ∃ g : ℝ, 0 < g ∧ Tendsto (windowResponse i j) weakFar (𝓝 g) := by
  obtain ⟨l,d⟩ := window_limit i j
  have t : Tendsto (fun x : Sample => x.2.2) weakFar (𝓝 0) := by
    intro u hu
    change ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ u
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => nhdsWithin_le_nhds hu
  have pos : ∀ᶠ x in weakFar, 0 < x.2.2 := by
    change ∀ᶠ _ : ℕ in atTop, ∀ᶠ _ : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => self_mem_nhdsWithin
  have u := d.mul (t.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at u
  have z : Tendsto (windowResponse i j) weakFar (𝓝 0) := by
    refine u.congr' ?_
    filter_upwards [pos] with x h
    exact div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')
  refine ⟨z,?_⟩
  rintro ⟨g,h,m⟩
  exact h.ne (tendsto_nhds_unique z m)

private theorem twice : Tendsto (fun x : Sample => (x.1,x.2.1,2*x.2.2)) weakFar weakFar := by
  intro u hu
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, (n,s,a) ∈ u at hu
  change ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, (n,s,2*a) ∈ u
  filter_upwards [hu] with n h₁
  filter_upwards [h₁] with s h₂
  have z : Tendsto (fun a : ℝ => 2*a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul 2
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos (show (0:ℝ) < 2 by norm_num) (show 0 < a from ha)
  exact z.eventually h₂

/-- Same source, same release sites, same total excess. Doubled
transverse strength yields four times the leading rebound. -/
theorem amplitude_ratio :
    Tendsto (fun x : Sample => rebound x.1 (2*x.2.2) x.2.1 / rebound x.1 x.2.2 x.2.1)
      weakFar (𝓝 4) := by
  obtain ⟨l,p,h⟩ := rebound_limit
  have d := ((h.comp twice).div h p.ne').const_mul 4
  rw [div_self p.ne',mul_one] at d
  apply d.congr'
  filter_upwards [h.eventually (lt_mem_nhds p)] with x hx
  rcases x with ⟨n,s,a⟩
  change 0 < scaledRebound n s a at hx
  change 4 * (scaledRebound n s (2*a) / scaledRebound n s a) = _
  have e (b : ℝ) : scaledRebound n s (b*a) =
      ((latticeRadius (diagonal n))^2 * Real.sqrt 2 / (s*a^2)) * rebound n (b*a) s / b^2 := by
    simp only [scaledRebound,div_eq_mul_inv,mul_pow,mul_inv_rev]
    ring
  have u := e 1
  rw [one_mul,one_pow,div_one] at u
  rw [u] at hx
  have v := left_ne_zero_of_mul (ne_of_gt hx)
  rw [e,u,div_right_comm,mul_div_mul_left _ _ v]
  change 4 * (_ / (2:ℝ)^2) = rebound n (2*a) s / rebound n a s
  ring



set_option maxHeartbeats 150000
private theorem pairedTest (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Joint n 4 N s a ε ε ∧ 0 < rebound n a s := by
  filter_upwards [joint_rebound N he he] with n u
  filter_upwards [u] with s v
  filter_upwards [v] with a f
  exact ⟨f.1,lt_trans (mul_pos (by norm_num : (0:ℝ) < 21/40) f.1.2.2.1)
    f.2.2.2.2.2.2.2.2.1⟩

private theorem bothLarge {f : ℝ → ℝ} {a : ℝ} (p : 0 < f a) (d : 3 < f (2*a)/f a) :
    3 * f a < f (2*a) := (lt_div_iff₀ p).mp d

/-- Confined probes on the same source with equal initial excess. -/
theorem unequal_rebound (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Joint n 4 N s a ε ε ∧ Joint n 4 N s (2*a) ε ε ∧
      Weak.weight n a s 0 = Weak.weight n (2*a) s 0 ∧
      0 < rebound n a s ∧ 3 * rebound n a s < rebound n (2*a) s := by
  have r : ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      3 < rebound n (2*a) s / rebound n a s :=
    amplitude_ratio.eventually (lt_mem_nhds (by norm_num : (3:ℝ) < 4))
  filter_upwards [pairedTest N he,r] with n p q
  filter_upwards [p,q] with s u v
  have z : Tendsto (fun a : ℝ => 2*a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).const_mul 2
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos (show (0:ℝ) < 2 by norm_num) (show 0 < a from ha)
  filter_upwards [u,z.eventually u,v] with a h k d
  exact ⟨h.1,k.1,(Weak.initial n a s).trans (Weak.initial n (2*a) s).symm,
    h.2,bothLarge (f:=fun b => rebound n b s) (a:=a) h.2 d⟩

end LeanNewton.Far
end
