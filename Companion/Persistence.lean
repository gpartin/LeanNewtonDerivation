import Companion.Watch
import Companion.Current

noncomputable section
namespace LeanNewton.After
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000


def flux (n : ℕ) := LightDeflection.Matter.drift (reach (pair n) 3) inwardChart

def base (n : ℕ) (s : ℝ) := flux n (middle (pair n) s 1)
def response (n : ℕ) (s t : ℝ) := flux n (third (pair n) s t)
def load (n : ℕ) (s : ℝ) := amount (pair n) (R.trial (diagonal n) 1 s) (history s)

theorem endpoint (n : ℕ) (s : ℝ) : response n s 0 = gain * base n s := by
  exact drift_limit (radialLink (diagonal n)).1 s 1 _ _

theorem signals (n : ℕ) {s t : ℝ} (h : Bath (history s)) (ht : 0 < t) :
    base n s = t^2 * flux n (R.trial (diagonal n) t⁻¹ s 2) ∧
    response n s t = t^26 * flux n (R.trial (diagonal n) t⁻¹ s 3) := by
  rw [unpushed]
  have m : flux n (middle (pair n) s 1) = flux n (middle (pair n) s t) := by
    simp only [flux,LightDeflection.Matter.drift,flowArea,mid_area]
  constructor
  · rw [base,m,middle_eq _ h ht.ne',flux,drift_scale,one_mul]
  · rw [response,third_eq _ h ht.ne',flux,drift_scale,show (t^2*t^11)^2=t^26 by ring]

theorem distance (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (k : ℕ) (hk : k+1 ≤ 3) :
    track n a s (k+1) - track n a s k =
    (1/19)*flux n (R.trial (diagonal n) a s (k+1)) / load n s := by
  exact bodyVelocity (pairDressed (pair n) (driveAt (diagonal n) 0) a h)
    (reachMono (pair n) hk) inwardChart

theorem control (n : ℕ) (hn : 0 < n) : response n 0 0 = 0 := by
  have h := environment.self_of_nhds.1
  obtain ⟨e,u⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have v := freeSpeed e hi hj u 1 0
  have m : 0 < load n 0 := by
    rw [load,R.trial,LightDeflection.Release.trial,pair,LightDeflection.Release.pairSet,
      (chargePair e _ _).self_of_nhds]
    exact div_pos (add_pos (positiveDose hi).self_of_nhds (positiveDose hj).self_of_nhds)
      (by norm_num)
  change (track n 1 0 2-track n 1 0 1)/(1/19) = _ at v
  rw [distance n 1 h 1 (by decide),mul_zero] at v
  have d := (signals n h zero_lt_one).1
  simp only [inv_one,one_pow,one_mul] at d
  rw [endpoint,d]
  simp [div_eq_zero_iff,m.ne'] at v
  simp [v]

private theorem launch_sign {a b c x y m d : ℝ} (rest : b = a)
    (hx : 0 < x) (hy : 0 < y) (hm : 0 < m)
    (move : c-b = 1/19*d/m)
    (pos : 0 < 2*((c-b)/y-(b-a)/x)/(x+y)) : 0 < d := by
  rw [move,rest,sub_self,zero_div,sub_zero] at pos
  by_contra! hd
  have bad := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1/19 by norm_num) hd) hm.le
  exact pos.not_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg bad hy.le))
    (add_pos hx hy).le)

theorem prepared (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Bath (history s) ∧ 0 < rad s (detector n) ∧
      0 < tick n 1 s 2 ∧ 0 < load n s ∧ 0 < base n s := by
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds,
    (clock_pair n 1).filter_mono nhdsWithin_le_nhds, (release n hn one_ne_zero).2]
    with s e w l
  have hr := w.2.2.2
  have a : 0 < tick n 1 s 1 := w.2.1.symm ▸ mul_pos (by norm_num) hr
  have b : 0 < tick n 1 s 2 := w.2.2.1.symm ▸ mul_pos (by norm_num) hr
  have r : 0 < rad s (detector n) := by
    change 0 < rad s (detector n) / χref at hr
    exact (div_pos_iff_of_pos_right (by norm_num : 0 < χref)).mp hr
  have d := (signals n e.1 zero_lt_one).1
  simp only [inv_one,one_pow,one_mul] at d
  refine ⟨e.1,r,b,l.2.1,?_⟩
  rw [d]
  exact launch_sign l.2.2.1 a b l.2.1 (distance n 1 e.1 1 (by decide)) l.2.2.2

private theorem comparison {u v b r x y m t : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (hm : 0 < m) (hb : 0 < b) (e : b = t^2*u) (f : r = t^26*v)
    (g : b*t^13*(t^11*y) < r*x) :
    0 < (1/19)*u/m/x ∧ (1/19)*u/m/x < (1/19)*v/m/y := by
  rw [e,f,show t^2*u*t^13*(t^11*y) = t^26*(u*y) by ring,mul_assoc (t^26)] at g
  have cross := (mul_lt_mul_iff_right₀ (show 0 < t^26 by positivity)).mp g
  rw [e] at hb
  have hu := pos_of_mul_pos_right hb (sq_nonneg t)
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ hx hy,div_mul_eq_mul_div _ m y,div_mul_eq_mul_div _ m x,div_lt_div_iff_of_pos_right hm,
      mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left cross (by norm_num)

def speed (n : ℕ) (a s : ℝ) (k : ℕ) :=
  (track n a s (k+1)-track n a s k)/tick n a s (k+1)

theorem continuous_watch (n : ℕ) (s : ℝ) : Continuous (watch n s) := by
  have c (k) := (continuous_row (pair n) s (detector n) k).2
  have d : Continuous (fun t => density ((third (pair n) s t).chi (detector n))) := by
    unfold density
    exact continuous_finsetSum _ (fun k _ => Complex.continuous_normSq.comp (c k))
  unfold watch reading
  exact (continuous_const.mul ((d.sqrt.div_const _).div_const _))

/-- Two successive inward velocities, read using the same local material
clock. The preparation parameter is fixed throughout each history. -/
theorem persistence (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (R.trial (diagonal n) t⁻¹ s) ∧
      track n t⁻¹ s 1 = track n t⁻¹ s 0 ∧
      0 < tick n t⁻¹ s 2 ∧ 0 < tick n t⁻¹ s 3 ∧
      0 < speed n t⁻¹ s 1 ∧ speed n t⁻¹ s 1 < speed n t⁻¹ s 2 := by
  filter_upwards [prepared n hn] with s info
  obtain ⟨env,hr,hx,hm,hb⟩ := info
  have d : Continuous (response n s) := continuous_drift (pair n) s _ _
  have w := continuous_watch n s
  have dom : ∀ᶠ t : ℝ in 𝓝 0, base n s*t^13*watch n s t < response n s t*tick n 1 s 2 := by
    let diff := fun t : ℝ => response n s t*tick n 1 s 2 - base n s*t^13*watch n s t
    have cont : Continuous diff := by unfold diff; fun_prop
    have pos : 0 < diff 0 := by
      simp only [diff,endpoint,zero_pow (by decide : (13:ℕ) ≠ 0),mul_zero,zero_mul,sub_zero]
      exact mul_pos (mul_pos gain_pos hb) hx
    exact (cont.continuousAt.eventually (lt_mem_nhds pos)).mono (fun _ z => sub_pos.mp z)
  filter_upwards [dom.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t g ht
  change 0 < t at ht
  have y := alive n t⁻¹ env hr
  have x := first_tick n t⁻¹ s env
  have h := pairDressed (pair n) (driveAt (diagonal n) 0) t⁻¹ env
  have z := (shortCenter h (radialLink (diagonal n)).1 rfl (noOuter _ _ _ env)
    inwardChart).1
  refine ⟨h.body,z,x.symm ▸ hx,y,?_⟩
  rw [scale_tick n env ht] at g
  simp only [speed,distance n _ env 1 (by decide),distance n _ env 2 (by decide),
    show (1:ℕ)+1=2 by rfl,show (2:ℕ)+1=3 by rfl,x]
  exact comparison ht hx y hm hb (signals n env ht).1 (signals n env ht).2 g

/-- Source and zero-source controls use the same transverse amplitude.
This compares displacements in diagonal links, before clock division. -/
theorem contrast (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      |track n t⁻¹ 0 3 - track n t⁻¹ 0 2| <
        track n t⁻¹ s 3 - track n t⁻¹ s 2 := by
  filter_upwards [prepared n hn] with s info
  obtain ⟨env,_,_,hm,hb⟩ := info
  let step := fun r t => (1/19)*response n r t / load n r
  have cont (r) : Continuous (step r) :=
    (continuous_const.mul (continuous_drift (pair n) r (reach (pair n) 3) inwardChart)).div_const _
  have pos : |step 0 0| < step s 0 := by
    simp only [step,control n hn,mul_zero,zero_div,abs_zero,endpoint n s]
    exact div_pos (mul_pos (by norm_num) (mul_pos gain_pos hb)) hm
  have gap : ∀ᶠ t : ℝ in 𝓝 0, |step 0 t| < step s t :=
    (isOpen_lt (cont 0).abs (cont s)).eventually_mem pos
  filter_upwards [gap.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t g ht
  change 0 < t at ht
  have eq (r : ℝ) (h : Bath (history r)) :
      step r t = t^26 * (track n t⁻¹ r 3-track n t⁻¹ r 2) := by
    unfold step
    rw [(signals n h ht).2,distance n t⁻¹ h 2 (by decide)]
    ring
  rw [eq 0 environment.self_of_nhds.1,eq s env,abs_mul,abs_of_pos (show 0 < t^26 by positivity)] at g
  exact (mul_lt_mul_iff_right₀ (show 0 < t^26 by positivity)).mp g

end LeanNewton.After
end
