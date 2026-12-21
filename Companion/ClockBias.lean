import Companion.SignedWindow

noncomputable section
namespace LeanNewton.Weak.Drift.Certificate
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic hiding prepared
open LightDeflection.Matter hiding stencil
open LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1100000
open private stencil from Companion.Image
open private rate_cont from Companion.WeakLimit

/-- The third clock sees the axial perturbation from the launch pair
even in the zero transverse-amplitude limit. -/
theorem detector_field (n : ℕ) :
    (reduced n 0 0).chi (detector n) 2 =
    LeanMetric.alpha^3 * (χref:ℂ) + LeanMetric.alpha^2 *
      ↑(2 * hits (pair n) (detector n) * offset / 361 : ℝ) := by
  let i := detector n
  let y := middle (pair n) 0 1
  let α := LeanMetric.alpha
  have h : i ∉ pair n := After.away n
  have ax (k : ℕ) : shrink 0 (history 0 k) = history 0 k := by
    have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
      cases u; cases v; congr
    apply eq <;> funext j b <;> obtain ⟨u,v,p,w⟩ := gravityAxial 0 k j <;>
      fin_cases b <;> simp [shrink,cut,u,v,p,w]
  have r := advance_cut 0 (history 0 1) (history 0 2)
  have free : Stage1.FreelyEvolves (1/19) (history 0) := environment.self_of_nhds.1.free
  rw [ax,ax,show (0:ℝ)^2 = 0 by norm_num,← forced free 1] at r
  have b : (rows 0 (history 0 1) (history 0 2)).chi i 2 = α^3 * (χref:ℂ) := by
    change (shrink 0 (rows 0 (history 0 1) (history 0 2))).chi i 2 = _
    rw [← r,clockMatch]
    simp [axialC,rad,radius,α]
  have m : lap y.chi i 2 =
      -(hits (pair n) i:ℂ) * (α^2*(offset:ℂ)) := by
    have l := stencil (pair n) y.chi 2 (α^2*(χref:ℂ)) (α^2*(offset:ℂ))
      (by intro j; by_cases hj : j ∈ pair n <;>
            simp [y,middle,tag,hj,α,rad,radius,supplement,dose,popZero,pitchZero,offset]; ring) i
    simpa [tag,h] using l
  have l : lap (history 0 2).chi i 2 = 0 := by
    simp [lap,scalarC19Laplacian,clockMatch,axialC,rad,radius]
  have a : y.chi i 2 = (history 0 2).chi i 2 := by
    simp [y,middle,h,clockMatch,axialC]
  have p : y.psi i 2 = (history 0 2).psi i 2 := by simp [y,middle,h]
  change (rows 0 (history 0 1) y).chi i 2 =
    α^3 * (χref:ℂ) + α^2 * ↑(2 * hits (pair n) i * offset / 361 : ℝ)
  rw [← b]
  simp [rows,twist,mass,m,l,a,p]
  ring

theorem detector_limit (n : ℕ) : reading3 n 0 0 < 1.02 * (1/19) := by
  have e : ‖LeanMetric.alpha‖ = 1 := by
    have h := LeanMetric.norm_unit LeanMetric.reference_rotors.1
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg LeanMetric.alpha]
  obtain ⟨u,v⟩ := hit_bounds n (detector n)
  obtain ⟨lo,hi⟩ := inputs.2.2.2.2.2.2.2.2.1
  let d := 2 * hits (pair n) (detector n) * offset / 361
  have d0 : 0 ≤ d := by
    unfold d
    have : 0 < offset := by linarith
    positivity
  have d1 : d < 0.3 := by unfold d; nlinarith
  simp only [reading3,mass,zero_mul,zero_add,detector_field,Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  have t := norm_add_le (LeanMetric.alpha^3 * (χref:ℂ)) (LeanMetric.alpha^2 * (d:ℂ))
  rw [norm_mul,norm_pow,e,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < χref),norm_mul,norm_pow,e,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg d0] at t
  unfold d at t d1
  linarith

theorem detector_ratio (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      tick n a s 3 < 1.02 * tick n a s 2 := by
  have o : ContinuousAt (fun s => reading3 n s 0) 0 := by
    have y (k) := ((smooth_reduced n hn).1 (detector n) k).continuousAt
    simp only [reading3,mass,zero_mul,zero_add,Complex.normSq_apply]
    fun_prop
  have r : ContinuousAt (fun s => 1.02*((1/19)*rate n s)) 0 := by
    unfold rate radius
    fun_prop
  have g := o.eventually_lt r (by simpa [rate,radius] using detector_limit n)
  filter_upwards [g.filter_mono nhdsWithin_le_nhds,prepared n hn,
    (clock_pair n 1).filter_mono nhdsWithin_le_nhds] with s u h w
  have y : Continuous (reading3 n s) :=
    rate_cont (history s 1) (middle (pair n) s 1) (detector n)
  have c := y.comp (by fun_prop : Continuous (fun a : ℝ => a^2))
  have j : ∀ᶠ a : ℝ in 𝓝 0, reading3 n s (a^2) < 1.02*((1/19)*rate n s) :=
    c.continuousAt.eventually (gt_mem_nhds (by simpa using u))
  filter_upwards [j.filter_mono nhdsWithin_le_nhds] with a k
  rwa [clock3 n a h.1,first_tick n a s h.1,w.2.2.1]

/-- Average the two endpoint offsets with each interval's own clock duration.
No positions between committed layers are postulated. -/
def timeOffset (n : ℕ) (a s : ℝ) :=
  let x := track n a s
  let t := tick n a s
  (t 2 * (x 2 - x 0) + t 3 * (x 3 - x 0)) / (t 2 + t 3)

theorem measured_bias (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      X 1 = X 0 ∧ 0 < D ∧ X 3 < X 0 ∧ 0.09 * D < timeOffset n a s := by
  filter_upwards [first_mean n hn ε he,detector_ratio n (by omega)] with s u v
  filter_upwards [u,v] with a obs rat
  obtain ⟨f,_,p,q',core,nn,leak,rest,x,_,z,k,_⟩ := obs
  refine ⟨f,nn,core,leak,p,q',rest,sub_pos.mpr x,z,?_⟩
  unfold timeOffset
  dsimp only
  rw [lt_div_iff₀ (add_pos p q')]
  linarith only [mul_lt_mul_of_pos_left k q',mul_lt_mul_of_pos_right rat (sub_pos.mpr x),
    mul_pos p (sub_pos.mpr x)]

end LeanNewton.Weak.Drift.Certificate
end
