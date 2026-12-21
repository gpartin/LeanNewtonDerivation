import Companion.Scale

noncomputable section
namespace LeanNewton.After
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000


abbrev pair (n : ℕ) := LightDeflection.Release.pairSet (diagonal n)

theorem unpushed (n : ℕ) (a s : ℝ) : R.trial (diagonal n) a s = shot (pair n) a s := by
  have e : driveAt (diagonal n) 0 = fun _ => 0 := by funext k; simp [driveAt]
  unfold R.trial LightDeflection.Release.trial
  rw [e]
  rfl

theorem away (n : ℕ) : detector n ∉ pair n := by
  simp only [pair,LightDeflection.Release.pairSet,Motion.next,Finset.mem_insert,Finset.mem_singleton]
  rintro (eq|eq) <;> have h := congrFun eq 0 <;> norm_num [detector,diagonal] at h

private theorem noncancel (α : ℂ) (ha : 0 < α.im) (r b : ℝ) (hr : 0 < r) :
    α^2*(b:ℂ) - α*(r:ℂ) ≠ 0 := by
  rw [show α^2*(b:ℂ) - α*(r:ℂ) = α*(α*(b:ℂ) - (r:ℂ)) by ring]
  apply mul_ne_zero
  · intro z; simp [z] at ha
  intro h
  have v := congrArg Complex.im h
  simp [Complex.mul_im,ha.ne'] at v
  simp [v,hr.ne'] at h

private theorem axial_lap (q : Q) (f : CubicSite → ℝ)
    (h : ∀ i, q.chi i 2 = LeanMetric.alpha^2 * ↑(f i)) (i : CubicSite) :
    ∃ b : ℝ, lap q.chi i 2 = LeanMetric.alpha^2 * ↑b := by
  refine ⟨∑ d, c19Weight d * (f i-f (nb i d)),?_⟩
  simp only [lap,scalarC19Laplacian,h,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_sub,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change (c19Weight d:ℂ) * (LeanMetric.alpha^2 * ↑(f i) - LeanMetric.alpha^2 * ↑(f (nb i d))) = _
  ring

def reading (z : C3) := (1/19:ℝ)*((Real.sqrt (density z)/19)/(χref/19))

private theorem running (z : C3) (ne : z 2 ≠ 0) : 0 < reading z := by
  have hp : 0 < density z := by
    unfold density
    apply Finset.sum_pos'
    · exact fun k _ => Complex.normSq_nonneg _
    · exact ⟨2,Finset.mem_univ _,Complex.normSq_pos.mpr ne⟩
  have hh : 0 < χref := by norm_num
  unfold reading
  positivity

theorem alive (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (hr : 0 < rad s (detector n)) :
    0 < tick n a s 3 := by
  let y := shot (pair n) a s 2
  let i := detector n
  have f := followPair (pair n) (fun _ => 0) a h
  have c (j) : y.chi j 2 = LeanMetric.alpha^2 *
      ↑(rad s j + (if j ∈ pair n then supplement j s else 0)) :=
    congrFun (f j).2 2
  obtain ⟨b,l⟩ := axial_lap y _ c i
  have e : y.chi i 2 = LeanMetric.alpha^2 * ↑(rad s i) := by simpa [i,away] using c i
  have p : y.psi i 0 = 0 := congrFun (f i).1 0
  have q : y.psi i 1 = 0 := congrFun (f i).1 1
  have old : (history s 1).chi i 2 = LeanMetric.alpha * ↑(rad s i) := by
    simpa [axialC] using clockMatch 1 i s
  let m := density (y.psi i) + 3*(density (y.chi i)-361)^5/19^8
  have ne : (shot (pair n) a s 3).chi i 2 ≠ 0 := by
    change (advance (1/19) (history s 1) y).chi i 2 ≠ 0
    convert noncancel LeanMetric.alpha LeanMetric.reference_rotors.2.2.2.1 (rad s i)
      (2*rad s i+(1/19)^2*(-m*rad s i-2*b)) hr using 1
    simp [advance,advanceRow,kickC,c3Add,c3ScaleReal,old,e,l,adj,p,q,m]
    ring
  rw [tick,unpushed]
  exact running _ ne

theorem first_tick (n : ℕ) (a s : ℝ) (h : Bath (history s)) :
    tick n a s 2 = tick n 1 s 2 := by
  have eq : (shot (pair n) a s 2).chi (detector n) =
      (shot (pair n) 1 s 2).chi (detector n) := by
    unfold shot
    rw [(followPair _ _ _ h _).2,(followPair _ _ 1 h _).2]
    simp [away]
  rw [tick,tick,unpushed,unpushed]
  exact congrArg reading eq

private theorem scale_reading (z : C3) {r : ℝ} (hr : 0 ≤ r) :
    reading (c3ScaleReal r z) = r * reading z := by
  have h : density (c3ScaleReal r z) = r^2*density z := by
    simp [density,c3ScaleReal,Finset.mul_sum,Complex.normSq_ofReal,pow_two]
  rw [reading,reading,h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr]
  ring

def watch (n : ℕ) (s t : ℝ) := reading ((third (pair n) s t).chi (detector n))

theorem scale_tick (n : ℕ) {s t : ℝ} (h : Bath (history s)) (ht : 0 < t) :
    watch n s t = t^11 * tick n t⁻¹ s 3 := by
  rw [watch,third_eq _ h ht.ne',tick,unpushed]
  exact scale_reading _ (pow_nonneg ht.le 11)

end LeanNewton.After
end
