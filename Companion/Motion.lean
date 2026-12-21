import LeanNewtonDerivation.Adjacent
import LeanNewtonDerivation.Phase
import LightDeflection.ReleaseScale
import LightDeflection.PushPhase

/-! Concrete consumer of the two-site release proof in the local Lensing tree.
The coordinate is inward in diagonal links. Its time intervals come from an
off-pair reference on the very same freely evolving perturbed history. -/

noncomputable section
namespace LeanNewton.Motion
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
namespace R
abbrev trial := LightDeflection.Release.trial
end R

def detector (n : ℕ) : CubicSite := ![1, (n:ℤ), -(n:ℤ)]

def track (n : ℕ) (a s : ℝ) : ℕ → ℝ :=
  path (outward (diagonal n)) (diagonal n) inwardChart a 0 s

def tick (n : ℕ) (a s : ℝ) (k : ℕ) : ℝ :=
  (1/19)*(V37CycleClockLoad.clock (R.trial (diagonal n) a s k) (detector n)/(χref/19))

/-- Centered velocity difference for two measured time intervals. -/
def timed (n : ℕ) (a s : ℝ) : ℝ :=
  let x := track n a s
  let t := tick n a s
  2*((x 2-x 1)/t 2 - (x 1-x 0)/t 1)/(t 1+t 2)

def rate (n : ℕ) (s : ℝ) := radius s (c19SliceKernel (detector n))/χref

theorem exterior (n : ℕ) (hn : 0 < n) : 0 < lateral (diagonal n) := by
  simp [diagonal,lateral]
  omega

theorem next (n : ℕ) : outward (diagonal n) = diagonal (n+1) :=
  LightDeflection.Release.outwardRadial n

theorem clock_pair (n : ℕ) (a : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0,
      Stage1.FreelyEvolves (1/19) (R.trial (diagonal n) a s) ∧
      tick n a s 1 = (1/19)*rate n s ∧ tick n a s 2 = (1/19)*rate n s ∧
      0 < rate n s := by
  have off : detector n ∉ LightDeflection.Release.pairSet (diagonal n) := by
    simp only [LightDeflection.Release.pairSet, next, Finset.mem_insert, Finset.mem_singleton]
    rintro (eq|eq) <;> have h := congrFun eq 0 <;> norm_num [detector,diagonal] at h
  have positive : ∀ᶠ s : ℝ in 𝓝 0, 0 < rate n s := by
    have h : ContinuousAt (rate n) 0 := by unfold rate radius; fun_prop
    exact h.eventually (lt_mem_nhds (by norm_num [rate,radius] : 0 < rate n 0))
  filter_upwards [environment, readout, positive] with s env run pos
  have sameChi : (R.trial (diagonal n) a s 2).chi (detector n) =
      (history s 2).chi (detector n) := by
    conv => rhs; rw [forced run.1 0]
    simp only [R.trial,LightDeflection.Release.trial,launchPair,evolve,advance,priorPair,
      ite_eq_right off]
  have eq : V37CycleClockLoad.clock (R.trial (diagonal n) a s 2) (detector n) =
      V37CycleClockLoad.clock (history s 2) (detector n) := by
    unfold V37CycleClockLoad.clock V37CycleClockLoad.y
    rw [sameChi]
  refine ⟨free _ _ _, ?_, ?_, pos⟩
  · change (1/19)*(V37CycleClockLoad.clock (history s 1) (detector n)/(χref/19)) = _
    rw [(run.2 1 _).2.2]
    unfold rate
    ring
  · rw [tick, eq, (run.2 2 _).2.2]
    unfold rate
    ring

def raw (n : ℕ) (a : ℝ) :=
  acceleration (outward (diagonal n)) (diagonal n) inwardChart a 0

theorem conversion (n : ℕ) (a : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, timed n a s = raw n a s / (rate n s)^2 := by
  filter_upwards [clock_pair n a] with s h
  have pos := h.2.2.2
  rw [timed]
  rw [h.2.1,h.2.2.1]
  change _ = ((track n a s 2 - 2*track n a s 1 + track n a s 0) / ((1/19:ℝ)^2)) / _
  field_simp
  ring

/-- The native charge is positive. Release has zero initial center velocity
and no drive. The reference with the source removed has zero acceleration. -/
theorem release (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) :
    timed n a 0 = 0 ∧ ∀ᶠ s : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (R.trial (diagonal n) a s) ∧
      0 < amount (LightDeflection.Release.pairSet (diagonal n))
        (R.trial (diagonal n) a s) (history s) ∧
      track n a s 1 = track n a s 0 ∧ 0 < timed n a s := by
  have h := exterior n hn
  obtain ⟨e,u⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer h
  refine ⟨?_,?_⟩
  · rw [(conversion n a).self_of_nhds,raw,startingRest e hi hj u a,zero_div]
  have ok : ∀ᶠ s : ℝ in 𝓝 0, Stage1.FreelyEvolves (1/19) (R.trial (diagonal n) a s) ∧
      0 < amount (LightDeflection.Release.pairSet (diagonal n))
        (R.trial (diagonal n) a s) (history s) ∧ track n a s 1 = track n a s 0 ∧
      0 < rate n s ∧ timed n a s = raw n a s / (rate n s)^2 := by
    filter_upwards [clock_pair n a, dynamics e hi hj u a 0, conversion n a,
      chargePair e (driveAt (diagonal n) 0) a, positiveDose hi,positiveDose hj]
      with s r d c q p t
    refine ⟨r.1,?_, d.1, r.2.2.2,c⟩
    exact q.symm ▸ (show 0 < (dose _ s + dose _ s)/(1/19) from
      div_pos (add_pos p t) (by norm_num))
  filter_upwards [ok.filter_mono nhdsWithin_le_nhds,inwardRelease h ha] with s o pos
  exact ⟨o.1,o.2.1,o.2.2.1, o.2.2.2.2.symm ▸ div_pos pos (sq_pos_of_pos o.2.2.2.1)⟩

/-- The clock correction contributes no first-order bias because the control
has zero acceleration. Both endpoint clock deficits use the same source. -/
theorem measured (n : ℕ) (hn : 0 < n) (a : ℝ) (k : ℕ) :
    HasDerivAt (timed n a)
      (fallScale a * (deriv (fun s => relativeDent s k (diagonal n)) 0 -
        deriv (fun s => relativeDent s k (diagonal (n+1))) 0)) 0 := by
  obtain ⟨e,u⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have d := sourceSlope e hi hj u a
  have dr : HasDerivAt (rate n) ((0-1*c19SliceKernel (detector n))/χref) 0 :=
    ((hasDerivAt_const 0 (χref:ℝ)).sub ((hasDerivAt_id' 0).mul_const _)).div_const _
  have one : rate n 0 = 1 := by norm_num [rate,radius]
  have den : (rate n ^ 2) 0 ≠ 0 := by simp [one]
  rw [((measured_point_response k).2.1 _).deriv,
    ((measured_point_response k).2.1 _).deriv, ← next n]
  have der := d.div (dr.pow 2) den
  simp only [Pi.pow_apply, one, one_pow, startingRest e hi hj u a, zero_mul, mul_one,
    sub_zero, div_one] at der
  exact der.congr_of_eventuallyEq (conversion n a)

/-- Inward response per unit source strength. Each n is an individual
two-site release. Distance is still in lattice units. -/
theorem motion_limit (a : ℝ) :
    Tendsto (fun n : ℕ => (latticeRadius (diagonal n))^2 *
      (Real.sqrt 2 * deriv (timed n a) 0)) atTop
      (𝓝 (2*fallScale a*coupling*sourceMass)) := by
  apply (transfer (fun n => timed n a) (fallScale a) 1
    (fun n hn => measured n hn a 1)).congr
  intro n
  rw [show latticeRadius (diagonal n) = (n:ℝ)*Real.sqrt 2 from
    LightDeflection.Release.radialSize n]

/-- Positive inward coefficient for a nonzero transverse release. -/
theorem positive_limit {a : ℝ} (ha : a ≠ 0) :
    0 < 2*fallScale a*coupling*sourceMass := by
  have gp : 0 < g := by norm_num [g,Stage2.slope]
  have cp := coupling_pos
  have mp := (source_calibration 0).2
  unfold fallScale H
  positivity

/-- Doubling this preparation's transverse amplitude changes the raw
acceleration derivative by a factor of four at the very same location. -/
theorem amplitude_test (n : ℕ) (hn : 0 < n) (a : ℝ) :
    deriv (timed n (2*a)) 0 = 4 * deriv (timed n a) 0 := by
  rw [(measured n hn (2*a) 0).deriv, (measured n hn a 0).deriv]
  unfold fallScale
  ring

/-- Independently measured linear speed response in the absence of a source.
The drive variable occurs only in this separate calibration. -/
def compliance (n : ℕ) (a : ℝ) := deriv (fun p =>
  speedAfter (outward (diagonal n)) (diagonal n) inwardChart a p 0) 0

theorem compliance_value (n : ℕ) (hn : 0 < n) (a : ℝ) :
    compliance n a = mobility a := by
  obtain ⟨e,u⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  exact (sourceFreePush e hi hj u a).deriv

/-- A response ratio is independent of a within this preparation family.
It is distinct from raw acceleration and does not imply universal free fall. -/
theorem normalized_limit {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (latticeRadius (diagonal n))^2 *
      (Real.sqrt 2 * deriv (timed n a) 0) / compliance n a) atTop
      (𝓝 (2 * (19*H*g/S) * coupling * sourceMass)) := by
  have h := (motion_limit a).div_const (mobility a)
  rw [show 2 * fallScale a * coupling * sourceMass / mobility a =
      2 * (19*H*g/S) * coupling * sourceMass by
        rw [← normalizedResponse ha, inverseResponse]
        ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [compliance_value n hn a]

/-- Rephasing the transverse input can suppress or reverse the initial signal.
Both alternatives have the same unperturbed history at zero strength. -/
theorem phase_test (n : ℕ) (hn : 0 < n) (a : ℝ) :
    let j := diagonal n
    let i := outward j
    (∀ f : CubicSite → CubicSite, spinTrial {i,j} a 0 (rephase f 0) =
      launchPair {i,j} (fun _ => 0) a 0) ∧
    ∀ᶠ s : ℝ in 𝓝 0,
      controlled i j inwardChart a (fun _ => i) s / (rate n s)^2 = 0 ∧
      controlled i j inwardChart a (Equiv.swap i j) s / (rate n s)^2 = -timed n a s := by
  intro j i
  refine ⟨fun f => identicalFreeTrial _ _ f, ?_⟩
  obtain ⟨e,u⟩ := radialLink (diagonal n)
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  filter_upwards [controlTest e hi hj u a, conversion n a] with s c t
  unfold i j
  rw [c.1,c.2,t,raw,zero_div,neg_div]
  exact ⟨rfl,rfl⟩

/-- The phase tests leave the entire current layer, both initial charge
profiles and the off-pair clock at the next layer unchanged. -/
theorem control_inputs (n : ℕ) (a : ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ z : CubicSite → ℂ,
      let A := LightDeflection.Release.pairSet (diagonal n)
      let q := spinTrial A a s z
      let r := R.trial (diagonal n) a s
      Stage1.FreelyEvolves (1/19) q ∧ q 1 = r 1 ∧
      (∀ i, excess q (history s) 0 i = excess r (history s) 0 i ∧
        cloudExcess q (history s) 0 i = cloudExcess r (history s) 0 i) ∧
      V37CycleClockLoad.clock (q 2) (detector n) =
        V37CycleClockLoad.clock (r 2) (detector n) := by
  have off : detector n ∉ LightDeflection.Release.pairSet (diagonal n) := by
    simp only [LightDeflection.Release.pairSet, next, Finset.mem_insert, Finset.mem_singleton]
    rintro (eq|eq) <;> have h := congrFun eq 0 <;> norm_num [detector,diagonal] at h
  filter_upwards [environment] with s h
  intro z A q r
  have b := sameStart A a z h.1
  have u : driveAt (diagonal n) 0 = fun _ => 0 := by funext k; simp [driveAt]
  refine ⟨b.1.body,rfl,?_,?_⟩
  · unfold r R.trial LightDeflection.Release.trial
    rw [u]
    exact b.2
  · have e : (q 2).chi (detector n) = (r 2).chi (detector n) := by
      simp only [q, r, LightDeflection.Release.trial, spinTrial, launchPair,
        evolve, advance, spinPrior, A, ite_eq_right off, u]
    unfold V37CycleClockLoad.clock V37CycleClockLoad.y
    rw [e]

end LeanNewton.Motion
end
