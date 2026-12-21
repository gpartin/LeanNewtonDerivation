import Companion.CollectiveSky
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


def clock (n k : ℕ) (s : ℝ) (w : Sky) (b : Size) :=
  V37CycleClockLoad.clock (skyRun (patch n) s 0 w b k) (diagonal n)

/-- Change in inward current over a local reference clock interval
relative to the release epoch. Both trials share the ambient clock. -/
def net (n k : ℕ) (s a : ℝ) (w : Sky) (b : Size) :=
  ((currentStep n k (skyRun (patch n) s a w b) -
    currentStep n k (skyRun (patch n) s 0 w b)) / (a^2*S)) *
    (clock n 0 s w b / clock n (k+1) s w b)

def measured (n k : ℕ) (s a : ℝ) (w : Sky) (b : Size) :=
  radiusSq n * ((net n k s a w b - net n k 0 a w b) / s)

theorem clockBase (n k : ℕ) (w : Sky) :
    ∀ᶠ s : ℝ in 𝓝 0, clock n k s w 0 = rad s (diagonal n) / 19 ∧
      0 < clock n k s w 0 := by
  filter_upwards [point_histories,environment] with s x u
  rw [clock,zeroSky,baseline _ u.1,(x.2 k).2.1]
  refine ⟨rfl,div_pos ?_ (by norm_num)⟩
  change 0 < rad s (diagonal n)
  rw [← (u.2 k _).1]
  linarith [(u.1.radius k (diagonal n)).1]

theorem netBase (n k : ℕ) (w : Sky) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a, net n k s a w 0 = reference n k s a := by
  filter_upwards [clockBase n 0 w,clockBase n (k+1) w,environment] with s c d u
  intro a
  have f (l i j) : flow (history s l) i j = 0 := by
    rw [flowArea,axialArea (u.1.axis l i)]
    simp
  have z : currentStep n k (history s) = 0 := by simp [currentStep,f]
  unfold net
  rw [zeroSky,zeroSky,funext (baseline (patch n) u.1),z,sub_zero,c.1.trans d.1.symm,div_self d.2.ne',mul_one]
  rfl

theorem finiteClock (n k : ℕ) (w : Sky) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a : ℝ, ContinuousAt (net n k s a w) 0 ∧
      ∀ᶠ b in 𝓝 (0:Size), 0 < clock n 0 s w b ∧ 0 < clock n (k+1) s w b := by
  filter_upwards [clockBase n 0 w,clockBase n (k+1) w] with s u v
  intro a
  have C (j) : Continuous (clock n j s w) := clockContinuous n j s w
  refine ⟨?_,((C 0).continuousAt.eventually (lt_mem_nhds u.2)).and
    ((C (k+1)).continuousAt.eventually (lt_mem_nhds v.2))⟩
  exact (((currentContinuous n k s a w).sub (currentContinuous n k s 0 w)).div_const
    (a^2*S)).continuousAt.mul ((C 0).continuousAt.div (C (k+1)).continuousAt v.2.ne')

theorem nearby (n k : ℕ) (w : Sky) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a : ℝ, ∀ᶠ b in 𝓝 (0:Size),
    0 < clock n (k+1) s w b ∧ 0 < clock n (k+1) 0 w b ∧
    dist (measured n k s a w b) (clean n k s a) < δ := by
  have t := finiteClock n k w
  have z := netBase n k w
  filter_upwards [t,z] with s h e
  intro a
  obtain ⟨u,v⟩ := h a
  obtain ⟨p,q⟩ := t.self_of_nhds a
  have c : ContinuousAt (measured n k s a w) 0 :=
    continuousAt_const.mul ((u.sub p).div_const s)
  have eq : measured n k s a w 0 = clean n k s a := by
    rw [measured,e,z.self_of_nhds]; rfl
  rw [← eq]
  filter_upwards [v,q,Metric.tendsto_nhds.mp c.tendsto δ d] with b r f g
  exact ⟨r.2,f.2,g⟩

def Success (n : ℕ) (s a : ℝ) (w : Sky) (b : Size) (ε : ℝ) :=
  ∀ k : ℕ, k+1 < n → 0 < clock n (k+1) s w b ∧ 0 < clock n (k+1) 0 w b ∧
    0 < measured n k s a w b ∧ |measured n k s a w b - gain| < ε

theorem sustainedNative (w : Sky) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∀ᶠ b in 𝓝 (0:Size), Success n s a w b ε := by
  let δ := min ε gain / 3
  have d : 0 < δ := div_pos (lt_min e gain_pos) (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp inverseSquare δ d] with n outer
  have z := (Finset.eventually_all (Finset.range n)).mpr
    (fun k _ => (nearby n k w d).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  filter_upwards [z,simultaneous (n:=n) d] with s z₁ middle
  filter_upwards [middle] with a m
  have zz := (Finset.eventually_all (Finset.range n)).mpr (fun k h => z₁ k h a)
  filter_upwards [zz] with b r
  intro k hk
  obtain ⟨p,q,inner⟩ := r k (Finset.mem_range.mpr (by omega))
  have near : |measured n k s a w b - gain| < min ε gain := by
    change dist (radiusSq n * coeff n) gain < δ at outer
    rw [← Real.dist_eq]
    have h := dist_triangle (measured n k s a w b) (clean n k s a) gain
    have g := dist_triangle (clean n k s a) (radiusSq n * coeff n) gain
    linarith only [h,g,inner,m k hk,outer,show δ = min ε gain / 3 from rfl]
  obtain ⟨small,pos⟩ := lt_min_iff.mp near
  exact ⟨p,q,by linarith only [(abs_lt.mp pos).1],small⟩

end LeanNewton.Collective
end
