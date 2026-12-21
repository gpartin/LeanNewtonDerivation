import Companion.CollectiveGrowth
import Companion.CollectiveDirect
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 150000


theorem nearJoint (n k : ℕ) (η : ℝ) (u : CubicSite → ℂ) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
    0 < clock n (k+1) s (pulse u) (sizeAt η a) ∧
    0 < clock n (k+1) 0 (pulse u) (sizeAt η a) ∧
    dist (measured n k s a (pulse u) (sizeAt η a)) (clean n k s a) < δ := by
  have t := finiteClock n k (pulse u)
  have z := skyLimit n k η u
  have f : Tendsto (sizeAt η) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (sizeAt η) := by unfold sizeAt; fun_prop
    simpa [sizeAt] using! (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  filter_upwards [t,z] with s h e
  have p := (((e.sub z.self_of_nhds).div_const s).const_mul (radiusSq n))
  have q := (((referenceLimit n k s).sub (referenceLimit n k 0)).div_const s).const_mul (radiusSq n)
  have l := p.sub q
  rw [sub_self] at l
  filter_upwards [f.eventually (h 0).2, f.eventually (t.self_of_nhds 0).2,
    Metric.tendsto_nhds.mp l δ d] with a r v g
  refine ⟨r.2,v.2,?_⟩
  change dist (measured n k s a (pulse u) (sizeAt η a) - clean n k s a) 0 < δ at g
  rw [Real.dist_eq,sub_zero] at g
  rw [Real.dist_eq]
  exact g

theorem jointResponse (η : ℝ) (u : CubicSite → ℂ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Success n s a (pulse u) (sizeAt η a) ε := by
  let δ := min ε gain / 3
  have d : 0 < δ := div_pos (lt_min e gain_pos) (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp inverseSquare δ d] with n outer
  have z := (Finset.eventually_all (Finset.range n)).mpr
    (fun k _ => (nearJoint n k η u d).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ))))
  filter_upwards [z,simultaneous (n:=n) d] with s z₁ middle
  have zz := (Finset.eventually_all (Finset.range n)).mpr z₁
  filter_upwards [zz,middle] with a r m
  intro k hk
  obtain ⟨p,q,inner⟩ := r k (Finset.mem_range.mpr (by omega))
  have near : |measured n k s a (pulse u) (sizeAt η a) - gain| < min ε gain := by
    change dist (radiusSq n * coeff n) gain < δ at outer
    rw [← Real.dist_eq]
    have h := dist_triangle (measured n k s a (pulse u) (sizeAt η a)) (clean n k s a) gain
    have g := dist_triangle (clean n k s a) (radiusSq n * coeff n) gain
    linarith only [h,g,inner,m k hk,outer,show δ = min ε gain / 3 from rfl]
  obtain ⟨small,pos⟩ := lt_min_iff.mp near
  exact ⟨p,q,by linarith only [(abs_lt.mp pos).1],small⟩



def rises (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (a : ℝ) (i : CubicSite) :=
  let q := skyRun A s a (pulse u) (sizeAt η a)
  Complex.normSq ((q 1).chi i 2) < Complex.normSq ((q 2).chi i 2)

theorem initialPulse (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (a : ℝ) (i : CubicSite) :
    (skyRun A s a (pulse u) (sizeAt η a) 0).chi i 0 = (↑a : ℂ)^2 * u i := by
  simp [skyRun,evolve,start,pulse,sizeAt]

theorem risingPatch (A : Patch) {η : ℝ} (p : 0 < η) (u : CubicSite → ℂ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i ∈ A, rises A s η u a i := by
  filter_upwards [environment.filter_mono nhdsWithin_le_nhds] with s h
  have ri (i) : 0 < rad s i := by
    rw [← (h.2 0 i).1]; linarith only [(h.1.radius 0 i).1]
  apply (Finset.eventually_all A).mpr
  intro i _
  exact recoveringTrial A h.1 p u i (ri i)

theorem directWindow (η : ℝ) (u : CubicSite → ℂ) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∀ k : ℕ, k+1 < n → 0 < currentStep n k (skyRun (patch n) s a (pulse u) (sizeAt η a)) := by
  filter_upwards [inverseSquare.eventually (lt_mem_nhds gain_pos)] with n c
  have cn : 0 < coeff n := pos_of_mul_pos_right c (sq_nonneg _)
  have ds := (Finset.eventually_all (Finset.range (n-1))).mpr
    (fun k hk => directLimit (n:=n) (k:=k) (by rw [Finset.mem_range] at hk; omega) η u)
  filter_upwards [ds] with s d
  filter_upwards [(Finset.eventually_all (Finset.range (n-1))).mpr d] with a l
  intro k hk
  exact l k (Finset.mem_range.mpr (by omega)) cn


private theorem combine (f g h : ℕ → ℝ → ℝ → Prop)
    (f₁ : ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, f n s a)
    (g₁ : ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, g n s a)
    (h₁ : ∀ n, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0, h n s a) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ 0 < s ∧ f n s a ∧ g n s a ∧ h n s a := by
  filter_upwards [f₁,g₁] with n r t
  filter_upwards [r,t,h₁ n,self_mem_nhdsWithin] with s j k l v
  filter_upwards [j,k,l,self_mem_nhdsWithin] with a x y z w
  exact ⟨w,v,x,y,z⟩

/-- One freely evolved preparation at each distance for the entire window. -/
theorem jointWitness {η : ℝ} (p : 0 < η) (u : CubicSite → ℂ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ 0 < s ∧ Success n s a (pulse u) (sizeAt η a) ε ∧
      (∀ k : ℕ, k+1 < n → 0 < currentStep n k (skyRun (patch n) s a (pulse u) (sizeAt η a))) ∧
      ∀ i ∈ patch n, rises (patch n) s η u a i := by
  exact combine
    (fun n s a => Success n s a (pulse u) (sizeAt η a) ε)
    (fun n s a => ∀ k : ℕ, k+1 < n → 0 < currentStep n k (skyRun (patch n) s a (pulse u) (sizeAt η a)))
    (fun n s a => ∀ i ∈ patch n, rises (patch n) s η u a i)
    (jointResponse η u e) (directWindow η u) (fun n => risingPatch (patch n) p u)

end LeanNewton.Collective
end
