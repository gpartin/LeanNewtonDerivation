import Companion.CollectiveJoint
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000


/-- Net change of inward flux through all crossing C19 bonds.
Both face and edge weights are included by across. -/
def influx (D A : Patch) (k : ℕ) (s η : ℝ) (u : CubicSite → ℂ) (a : ℝ) :=
  let q := skyRun A s a (pulse u) (sizeAt η a)
  across D (fun i j => flow (q (k+1)) i j / (a^2*S) - flow (q k) i j / (a^2*S))

theorem shellLimit {D A : Patch} {k : ℕ} (h : clearSurface D A k)
    (η : ℝ) (u : CubicSite → ℂ) :
    ∀ᶠ s : ℝ in 𝓝 0, Tendsto (influx D A k s η u) (𝓝[>] 0)
      (𝓝 (observedStep E V D k s)) := by
  have t : ∀ᶠ s : ℝ in 𝓝 0, ∀ i ∈ D, ∀ d, nb i d ∉ D →
      Tendsto (fun a => let q := skyRun A s a (pulse u) (sizeAt η a)
        flow (q (k+1)) i (nb i d) / (a^2*S) - flow (q k) i (nb i d) / (a^2*S))
        (𝓝[>] 0) (𝓝 (probeLink E V (k+1) i (nb i d) s - probeLink E V k i (nb i d) s)) := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    apply eventually_all.mpr
    intro d
    by_cases r : nb i d ∈ D
    · exact Eventually.of_forall fun _ hn => (hn r).elim
    obtain ⟨x,y⟩ := h i hi d r
    filter_upwards [identify x y,identify x.1 y.1] with s g l
    intro _
    rw [← g,← l]
    exact (edgeLimit A s η u _ _ _).sub (edgeLimit A s η u _ _ _)
  filter_upwards [t] with s e
  unfold influx observedStep across
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro d _
  by_cases r : nb i d ∈ D
  · simp only [r,ite_true]
    exact tendsto_const_nhds
  simp only [r,ite_false]
  exact (e i hi d r).const_mul _

def surfaceGain := 12*localScale/χref

theorem positiveSurface : 0 < surfaceGain := by
  have gp : 0 < g := by norm_num [g,Stage2.slope]
  have u : 0 < U := by linarith [rangeU.1]
  unfold surfaceGain localScale LightDeflection.X H
  positivity

theorem shellResponse {D A : Patch} {k : ℕ} (m : surrounds D) (h : clearSurface D A k)
    (η : ℝ) (u : CubicSite → ℂ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      dist (influx D A k s η u a / s) surfaceGain < δ := by
  have q (l : ℕ) (i j) (x : safe A l i) (y : safe A l j) : probeLink E V l i j 0 = 0 := by
    have t := (quietCorrection (quietCone (matched _) l _ x).1).1
    have r := (quietCorrection (quietCone (matched _) l _ y).1).1
    rw [probeLink,t,r,add_zero,add_zero,cleanLink,rotorFlow,beatZero]
    simp
  have z : observedStep E V D k 0 = 0 := by
    unfold observedStep across
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro d _
    split
    · rfl
    next y =>
      obtain ⟨a,b⟩ := h i hi d y
      simp only [q _ _ _ a b,q _ _ _ a.1 b.1,sub_zero,mul_zero]
  have r : Tendsto (fun s => observedStep E V D k s / s) (𝓝[>] 0) (𝓝 surfaceGain) := by
    simpa only [zero_add,z,sub_zero,smul_eq_mul,div_eq_inv_mul,surfaceGain] using
      (sustainedSurface (matched A) m h).tendsto_slope_zero_right
  filter_upwards [(shellLimit h η u).filter_mono nhdsWithin_le_nhds,
    Metric.tendsto_nhds.mp r _ (half_pos p)] with s e b
  filter_upwards [Metric.tendsto_nhds.mp (e.div_const s) _ (half_pos p)] with a c
  exact lt_of_le_of_lt (dist_triangle _ (observedStep E V D k s / s) _) (by linarith only [b,c])

private theorem earlier {A : Patch} {i : CubicSite} {k n : ℕ} (h : safe A n i)
    (p : k ≤ n) : safe A k i := by
  induction p with
  | refl => exact h
  | step _ ih => exact ih h.1

/-- One preparation for every step through N. The whole cut responds
inward in aggregate. Individual boundary terms can have either sign. -/
theorem closedInflow (N : ℕ) (η : ℝ) (u : CubicSite → ℂ) {ε : ℝ} (p : 0 < ε) :
    ∃ D A, surrounds D ∧ clearSurface D A N ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
        ∀ k ≤ N, 0 < influx D A k s η u a ∧
          |influx D A k s η u a / s - surfaceGain| < ε := by
  obtain ⟨D,A,m,h⟩ := windows N
  refine ⟨D,A,m,h,?_⟩
  have b (k : ℕ) (j : k ∈ Finset.range (N+1)) : clearSurface D A k := by
    intro i hi d hd
    rw [Finset.mem_range] at j
    obtain ⟨x,y⟩ := h i hi d hd
    exact ⟨earlier x j,earlier y j⟩
  have r := (Finset.eventually_all (Finset.range (N+1))).mpr
    (fun k j => shellResponse m (b k j) η u (lt_min p positiveSurface))
  filter_upwards [r,self_mem_nhdsWithin] with s f y
  filter_upwards [(Finset.eventually_all (Finset.range (N+1))).mpr f] with a g
  intro k hk
  have v := g k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [Real.dist_eq] at v
  obtain ⟨w,t⟩ := lt_min_iff.mp v
  have z : 0 < influx D A k s η u a / s := by linarith only [(abs_lt.mp t).1]
  exact ⟨by simpa only [zero_mul] using (lt_div_iff₀ (show 0 < s from y)).mp z,w⟩

end LeanNewton.Collective
end
