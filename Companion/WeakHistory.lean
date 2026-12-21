import Companion.NoReturn
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 750000
namespace Drift

/-- The same recurrence in the transverse coordinates of WeakScale.
Index zero here is the committed layer one. -/
def responseState (n : ℕ) (s z : ℝ) : ℕ → Q
  | 0 => history s 1
  | 1 => middle (pair n) s 1
  | k+2 => rows z (responseState n s z k) (responseState n s z (k+1))

theorem live_state (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (k : ℕ) :
    q n a s (k+1) = shrink a (responseState n s (a^2) k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
      cases u; cases v; congr
    change history s 1 = shrink a (history s 1)
    apply eq <;> funext i j <;> obtain ⟨u,v,p,w⟩ := h.axis 1 i <;>
      fin_cases j <;> simp [shrink,cut,u,v,p,w]
  | one => exact at_two n a h
  | more k b c =>
    rw [forced (dressed_pair n a h).body (k+1), b, c, advance_cut, responseState]

def unitFlow (n : ℕ) (s z : ℝ) (k : ℕ) :=
  let x := responseState n s z k
  ∑ i ∈ reach (pair n) (k+1), ∑ d,
    (inwardChart (nb i d)-inwardChart i)*c19Weight d*
      bilinear z (W x i) (W x (nb i d))

def weakSum (n : ℕ) (s : ℝ) (N : ℕ) (z : ℝ) :=
  ∑ k ∈ Finset.range N, unitFlow n s z k

theorem factor_current (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (k : ℕ) :
    projectedFlow n a s k = a^2 * unitFlow n s (a^2) k := by
  simp only [projectedFlow,LightDeflection.Matter.drift,live_state n a h k,
    split_flow,unitFlow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem factor_center (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (N : ℕ) :
    track n a s N - track n a s 0 =
    (1/19) * a^2 * weakSum n s N (a^2) / After.load n s := by
  rw [cumulative n a h N]
  simp only [factor_current n a h, weakSum, ← Finset.mul_sum, mul_assoc]

open private continuous_pair continuous_w from Companion.WeakFlow

private def SmoothRows (y : ℝ → Q) :=
  ∀ i k, Continuous (fun z => (y z).psi i k) ∧ Continuous (fun z => (y z).chi i k)

private theorem lap_cont (x : ℝ → CubicSite → C3)
    (h : ∀ i k, Continuous (fun z => x z i k)) (i : CubicSite) (k : Fin 3) :
    Continuous (fun z => lap (x z) i k) := by
  simp only [lap,scalarC19Laplacian]
  fun_prop

private theorem mass_continuous (x : ℝ → C3) (h : ∀ k, Continuous (fun z => x z k)) :
    Continuous (fun z => mass z (x z)) := by
  have c (k) : Continuous (fun z => Complex.normSq (x z k)) :=
    Complex.continuous_normSq.comp (h k)
  unfold mass
  fun_prop

private theorem twist_continuous (x y : ℝ → C3)
    (h : ∀ k, Continuous (fun z => x z k)) (g : ∀ k, Continuous (fun z => y z k))
    (k : Fin 3) : Continuous (fun z => twist z (x z) (y z) k) := by
  fin_cases k <;> simp [twist] <;> fun_prop

private theorem next_cont {x y : ℝ → Q} (b : SmoothRows x) (c : SmoothRows y) :
    SmoothRows (fun z => rows z (x z) (y z)) := by
  intro i k
  have u (m) := (b i m).1
  have v (m) := (b i m).2
  have p (m) := (c i m).1
  have r (m) := (c i m).2
  have w := lap_cont (fun z => W (y z)) (fun j => continuous_w y j (c j)) i
  have l := lap_cont (fun z => (y z).chi) (fun j t => (c j t).2) i k
  have cp := mass_continuous (fun z => (y z).psi i) p
  have cr := mass_continuous (fun z => (y z).chi i) r
  have tp := twist_continuous (fun z => (y z).psi i) (fun z => lap (W (y z)) i) p w k
  have tr := twist_continuous (fun z => (y z).chi i) (fun z => lap (W (y z)) i) r w k
  constructor <;> simp only [rows] <;> fun_prop

private theorem state_cont (n : ℕ) (s : ℝ) (k : ℕ) :
    SmoothRows (fun z => responseState n s z k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact fun _ _ => ⟨continuous_const,continuous_const⟩
  | one => exact fun _ _ => ⟨continuous_const,continuous_const⟩
  | more k b c =>
    simp only [responseState]
    exact next_cont b c

theorem sum_continuous (n : ℕ) (s : ℝ) (N : ℕ) : Continuous (weakSum n s N) := by
  have c (k i) := continuous_w (fun z => responseState n s z k) i (state_cont n s k i)
  have d (k i j) := continuous_pair (fun z => W (responseState n s z k) i)
    (fun z => W (responseState n s z k) j) (c k i) (c k j)
  unfold weakSum unitFlow
  dsimp only
  apply continuous_finsetSum _
  intro k _
  apply continuous_finsetSum _
  intro i _
  apply continuous_finsetSum _
  intro b _
  exact continuous_const.mul (d k i (nb i b))

open private transfer_sign from Companion.WeakLimit

/-- For a fixed background and each finite horizon retain the first
amplitude-squared coefficient, including the exterior. -/
theorem normalized (n : ℕ) {s : ℝ} (h : Bath (history s)) (N : ℕ) :
    Tendsto (fun a : ℝ => (track n a s N - track n a s 0) / a^2) (𝓝[>] 0)
      (𝓝 ((1/19) * weakSum n s N 0 / After.load n s)) := by
  have t : Continuous (fun a : ℝ => (1/19) * weakSum n s N (a^2) / After.load n s) := by
    have c := sum_continuous n s N
    fun_prop
  have b : Tendsto (fun a : ℝ => (1/19) * weakSum n s N (a^2) / After.load n s)
      (𝓝[>] 0) (𝓝 ((1/19) * weakSum n s N 0 / After.load n s)) := by
    simpa using t.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply b.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have v : 0 < a := ha
  rw [factor_center n a h,div_right_comm, mul_right_comm (1/19:ℝ),mul_div_cancel_right₀ _ (by positivity)]

/-- A single weak neighborhood works for every sample in a fixed window.
At a zero coefficient the sign is deliberately left open. -/
theorem same_window (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (M : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ N ∈ Finset.range (M+1),
      |track n a s N - track n a s 0| < ε ∧
      (0 < weakSum n s N 0 → track n a s 0 < track n a s N) ∧
      (weakSum n s N 0 < 0 → track n a s N < track n a s 0) := by
  apply (Finset.eventually_all _).mpr
  intro N _
  have c := sum_continuous n s N
  have d : Continuous (fun a : ℝ => |(1/19)*a^2*weakSum n s N (a^2) / After.load n s|) := by
    fun_prop
  have small : ∀ᶠ a : ℝ in 𝓝 0, |(1/19)*a^2*weakSum n s N (a^2) / After.load n s| < ε :=
    d.continuousAt.eventually (gt_mem_nhds (by simpa using he))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds, transfer_sign _ c, self_mem_nhdsWithin]
    with a w test ha
  have pa : 0 < a := ha
  refine ⟨by rw [factor_center n a h]; exact w,?_,?_⟩
  · intro e
    apply sub_pos.mp
    rw [factor_center n a h]
    exact div_pos (mul_pos (by positivity) (test.1 e)) u
  · intro e
    apply sub_neg.mp
    rw [factor_center n a h]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (test.2 e)) u

/-- The first unknown term is the full fourth-layer signed overlap.
No independent initial data for that layer may enter the comparison. -/
theorem fourth_test (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    {a : ℝ} (ha : 0 < a) :
    (track n a s 0 < track n a s 4 ↔
      -(base n s + inward n s (a^2)) < unitFlow n s (a^2) 3) ∧
    (track n a s 4 < track n a s 0 ↔
      unitFlow n s (a^2) 3 < -(base n s + inward n s (a^2))) := by
  have t : track n a s 1 = track n a s 0 := by
    have z : projectedFlow n a s 0 = 0 := by
      have w (i) : W (q n a s 1) i = 0 := axialArea (h.axis 1 i)
      simp [projectedFlow,LightDeflection.Matter.drift,flowArea,w]
    apply sub_eq_zero.mp
    rw [cumulative n a h 1]
    simp [z]
  let c := (1/19)*a^2 / After.load n s
  have pc : 0 < c := by unfold c; positivity
  have e : track n a s 2 - track n a s 0 = c * base n s := by
    rw [← t,distance n a h 1 (by decide)]
    change (1/19)*flux n (q n a s 2)/After.load n s = _
    rw [first_flux n a h]
    unfold c
    ring
  have f : track n a s 3 - track n a s 2 = c * inward n s (a^2) := by
    rw [distance n a h 2 (by decide)]
    change (1/19)*flux n (q n a s 3)/After.load n s = _
    rw [inward_eq n a h]
    unfold c
    ring
  have g : track n a s 4 - track n a s 3 = c * unitFlow n s (a^2) 3 := by
    have v : track n a s (3+1) - track n a s 3 =
        (1/19)*projectedFlow n a s 3 / After.load n s :=
      bodyVelocity (pairDressed (pair n) (driveAt (diagonal n) 0) a h)
        (reachMono (pair n) (le_refl (3+1))) inwardChart
    rw [factor_current n a h] at v
    unfold c
    exact v.trans (by ring)
  have criterion (x y : ℝ) : x < y ↔ c*x < c*y := (mul_lt_mul_iff_right₀ pc).symm
  rw [criterion (-(base n s + inward n s (a^2))) _,criterion (unitFlow n s (a^2) 3) _]
  constructor <;> constructor <;> intro y <;> linarith only [e,f,g,y]

end Drift
end LeanNewton.Weak
end
