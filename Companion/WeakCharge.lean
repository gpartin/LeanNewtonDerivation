import Companion.WeakFlow

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

theorem initial (n : ℕ) (a s : ℝ) : weight n a s 0 = weight n 1 s 0 := rfl

theorem still_pair (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (i : CubicSite) :
    weight n a s 1 i = weight n 1 s 0 i :=
  firstStill (dressed_pair n a h) rfl i

theorem same2 (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (i j : CubicSite) :
    flow (q n a s 2) i j = a^2 * flow (q n 1 s 2) i j := by
  rw [at_two n a h,at_two n 1 h,split_flow,split_flow,mid_area,mid_area]
  simp [bilinear]

theorem first_flux (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    flux n (q n a s 2) = a^2 * base n s := by
  have d := (signals n h zero_lt_one).1
  simp only [inv_one,one_pow,one_mul] at d
  rw [d]
  change _ = _ * flux n (q n 1 s 2)
  simp only [flux,LightDeflection.Matter.drift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  rw [same2 n a h]
  ring

theorem second (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) (i : CubicSite) :
    weight n a s 2 i = weight n 1 s 0 i + a^2*(weight n 1 s 2 i-weight n 1 s 0 i) := by
  have e (v : ℝ) := excessStep (dressed_pair n v h) 1 i
  have f (v : ℝ) : weight n v s 2 i - weight n 1 s 0 i =
      (1/19)*∑ d, -2*c19Weight d*flow (q n v s 2) i (nb i d) := by
    rw [← still_pair n v h i]
    exact e v
  rw [add_comm,← sub_eq_iff_eq_add,f a,f 1,mul_left_comm (a^2)]
  refine congrArg (fun w : ℝ => (1/19)*w) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [same2 n a h]
  ring

theorem two_out (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    {i : CubicSite} (hi : i ∉ pair n) : weight n a s 2 i = 0 :=
  (counts (dressed_pair n a h) (radialLink (diagonal n)).1 rfl
    (noOuter _ _ _ h)).2.2 i hi

theorem three_out (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    {i : CubicSite} (hi : i ∉ expand (pair n)) : weight n a s 3 i = 0 := by
  have off (j) (hj : j ∉ pair n) : same (q n a s 2) (history s 2) j :=
    offPair _ _ _ h j hj
  have y : same (q n a s 3) (history s 3) i := by
    rw [forced (dressed_pair n a h).body 1,forced h.free 1]
    exact locality _ ⟨rfl,rfl⟩ (off i (smaller hi)) (fun d => off _ (around hi d))
  have z (j) : flow (q n a s 3) i j = 0 := by
    rw [flowArea,axialArea (toAxial y (h.axis 3 i))]
    simp
  have e := excessStep (dressed_pair n a h) 2 i
  change weight n a s 3 i - weight n a s 2 i = _ at e
  rw [two_out n a h (smaller hi)] at e
  simpa [z] using e

def shell (n : ℕ) := expand (pair n) \ pair n

theorem shell_weight (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    {i : CubicSite} (hi : i ∈ shell n) :
    weight n a s 3 i = a^2 * deposit n s (a^2) i := by
  rw [deposit_eq n a h,two_out n a h (Finset.mem_sdiff.mp hi).2,zero_add]

def leakage (n : ℕ) (s a : ℝ) := ∑ i ∈ shell n, |weight n a s 3 i|

private theorem sum_limit (A : Patch) (g : ℝ → CubicSite → ℝ)
    (h : ∀ i, Continuous (fun z => g z i)) :
    Tendsto (fun a : ℝ => ∑ i ∈ A, |a^2*g (a^2) i|) (𝓝 0) (𝓝 0) := by
  let f := fun a : ℝ => ∑ i ∈ A, |a^2*g (a^2) i|
  have c : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝 0) (𝓝 (f 0)) := c.continuousAt
  rwa [show f 0 = 0 by simp [f]] at lim

theorem leakage_limit (n : ℕ) {s : ℝ} (h : Bath (history s)) :
    Tendsto (leakage n s) (𝓝 0) (𝓝 0) := by
  let f := fun a : ℝ => ∑ i ∈ shell n, |a^2*deposit n s (a^2) i|
  have g : leakage n s = f := by
    funext a
    exact Finset.sum_congr rfl fun i hi => congrArg abs (shell_weight n a h hi)
  rw [g]
  exact sum_limit (shell n) (deposit n s) (deposit_cont n s)

end LeanNewton.Weak
end
