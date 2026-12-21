import Companion.WeakCharge

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

def on_pair (n : ℕ) (a s : ℝ) := ∀ i ∈ pair n, ∀ k ≤ 3, 0 < weight n a s k i

theorem clear (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i ∈ pair n, 0 < weight n 1 s 0 i := by
  apply (Finset.eventually_all _).mpr
  intro i hi
  have hnz : i ≠ 0 := by
    obtain ⟨p,u,_⟩ := nearer (exterior n hn)
    simp only [pair,LightDeflection.Release.pairSet,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with e|e
    · exact e.symm ▸ p
    · exact e.symm ▸ u
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [matterStart (pair n) (driveAt (diagonal n) 0) 1 i,positiveDose hnz] with s m d
  rw [ite_eq_left hi] at m
  change weight n 1 s 0 i = _ at m
  rw [m]
  exact div_pos d (by norm_num)

private theorem stays (x y : ℝ) (f : ℝ → ℝ) (hx : 0 < x) (hf : Continuous f) :
    ∀ᶠ a : ℝ in 𝓝 0, 0 < x + a^2*(y-x) ∧
      0 < x + a^2*(y-x) + a^2*f (a^2) := by
  have p : Continuous (fun a : ℝ => x+a^2*(y-x)) := by fun_prop
  have q : Continuous (fun a : ℝ => x+a^2*(y-x)+a^2*f (a^2)) := by fun_prop
  exact (p.continuousAt.eventually (lt_mem_nhds (by simpa using hx))).and
    (q.continuousAt.eventually (lt_mem_nhds (by simpa using hx)))

private theorem four (f : ℝ → ℕ → ℝ) (x y : ℝ) (d : ℝ → ℝ) (p : 0 < x)
    (hd : Continuous d) (h0 : ∀ a, f a 0 = x) (h1 : ∀ a, f a 1 = x)
    (h2 : ∀ a, f a 2 = x + a^2*(y-x))
    (h3 : ∀ a, f a 3 = f a 2 + a^2*d (a^2)) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ k ≤ 3, 0 < f a k := by
  filter_upwards [stays x y d p hd] with a g
  intro k hk
  interval_cases k
  · rwa [h0]
  · rwa [h1]
  · rw [h2]; exact g.1
  · rw [h3,h2]; exact g.2

theorem positive_pair (n : ℕ) {s : ℝ} (h : Bath (history s))
    (init : ∀ i ∈ pair n, 0 < weight n 1 s 0 i) :
    ∀ᶠ a : ℝ in 𝓝 0, on_pair n a s := by
  unfold on_pair
  apply (Finset.eventually_all _).mpr
  intro i hi
  exact four (fun a k => weight n a s k i) (weight n 1 s 0 i) (weight n 1 s 2 i)
    (fun z => deposit n s z i) (init i hi) (deposit_cont n s i)
    (fun a => congrFun (initial n a s) i) (fun a => still_pair n a h i)
    (fun a => second n a h i) (fun a => deposit_eq n a h i)

theorem before_shell (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s))
    {i : CubicSite} (hi : i ∉ pair n) (k : ℕ) (hk : k ≤ 2) :
    weight n a s k i = 0 := by
  have z : weight n a s 1 i = 0 := chargeLag (dressed_pair n a h) 0 i hi
  interval_cases k
  · rw [initial n a s,← still_pair n a h]; exact z
  · exact z
  · exact two_out n a h hi

def nonnegative (n : ℕ) (a s : ℝ) :=
  ∀ k ≤ 3, ∀ i, 0 ≤ weight n a s k i

theorem signs (n : ℕ) {a s : ℝ} (h : Bath (history s)) (ha : 0 < a)
    (ok : on_pair n a s) :
    nonnegative n a s ↔ ∀ i ∈ shell n, 0 ≤ deposit n s (a^2) i := by
  constructor
  · intro p i hi
    have z := p 3 le_rfl i
    rw [shell_weight n a h hi] at z
    exact nonneg_of_mul_nonneg_right z (sq_pos_of_pos ha)
  intro test k hk i
  by_cases hi : i ∈ pair n
  · exact (ok i hi k hk).le
  by_cases kv : k ≤ 2
  · exact (before_shell n a h hi k kv).ge
  have e : k = 3 := by omega
  subst k
  by_cases m : i ∈ expand (pair n)
  · have u := Finset.mem_sdiff.mpr ⟨m,hi⟩
    rw [shell_weight n a h u]
    exact mul_nonneg (sq_nonneg a) (test i u)
  exact (three_out n a h m).ge

end LeanNewton.Weak
end
