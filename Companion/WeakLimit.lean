import Companion.WeakTest

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

private theorem mass_cont (y : ℝ → C3) (h : ∀ k, Continuous (fun z => y z k)) :
    Continuous (fun z => (1/19:ℝ)*((Real.sqrt (mass z (y z))/19)/(χref/19))) := by
  have c (k) : Continuous (fun z => Complex.normSq (y z k)) :=
    Complex.continuous_normSq.comp (h k)
  unfold mass
  fun_prop

private theorem rate_cont (x y : Q) (i : CubicSite) :
    Continuous (fun z => (1/19:ℝ)*((Real.sqrt (mass z ((rows z x y).chi i))/19)/(χref/19))) := by
  have m (v : C3) : Continuous (fun z => mass z v) := by unfold mass; fun_prop
  have t (v g : C3) (k : Fin 3) : Continuous (fun z => twist z v g k) := by
    fin_cases k <;> simp [twist] <;> fun_prop
  have u (k : Fin 3) : Continuous (fun z => (rows z x y).chi i k) := by
    simp only [rows]
    fun_prop
  exact mass_cont (fun z => (rows z x y).chi i) u

theorem margin_cont (n : ℕ) (s : ℝ) : Continuous (margin n s) :=
  ((inward_cont n s).mul_const _).sub
    ((rate_cont (history s 1) (middle (pair n) s 1) (detector n)).const_mul _)

def success (n : ℕ) (a s : ℝ) :=
  speed n a s 1 < speed n a s 2 ∧ nonnegative n a s

def strict (n : ℕ) (s : ℝ) :=
  0 < margin n s 0 ∧ ∀ i ∈ shell n, 0 < deposit n s 0 i

def fails (n : ℕ) (s : ℝ) :=
  margin n s 0 < 0 ∨ ∃ i ∈ shell n, deposit n s 0 i < 0

private theorem transfer_sign (f : ℝ → ℝ) (h : Continuous f) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (0 < f 0 → 0 < f (a^2)) ∧ (f 0 < 0 → f (a^2) < 0) := by
  have c : Continuous (fun a : ℝ => f (a^2)) := by fun_prop
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  rcases lt_trichotomy (f 0) 0 with neg|eq|pos
  · have g : ∀ᶠ a : ℝ in 𝓝 0, f (a^2) < 0 :=
      c.continuousAt.eventually (gt_mem_nhds (by simpa using neg))
    exact g.mono (fun _ e => ⟨fun z => (neg.not_gt z).elim,fun _ => e⟩)
  · exact Eventually.of_forall fun a => by simp [eq]
  · have g : ∀ᶠ a : ℝ in 𝓝 0, 0 < f (a^2) :=
      c.continuousAt.eventually (lt_mem_nhds (by simpa using pos))
    exact g.mono (fun _ e => ⟨fun _ => e,fun z => (pos.not_gt z).elim⟩)

private theorem all_signs (A : Patch) (f : ℝ → CubicSite → ℝ)
    (h : ∀ i, Continuous (fun z => f z i)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i ∈ A,
      (0 < f 0 i → 0 < f (a^2) i) ∧ (f 0 i < 0 → f (a^2) i < 0) :=
  (Finset.eventually_all _).mpr fun i _ => transfer_sign (fun z => f z i) (h i)

private theorem apply_signs (A : Patch) (f : ℝ → CubicSite → ℝ) (r : ℝ → ℝ) (a : ℝ)
    (u : ∀ i ∈ A, (0 < f 0 i → 0 < f (a^2) i) ∧ (f 0 i < 0 → f (a^2) i < 0))
    (g : (0 < r 0 → 0 < r (a^2)) ∧ (r 0 < 0 → r (a^2) < 0)) :
    ((0 < r 0 ∧ ∀ i ∈ A, 0 < f 0 i) → (0 < r (a^2) ∧ ∀ i ∈ A, 0 ≤ f (a^2) i)) ∧
    ((r 0 < 0 ∨ ∃ i ∈ A, f 0 i < 0) → ¬(0 < r (a^2) ∧ ∀ i ∈ A, 0 ≤ f (a^2) i)) := by
  constructor
  · rintro ⟨m,d⟩
    exact ⟨g.1 m,fun i hi => ((u i hi).1 (d i hi)).le⟩
  · rintro (m|⟨i,hi,d⟩) e
    · exact (g.2 m).not_gt e.1
    · exact ((u i hi).2 d).not_ge (e.2 i hi)

/-- Strict leading signs decide the whole weak-amplitude tail at a fixed source.
A zero coefficient is deliberately left undecided. -/
theorem leading_test (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (strict n s → success n a s) ∧ (fails n s → ¬success n a s) := by
  filter_upwards [weak_release n hn 1 zero_lt_one] with s v
  have all : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i ∈ shell n,
      (0 < deposit n s 0 i → 0 < deposit n s (a^2) i) ∧
      (deposit n s 0 i < 0 → deposit n s (a^2) i < 0) :=
    all_signs (shell n) (deposit n s) (deposit_cont n s)
  filter_upwards [v,all,transfer_sign (margin n s) (margin_cont n s)] with a w u g
  obtain ⟨_,_,_,_,_,_,_,_,_,iff⟩ := w
  unfold success
  rw [iff]
  exact apply_signs (shell n) (deposit n s) (margin n s) a u g

end LeanNewton.Weak
end
