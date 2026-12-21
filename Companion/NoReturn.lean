import Mathlib.Analysis.Real.Cardinality
import Companion.TopLink
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000

namespace Drift

def L (n : ℕ) (s : ℝ) (k : ℕ) : ℝ → Q := fun a => q n a s k

private theorem start (n : ℕ) {s : ℝ} (h : Bath (history s)) :
    Leading (L n s 2) 0 1 (middle (pair n) s 0) := by
  constructor
  · intro i k
    simp only [L,at_two n _ h]
    fin_cases k <;> simp [shrink,cut,middle] <;> exact Top.const _
  · intro i k
    simp only [L,at_two n _ h]
    fin_cases k
    · by_cases e : i ∈ pair n
      · simpa [shrink,cut,middle,e] using Top.var
      simpa [shrink,cut,middle,e] using Top.zero 1
    · simpa [shrink,cut,middle] using Top.zero 1
    simp [shrink,cut,middle]
    exact (Top.const _).raise (by decide)

theorem middle_peak (n : ℕ) (s : ℝ) : Peak n (middle (pair n) s 0) 1 := by
  constructor
  · intro i
    funext k
    fin_cases k <;> by_cases m : i ∈ pair n <;> simp [middle,m]
  · intro i; rfl

def fixedDrift (n : ℕ) (V : Q) := LightDeflection.Matter.drift (pair n) inwardChart V

theorem restrict_drift {n : ℕ} {V : Q} {r : ℝ} (h : Peak n V r) {D : Patch}
    (cover : pair n ⊆ D) :
    LightDeflection.Matter.drift D inwardChart V = fixedDrift n V := by
  symm
  apply Finset.sum_subset cover
  intro i _ m
  simp [flowArea,h.off m]

structure Level (n : ℕ) (s : ℝ) (k p c : ℕ) (Y : Q) : Prop where
  now : Leading (L n s (k+2)) p c Y
  gap : p < c
  old : ∃ b d U, b ≤ p ∧ d ≤ c ∧ Leading (L n s (k+1)) b d U
  peak : ∃ r, r ≠ 0 ∧ Peak n Y r
  pos : 0 < fixedDrift n Y

theorem first_level (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < base n s) :
    Level n s 0 0 1 (middle (pair n) s 0) := by
  refine ⟨start n h,by decide,⟨0,0,history s 1,le_rfl,by decide,?_⟩,
    ⟨1,one_ne_zero,middle_peak n s⟩,?_⟩
  · constructor <;> intro i k <;> exact Top.const _
  rw [← restrict_drift (middle_peak n s) (reachMono (pair n) (show 0 ≤ 3 by decide))]
  simpa only [base,flux,LightDeflection.Matter.drift,flowArea,mid_area] using u

theorem Level.next {n k p c : ℕ} {s : ℝ} {V : Q} (l : Level n s k p c V)
    (h : Bath (history s)) : Level n s (k+1) (c+c+p) (11*c) (high V) := by
  obtain ⟨b,d,U,hb,hd,g⟩ := l.old
  obtain ⟨r,hr,v⟩ := l.peak
  have pc := l.gap
  refine ⟨?_,by omega,⟨p,c,V,by omega,by omega,l.now⟩,⟨strong r,?_,v.next⟩,?_⟩
  · have w : L n s (k+1+2) = fun a => advance (1/19) (L n s (k+1) a) (L n s (k+2) a) := by
      funext a
      exact forced (dressed_pair n a h).body (k+1)
    rw [w]
    exact next_top g l.now hb hd pc
  · unfold strong
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hr)
  unfold fixedDrift
  rw [v.drift]
  exact mul_pos (mul_pos gain_pos (by positivity)) l.pos

/-- The cumulative sum, as a function of transverse amplitude. -/
def total (n : ℕ) (s : ℝ) (k : ℕ) (a : ℝ) :=
  ∑ t ∈ Finset.range k, projectedFlow n a s t

theorem accumulate (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < base n s) (k : ℕ) :
    ∃ p c Y, Level n s k p c Y ∧
      Top (fun a => (total n s (k+2) a:ℂ)) (c+p+(c+p)) (fixedDrift n Y:ℂ) ∧
      ∀ j ≤ k+1, Top (fun a => (total n s j a:ℂ)) (c+p+(c+p)) 0 := by
  have step (t p c : ℕ) (V : Q) (w : Level n s t p c V)
      (b : Top (fun a => (total n s (t+1) a:ℂ)) (c+p+(c+p)) 0) :
      Top (fun a => (total n s (t+2) a:ℂ)) (c+p+(c+p)) (fixedDrift n V:ℂ) := by
    have e (a) : total n s (t+2) a = total n s (t+1) a + projectedFlow n a s (t+1) :=
      Finset.sum_range_succ _ _
    obtain ⟨r,_,v⟩ := w.peak
    have z := b.add (w.now.current (reach (pair n) (t+2)) inwardChart)
    rw [zero_add,restrict_drift v (reachMono (pair n) (show 0 ≤ t+2 by omega))] at z
    simp only [e,Complex.ofReal_add]
    exact z
  induction k with
  | zero =>
    have w := first_level n h u
    have b : ∀ j ≤ 1, Top (fun a => (total n s j a:ℂ)) 2 0 := by
      intro j hj
      have z (a) : projectedFlow n a s 0 = 0 := by
        have e (i) : W (q n a s 1) i = 0 := axialArea (h.axis 1 i)
        simp [projectedFlow,LightDeflection.Matter.drift,flowArea,e]
      interval_cases j <;> simpa [total,z] using Top.zero 2
    exact ⟨0,1,_,w,step 0 _ _ _ w (b 1 le_rfl),b⟩
  | succ k ih =>
    obtain ⟨p,c,Y,w,v,b⟩ := ih
    have a := w.next h
    have z := w.gap
    have l : c+p+(c+p) < 11*c+(c+c+p)+(11*c+(c+c+p)) := by omega
    refine ⟨_,_,_,a,step _ _ _ _ a (v.raise l),?_⟩
    intro j hj
    by_cases e : j = k+2
    · subst j; exact v.raise l
    exact (b j (by omega)).raise l

def returns (n : ℕ) (s : ℝ) (k j : ℕ) :=
  {a : ℝ | j ≤ k+1 ∧ track n a s (k+2) = track n a s j}

theorem finite_returns (n : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < base n s) (l : 0 < After.load n s) (k j : ℕ) :
    (returns n s k j).Finite := by
  obtain ⟨p,c,Y,w,v,b⟩ := accumulate n h u k
  by_cases hj : j ≤ k+1
  · have nz : (fixedDrift n Y:ℂ) - 0 ≠ 0 := by
      rw [sub_zero]
      exact_mod_cast w.pos.ne'
    apply ((v.sub (b j hj)).roots nz).subset
    intro a ha
    have eq := (cumulative n a h (k+2)).symm.trans
      ((congrArg (fun x => x - track n a s 0) ha.2).trans (cumulative n a h j))
    have e : total n s (k+2) a = total n s j a :=
      mul_left_cancel₀ (by norm_num : (1/19:ℝ) ≠ 0) ((div_left_inj₀ l.ne').mp eq)
    exact sub_eq_zero.mpr (congrArg Complex.ofReal e)
  simp [returns,hj]

/-- A single exceptional set for all time pairs. -/
theorem no_repeat (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ E : Set ℝ, E.Countable ∧
      ∀ a ∉ E, ∀ k j : ℕ, j ≤ k+1 → track n a s (k+2) ≠ track n a s j := by
  filter_upwards [prepared n hn] with s h
  obtain ⟨h,_,_,l,u⟩ := h
  refine ⟨⋃ k, ⋃ j, returns n s k j,
    Set.countable_iUnion fun k => Set.countable_iUnion fun j =>
      (finite_returns n h u l k j).countable,?_⟩
  intro a ha k j le eq
  exact ha (Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨j,le,eq⟩⟩)

/-- One arbitrarily weak preparation, all observation pairs at once.
The localization assertion ends at layer three. -/
theorem single_release (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      on_pair n a s ∧ nonnegative n a s ∧ leakage n s a < ε * After.load n s ∧
      track n a s 0 < track n a s 2 ∧ track n a s 3 < track n a s 0 ∧
      ∀ k j : ℕ, j ≤ k+1 → track n a s (k+2) ≠ track n a s j := by
  filter_upwards [no_repeat n (by omega),overshoot n hn ε he] with s r o
  obtain ⟨E,hE,h⟩ := r
  intro δ hd
  obtain ⟨v,hv,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp o
  have a0 : ¬ Set.Ioo 0 (min v δ) ⊆ E := fun p =>
    (not_le.mpr (lt_min (show 0 < v from hv) hd)) (Cardinal.Real.Ioo_countable_iff.mp (hE.mono p))
  obtain ⟨a,ha,ne⟩ := Set.not_subset.mp a0
  obtain ⟨p,t⟩ := ha
  obtain ⟨u,w⟩ := lt_min_iff.mp t
  obtain ⟨f,_,_,_,c,b,d,_,i,_,j⟩ := ok (show a ∈ Set.Ioo 0 v from ⟨p,u⟩)
  exact ⟨a,p,w,f,c,b,d,i,j,h a ne⟩

end Drift
end LeanNewton.Weak
end
