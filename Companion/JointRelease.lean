import Companion.PairBudget
import Companion.FiniteFall
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

def reserve (n : ℕ) (a s : ℝ) (m : ℕ) :=
  0.09 * (track n a s 2 - track n a s 0) * (elapsed n a s m * After.load n s)

/-- Only the interval after the certified prefix counts. Negative inner-site
gain can cost inward bias, as can charge outside the launch pair. -/
def lateCost (n : ℕ) (a s : ℝ) (m k : ℕ) :=
  (clockSum n a s k (escape n a s) - clockSum n a s m (escape n a s)) -
  (clockSum n a s k (gainAt n a s) - clockSum n a s m (gainAt n a s))

theorem late_reversal_cost (n m : ℕ) {s a ε : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (t : 0 < tick n a s 2) (early : OutAndBack n m a s ε) (k : ℕ)
    (bad : running n a s k ≤ 0) :
    m < k ∧ reserve n a s m < lateCost n a s m k := by
  obtain ⟨_,_,_,_,_,d,_,_,_,w⟩ := early
  have later : m < k := by
    by_contra! hk
    exact bad.not_gt ((mul_pos (by norm_num) d).trans (w k hk).2)
  refine ⟨later,?_⟩
  have seed := mul_lt_mul_of_pos_right (w m le_rfl).2 (mul_pos (elapsed_pos n a s t m) u)
  have last := mul_nonpos_of_nonpos_of_nonneg bad (mul_pos (elapsed_pos n a s t k) u).le
  rw [mean_split n h u a t m] at seed
  rw [mean_split n h u a t k] at last
  have mono : clockSum n a s m (tailAt n a s) + clockSum n a s m (escape n a s) ≤
      clockSum n a s k (tailAt n a s) + clockSum n a s k (escape n a s) := by
    unfold clockSum
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ later.le))
    intro i _ _
    rw [← mul_add]
    exact mul_nonneg (nonnegative_tick n a s _) (by
      linarith only [(abs_le.mp (tail_budget n a s (i+2))).1])
  unfold reserve lateCost
  linarith only [seed,last,mono]

/-- A clock-weighted loss must show up at a specific later reading.
If the original pair never loses more than b minus the absolute exterior
budget, the early reserve protects the mean for the specified clock span. -/
theorem reversal_episode (n m : ℕ) {s a ε : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (t : 0 < tick n a s 2) (early : OutAndBack n m a s ε) (k : ℕ)
    (bad : running n a s k ≤ 0) (b : ℝ)
    (limit : (elapsed n a s k - elapsed n a s m) * b ≤ reserve n a s m) :
    ∃ j, m < j ∧ j ≤ k ∧ 0 < tick n a s (j+2) ∧
      b < escape n a s (j+2) - gainAt n a s (j+2) := by
  obtain ⟨later,loss⟩ := late_reversal_cost n m h u t early k bad
  have sub := Finset.range_mono (Nat.succ_le_succ later.le)
  by_contra! never
  have no : lateCost n a s m k ≤ (elapsed n a s k - elapsed n a s m) * b := by
    unfold lateCost clockSum elapsed
    rw [← Finset.sum_sdiff_eq_sub sub,← Finset.sum_sdiff_eq_sub sub,
        ← Finset.sum_sdiff_eq_sub sub,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_sdiff,Finset.mem_range] at hj
    rw [← mul_sub]
    rcases (nonnegative_tick n a s (j+2)).eq_or_lt with z|pos
    · rw [← z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (never j (by omega) (by omega) pos) pos.le
  exact loss.not_ge (no.trans limit)

private theorem positive_gain (n k : ℕ) {s : ℝ} (h : Bath (history s))
    (u : 0 < After.load n s) (a : ℝ) (d : 0 < track n a s k - track n a s 0)
    (z : escape n a s k = 0) : 0 < gainAt n a s k := by
  have null : tailAt n a s k = 0 := abs_nonpos_iff.mp ((tail_budget n a s k).trans_eq z)
  have eq := track_split n h u a k
  rw [null,add_zero] at eq
  rw [← eq]
  exact mul_pos d u

/-- The initial inward change is an actual increase at the inner site.
No outside excess contributes to this first reading. -/
theorem first_transfer (n : ℕ) {s a : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (k : ℕ) (hk : k ≤ 2) (d : 0 < track n a s k - track n a s 0) :
    0 < gainAt n a s k ∧ escape n a s k = 0 := by
  have z : escape n a s k = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [before_shell n a h (Finset.mem_sdiff.mp hi).2 k hk,abs_zero,mul_zero]
  refine ⟨?_,z⟩
  exact @positive_gain n k s h u a d z

def Joint (n m N : ℕ) (s a ε η : ℝ) : Prop :=
  OutAndBack n m a s ε ∧ Confined n (max N (m+2)) s a ε ∧
  0 < timed n a s ∧ |scaledFall n s a - gravityScale| < η ∧
  (∀ k ≤ 2, 0 < track n a s k - track n a s 0 →
    0 < gainAt n a s k ∧ escape n a s k = 0) ∧
  ((∀ k, 0 < running n a s k) ↔
    ∀ k, -clockSum n a s k (tailAt n a s) < clockSum n a s k (gainAt n a s)) ∧
  (∀ k, running n a s k ≤ 0 → m < k ∧ reserve n a s m < lateCost n a s m k) ∧
  (∀ k, running n a s k ≤ 0 → ∀ b : ℝ,
    (elapsed n a s k - elapsed n a s m) * b ≤ reserve n a s m →
    ∃ j, m < j ∧ j ≤ k ∧ 0 < tick n a s (j+2) ∧
      b < escape n a s (j+2) - gainAt n a s (j+2))

theorem joint_through (m N : ℕ) (cols : ∀ j, 3 ≤ j → j ≤ m → checkCols j = true)
    {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ a : ℝ, 0 < a → a < cutoff → Joint n m N s a ε η := by
  filter_upwards [eventually_gt_atTop (max 2 m),finite_inverse_square e] with n hn far
  have hn0 : 0 < n := by omega
  filter_upwards [prepared n hn0, LeanNewton.Weak.clear n hn0,
    robust_through n m (by omega) (by omega) cols ε he, far,
    (LeanNewton.Motion.release n hn0 one_ne_zero).2] with s data init r f pos
  obtain ⟨h,_,t,u,_⟩ := data
  obtain ⟨b,hb,run⟩ := r
  have c : ∀ᶠ a : ℝ in 𝓝[>] 0, Confined n (max N (m+2)) s a ε :=
    (confined_window n _ h u init he).filter_mono nhdsWithin_le_nhds
  obtain ⟨w,hw,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp c
  refine ⟨min b w,lt_min hb hw,?_⟩
  intro a ha l
  have early := run a ha (lt_min_iff.mp l).1
  have good := ok (show a ∈ Set.Ioo 0 w from ⟨ha,(lt_min_iff.mp l).2⟩)
  have time : 0 < tick n a s 2 := by rw [first_tick n a s h]; exact t
  have acc : 0 < timed n a s := by
    rw [timed_factor n h a]
    exact mul_pos (sq_pos_of_pos ha) pos.2.2.2
  exact ⟨early,good,acc,f a ha.ne',@first_transfer n s a h u,
    all_time_test n h u a time,
    late_reversal_cost n m h u time early,reversal_episode n m h u time early⟩

/-- All three estimates hold for the same freely evolving release. The
concentration horizon N can exceed the prefix of signed motion. -/
theorem common_six (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ a : ℝ, 0 < a → a < cutoff → Joint n 4 N s a ε η := by
  refine joint_through 4 N ?_ he e
  intro j lo hi
  interval_cases j
  · exact checks3
  · exact checks4

/-- One arbitrarily weak release also avoids exact cancellation on every
finite subset of unweighted readings, including any single later reading.
This does not decide the sign of the late clock-weighted measurements. -/
theorem persistent_release (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧ Joint n 4 N s a ε η ∧
        (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
        ∀ k, 2 ≤ k → track n a s k ≠ track n a s 0 := by
  filter_upwards [eventually_gt_atTop (0:ℕ), common_six N he e] with n hn r
  filter_upwards [no_balance n hn,r] with s excl joint
  obtain ⟨E,hE,h⟩ := excl
  obtain ⟨v,hv,launch⟩ := joint
  intro δ hd
  have a0 : ¬ Set.Ioo 0 (min v δ) ⊆ E := fun p =>
    (not_le.mpr (lt_min hv hd)) (Cardinal.Real.Ioo_countable_iff.mp (hE.mono p))
  obtain ⟨a,⟨ha,lt⟩,ne⟩ := Set.not_subset.mp a0
  obtain ⟨u,w⟩ := lt_min_iff.mp lt
  refine ⟨a,ha,w,launch a ha u,h a ne,?_⟩
  intro k hk
  simpa only [offsets,Finset.sum_singleton,ne_eq,sub_eq_zero] using
    h a ne {k} ⟨k,Finset.mem_singleton_self k,hk⟩

end LeanNewton.Weak.Drift
end
