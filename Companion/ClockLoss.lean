import Companion.ClockStencil

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 450000

/-- Outward part of the signed interference since layer four.
Cancel opposite currents *before* taking the negative part. -/
def adverse (n : ℕ) (a s : ℝ) (i : ℕ) :=
  max 0 (-signalSum n a s 4 i)

/-- A clock-weighted squared loss. Large adverse swings of short duration
need not defeat the average. -/
def lossSq (n : ℕ) (a s : ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range (N+1), tick n a s (4+i) * (adverse n a s i)^2

def lateTime (n : ℕ) (a s : ℝ) (N : ℕ) :=
  ∑ i ∈ Finset.range (N+1), tick n a s (4+i)

theorem adverse_bound (n : ℕ) (a s : ℝ) (i : ℕ) :
    (361 * adverse n a s i)^2 ≤
      budget n 4 i (oddField n a s) * budget n 4 i (evenField n a s) := by
  apply le_trans _ (window_bound n a s 4 i)
  unfold adverse
  rcases le_total 0 (-signalSum n a s 4 i) with h|h
  · rw [max_eq_right h,mul_neg,neg_sq]
  · rw [max_eq_left h,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private theorem split_clock (n : ℕ) (a s r : ℝ) (t : 0 < tick n a s 2) (N : ℕ) :
    (running n a s (N+2) - r) * elapsed n a s (N+2) =
    (running n a s 1 - r) * elapsed n a s 1 +
      ∑ i ∈ Finset.range (N+1), tick n a s (4+i) *
        (track n a s (4+i) - track n a s 0 - r) := by
  have move (k) : (running n a s k - r) * elapsed n a s k =
      ∑ i ∈ Finset.range (k+1), tick n a s (i+2) *
        (track n a s (i+2) - track n a s 0 - r) := by
    unfold running
    rw [sub_mul,div_mul_cancel₀ _ (elapsed_pos n a s t k).ne']
    simp only [elapsed,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  have cut (f : ℕ → ℝ) :
      (∑ i ∈ Finset.range (N+2+1), f (i+2)) =
      (∑ i ∈ Finset.range (1+1), f (i+2)) +
        ∑ i ∈ Finset.range (N+1), f (4+i) := by
    rw [show N+2+1 = (1+1)+(N+1) by omega,Finset.sum_range_add]
    apply congrArg ((∑ i ∈ Finset.range (1+1), f (i+2)) + ·)
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1+1+i+2 = 4+i by omega]
  rw [move,move]
  exact cut (fun i => tick n a s i * (track n a s i - track n a s 0 - r))

/-- No assumption about the sign of a later position or velocity.
Defeating the margin requires more than the displayed mean square
outward loss, even if the clock stalls at some later endpoints. -/
theorem loss_required (n : ℕ) {s a : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (t : 0 < tick n a s 2) (d : 0 < track n a s 2 - track n a s 0)
    (r : ℝ) (hr : r < 2)
    (m : r * (track n a s 2 - track n a s 0) < running n a s 1)
    (g : 2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0)
    (N : ℕ) (bad : running n a s (N+2) ≤ r * (track n a s 2 - track n a s 0)) :
    lateTime n a s N * ((2-r) * signalSum n a s 0 2)^2 < lossSq n a s N := by
  let D := track n a s 2 - track n a s 0
  let A := (2-r) * signalSum n a s 0 2
  let P := 152 * After.load n s
  have hp : 0 < P := by unfold P; positivity
  have e : A = (2-r) * (P * D) := by
    unfold A P D
    rw [window n a h u,Nat.zero_add]
  have pa : 0 < A := by rw [e]; exact mul_pos (sub_pos.mpr hr) (mul_pos hp d)
  let v := fun i => tick n a s (4+i) * (track n a s (4+i) - track n a s 0 - r * D)
  have out : (∑ i ∈ Finset.range (N+1), v i) < 0 := by
    have y := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr bad) (elapsed_pos n a s t (N+2)).le
    rw [split_clock n a s _ t N] at y
    have j := mul_pos (sub_pos.mpr m) (elapsed_pos n a s t 1)
    exact lt_of_lt_of_le (lt_add_of_pos_left _ j) y
  have z (i) : tick n a s (4+i) * A^2 - tick n a s (4+i) * (adverse n a s i)^2 ≤
      (2*A*P) * v i := by
    have x : -signalSum n a s 4 i ≤ adverse n a s i := le_max_right _ _
    rw [window n a h u] at x
    have y : A - adverse n a s i ≤ P * (track n a s (4+i) - track n a s 0 - r * D) := by
      change -(P * _) ≤ _ at x
      have j := mul_lt_mul_of_pos_left g hp
      change P * (2 * D) < _ at j
      linarith only [x,e,j]
    have b := mul_le_mul_of_nonneg_left y (show 0 ≤ 2*A by positivity)
    have c : A^2 - (adverse n a s i)^2 ≤ 2*A*P * (track n a s (4+i) - track n a s 0 - r * D) :=
      by nlinarith only [b,sq_nonneg (A - adverse n a s i)]
    unfold v
    rw [← mul_sub,mul_left_comm (2*A*P)]
    exact mul_le_mul_of_nonneg_left c (nonnegative_tick n a s _)
  have step := Finset.sum_le_sum (s:=Finset.range (N+1)) fun i _ => z i
  rw [← Finset.mul_sum] at step
  have w := step.trans_lt (mul_neg_of_pos_of_neg (by positivity) out)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at w
  exact sub_neg.mp w


/-- A single release, arbitrarily weak. At *every* later cutoff the
mean stays inward unless the live interference exceeds the barrier.
The statement includes the existential probe and all its early gates. -/
theorem fixed_probe_barrier (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < D ∧ X 3 < X 0 ∧ 2 * D < X 4 - X 0 ∧
      (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
      0 < signalSum n a s 0 2 ∧
      (∀ k ≤ 2, 0.09 * D < running n a s k) ∧
      (∀ N, running n a s (N+2) ≤ 0 →
        lateTime n a s N * (2 * signalSum n a s 0 2)^2 < lossSq n a s N) ∧
      (∀ r : ℝ, r ≤ 0.09 →
        (∀ N, lossSq n a s N ≤ lateTime n a s N * ((2-r) * signalSum n a s 0 2)^2) →
        ∀ k, r * D < running n a s k) := by
  filter_upwards [prepared n (by omega),fourth_bias n hn ε he,
    window_signs n hn ε he 2 0.09 le_rfl,measured_bias n (by omega) ε he,
    same_probe n hn ε he] with s data f v m fixed
  obtain ⟨h,_,_,u,_⟩ := data
  intro δ hd
  obtain ⟨w,hw,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (f.and (v.and m))
  obtain ⟨a,ha,al,_,_,_,_,_,_,_,_,distinct,_⟩ :=
    fixed (min δ w) (lt_min hd hw)
  obtain ⟨low,high⟩ := lt_min_iff.mp al
  obtain ⟨F,V,M⟩ := ok (show a ∈ Set.Ioo 0 w from ⟨ha,high⟩)
  obtain ⟨free,b,p,l,_,d,rev,_,g,_⟩ := F
  have t := M.2.2.2.2.1
  have first (k : ℕ) (hk : k ≤ 2) := (V.2.2.2.2.2.2 k hk).2.1 (Or.inl hk)
  have start (r : ℝ) (hr : r ≤ 0.09) (k : ℕ) (hk : k ≤ 2) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr d.le) (first k hk)
  refine ⟨a,ha,low,free,b,p,l,d,by linarith only [rev,d],g,distinct,?_,first,?_,?_⟩
  · rw [window n a h u,Nat.zero_add]
    exact mul_pos (by positivity) d
  · intro N bad
    have loss := loss_required n h u t d 0 (by norm_num) (start 0 (by norm_num) 1 (by decide))
      g N (by simpa using bad)
    simpa using loss
  intro r hr cost k
  by_cases hk : k ≤ 2
  · exact start r hr k hk
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
  exact lt_of_not_ge fun bad => (cost N).not_gt
    (loss_required n h u t d r (by linarith only [hr]) (start r hr 1 (by decide)) g N bad)

end LeanNewton.Weak.Drift
end
