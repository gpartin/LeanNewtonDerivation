import Companion.PeakOrder
import Companion.ClimbRows
import Companion.PeakBudget
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 2000000

namespace Certificate.Cert
attribute [local irreducible] coeffR
/-- Use the actual Green differences for all columns. No affine
approximation or assumption on their relative sizes is needed. -/
theorem positive_increment {n R : ℕ} (hn : R < n)
    (pos : ∀ q ∈ columns R, 0 < (coeffR R q).im.l) :
    rateSum n (R+1) < rateSum n (R+2) := by
  obtain ⟨c,h,e⟩ := enclose_rate hn R le_rfl
  have signed (q : P) (hq : q ∈ basis R) : 0 < (c q).im := by
    obtain ⟨x,y⟩ := Finset.mem_filter.mp hq
    have mem : q ∈ columns R :=
      List.mem_filter.mpr ⟨List.mem_toFinset.mp x,decide_eq_true y⟩
    have g : (0:ℝ) < ((coeffR R q).im.l:ℝ) := by exact_mod_cast pos q mem
    exact pos_of_mul_pos_left (g.trans_le (h q).2.1) (by norm_num [unit])
  have gp (q : P) (hq : q ∈ basis R) : 0 < gap n (loc n q) := by
    apply sub_pos.mpr
    apply greenOrder
    · have hh := exterior n (by omega)
      unfold mid home
      omega
    · have w := in_half hq
      simp [lateral,loc,mid]
      omega
  change rateSum n (R+1) < ∑ k ∈ Finset.range (R+1+1), layerRate n k
  rw [Finset.sum_range_succ,← e,assemble,Complex.im_sum]
  apply lt_add_of_pos_right
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact Finset.sum_pos (fun q hq => mul_pos (signed q hq) (gp q hq)) ⟨origin,basis_origin R⟩

end Certificate.Cert
namespace Cycles
theorem fifth_inward (n : ℕ) (hn : 3 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      track n a s 4 < track n a s 5 :=
  compare_weak n (by omega) 4 5
    (Cert.positive_increment hn Cert.Finite.fifth_climbs)

/-- A partial rise cannot end below a previous peak before layer seven.
The first possible drop witnessing such a miss would be at layer eight. -/
theorem earliest {x : ℕ → ℝ} (rest : x 1 = x 0) (start : x 0 < x 2)
    (e : Early x) (rise : x 4 < x 5) {i k : ℕ} (m : Miss x i k) : 6 ≤ k := by
  obtain ⟨le,r,b,_⟩ := m
  have four : x 2 < x 4 := by linarith only [start,e.2.2]
  have top : ∀ j ≤ 4, x j ≤ x 4 := by
    intro j hj
    interval_cases j <;> linarith only [rest,start,four,e.1]
  have z : i < k := lt_of_le_of_ne le (by rintro rfl; exact r.not_ge b.le)
  by_contra! lt
  have u : x (k+1) < x 4 := b.trans_le (top i (by omega))
  interval_cases k
  · omega
  · have eq : i = 0 := by omega
    subst i
    exact start.not_ge b.le
  · exact (e.1.trans start).not_ge r.le
  · exact lt_irrefl _ u
  · exact rise.not_ge u.le
  · exact rise.not_ge (r.trans u).le

/-- The fifth-layer result and the cycle test refer to the same release. -/
theorem narrowed_release (N : ℕ) {ε η : ℝ} (he : 0 < ε) (e : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℝ in 𝓝[>] 0,
      ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧ Joint n 4 N s a ε η ∧
        Verdict (track n a s) (crossTerm n a s) ∧ track n a s 4 < track n a s 5 ∧
        (¬ Advances (track n a s) ↔ ∃ i k, 6 ≤ k ∧ Miss (track n a s) i k) := by
  filter_upwards [eventually_gt_atTop (3:ℕ),cycle_release N he e] with n hn run
  filter_upwards [run,fifth_inward n hn,LeanNewton.After.prepared n (by omega)] with s launch rise env
  obtain ⟨v,hv,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp rise
  intro δ hd
  obtain ⟨a,ha,lt,j,t⟩ := launch (min v δ) (lt_min hv hd)
  obtain ⟨lo,hi⟩ := lt_min_iff.mp lt
  have r := h (show a ∈ Set.Ioo 0 v from ⟨ha,lo⟩)
  refine ⟨a,ha,hi,j,t,r,?_⟩
  rw [t.2.2.2.2.2.1,actual_failure n env.1 env.2.2.2.1 a]
  constructor
  · rintro ⟨i,k,m⟩
    obtain ⟨_,_,_,_,rest,d,drop,bound,up,_⟩ := j.1
    have early : Early (track n a s) :=
      ⟨sub_pos.mp ((div_pos d (by norm_num)).trans drop),bound,up 2 (by decide) (by decide)⟩
    exact ⟨i,k,earliest rest (sub_pos.mp d) early r m,m⟩
  rintro ⟨i,k,_,m⟩
  exact ⟨i,k,m⟩

/-- One two-step comparison removes the first possible failure. The
column hypotheses concern only closed, source-independent intervals. -/
theorem clear_seven (n : ℕ) (hn : 5 < n)
    (cols : ∀ q ∈ Cert.columns 5, 0 ≤ Cert.lowerTwo 4 q + Cert.allowance q)
    (center : 26 < Cert.lowerTwo 4 origin + Cert.allowance origin) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      track n a s 5 < track n a s 7 ∧
      (∀ N ε η, Joint n 4 N s a ε η → ∀ i k, Miss (track n a s) i k → 7 ≤ k) := by
  have sum := Cert.two_step (k:=4) hn cols center
  filter_upwards [fifth_inward n (by omega),compare_weak n (by omega) 5 7 sum] with s l u
  filter_upwards [l,u] with a rise gain
  refine ⟨gain,?_⟩
  intro N ε η j i k m
  obtain ⟨_,_,_,_,rest,d,drop,bound,up,_⟩ := j.1
  have early : Early (track n a s) :=
    ⟨sub_pos.mp ((div_pos d (by norm_num)).trans drop),bound,up 2 (by decide) (by decide)⟩
  have ge := earliest rest (sub_pos.mp d) early rise m
  by_contra! bad
  obtain rfl : k = 6 := by omega
  obtain ⟨le,r,b,_⟩ := m
  have w : i < 6 := lt_of_le_of_ne le (by rintro rfl; exact r.not_ge b.le)
  change track n a s 7 < track n a s i at b
  have beyond := gain.trans b
  have four : track n a s 2 < track n a s 4 := by linarith only [early.2.2,d]
  interval_cases i <;> linarith only [rest,d,early.1,four,rise,beyond]

end Cycles
end LeanNewton.Weak.Drift
end
