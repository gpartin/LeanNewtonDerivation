import Companion.RadiusMargin
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

open private weak_zero from Companion.Fourth
open private per_source from Companion.Symmetry
open private split_clock from Companion.ClockLoss

/-- One certified column test implies the indicated endpoint lies
inward by more than twice the first displacement, in the nonlinear
history for sufficiently small positive source then probe. -/
theorem endpoint (n R : ℕ) (hn : R < n) (ok : checkCols R = true) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      2 * (track n a s 2 - track n a s 0) < track n a s (R+2) - track n a s 0 := by
  have b : 0 < n := by omega
  let F := fun s z => weakSum n s (R+2) z - 2 * weakSum n s 2 z
  have d := (sum_derivative n b (R+2)).fun_sub ((sum_derivative n b 2).const_mul 2)
  have zero : F 0 0 = 0 := by simp [F,weak_zero n _ (zero_load_pos n b)]
  have y := per_source (fun s => F s 0) d.differentiableAt zero
  change Tendsto _ _ (𝓝 (deriv (fun s => weakSum n s (R+2) 0 - 2 * weakSum n s 2 0) 0)) at y
  rw [d.deriv] at y
  have pos : 0 < rateSum n (R+2) / 722 - 2 * (rateSum n 2 / 722) := by
    linarith only [score_from_check n R hn ok]
  filter_upwards [y.eventually (lt_mem_nhds pos),self_mem_nhdsWithin,
    prepared n b] with s p hs data
  obtain ⟨h,_,_,u,_⟩ := data
  have c : Continuous (fun a : ℝ => F s (a^2)) := by
    have g := sum_continuous n s
    unfold F
    fun_prop
  have j : 0 < F s 0 := by simpa using (lt_div_iff₀ (show 0 < s from hs)).mp p
  have small : ∀ᶠ a : ℝ in 𝓝 0, 0 < F s (a^2) :=
    c.continuousAt.eventually (lt_mem_nhds (by simpa using j))
  filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a t ha
  have pa : 0 < a := ha
  rw [factor_center n a h,factor_center n a h]
  have g := mul_lt_mul_of_pos_left (sub_pos.mp t) (show (0:ℝ) < 1/19*a^2 by positivity)
  rw [← mul_div_assoc,mul_left_comm (2:ℝ)]
  exact div_lt_div_of_pos_right g u

/-- Every prefix measured with its own elapsed clock time. No later
tick is assumed strictly positive. -/
theorem propagate (n : ℕ) (a s : ℝ) (t : 0 < tick n a s 2)
    (d : 0 < track n a s 2 - track n a s 0)
    (early : 0.09 * (track n a s 2 - track n a s 0) < running n a s 1)
    (N : ℕ)
    (later : ∀ j, 2 ≤ j → j ≤ N →
      2 * (track n a s 2 - track n a s 0) < track n a s (j+2) - track n a s 0) :
    ∀ k ≤ N, 0.09 * (track n a s 2 - track n a s 0) < running n a s k := by
  intro k hk
  match k with
  | 0 =>
    simp only [running,elapsed,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      mul_div_cancel_left₀ _ t.ne']
    linarith only [d]
  | 1 => exact early
  | j+2 =>
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ (elapsed_pos n a s t (j+2)).le
    rw [split_clock n a s _ t j]
    apply add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr early) (elapsed_pos n a s t 1))
    apply Finset.sum_nonneg
    intro i hi
    have b := Finset.mem_range.mp hi
    have g := later (i+2) (by omega) (by omega)
    rw [show i+2+2 = 4+i by omega] at g
    exact mul_nonneg (nonnegative_tick n a s _) (by linarith only [g,d])

/-- All the endpoints and all their clock means on one and the same
release. The only additional inputs are integer tests for radii 3..N.
The separate 55-column theorem supplies the radius-two case. -/
theorem bias_through (n N : ℕ) (hn : 3 ≤ n) (far : N < n)
    (cols : ∀ j, 3 ≤ j → j ≤ N → checkCols j = true)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ δ : ℝ, 0 < δ → ∃ a : ℝ, 0 < a ∧ a < δ ∧
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      on_pair n a s ∧ leakage n s a < ε * After.load n s ∧
      0 < D ∧ X 3 < X 0 ∧
      (∀ S : Finset ℕ, (∃ j ∈ S, 2 ≤ j) → offsets n a s S ≠ 0) ∧
      (∀ k ≤ N, 2 ≤ k → 2 * D < X (k+2) - X 0) ∧
      (∀ k ≤ N, 0 < elapsed n a s k ∧ 0.09 * D < running n a s k) := by
  have z : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.Icc 3 N, ∀ᶠ a : ℝ in 𝓝[>] 0,
      2 * (track n a s 2 - track n a s 0) < track n a s (j+2) - track n a s 0 := by
    apply (Finset.eventually_all _).mpr
    intro j hj
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp hj
    exact endpoint n j (by omega) (cols j l r)
  filter_upwards [same_probe n hn ε he,window_signs n hn ε he 1 0.09 le_rfl,
    measured_bias n (by omega) ε he,z] with s sameRelease f m ext
  intro δ hd
  obtain ⟨v,hv,ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (f.and (m.and ((Finset.eventually_all _).mpr ext)))
  obtain ⟨a,ha,al,free,b,p,l,d,r,g,_,distinct,_⟩ :=
    sameRelease (min δ v) (lt_min hd hv)
  obtain ⟨low,high⟩ := lt_min_iff.mp al
  obtain ⟨F,M,E⟩ := ok (show a ∈ Set.Ioo 0 v from ⟨ha,high⟩)
  have early := (F.2.2.2.2.2.2 1 le_rfl).2.1 (Or.inl (by decide))
  have t := M.2.2.2.2.1
  have later (j) (lj : 2 ≤ j) (uj : j ≤ N) :
      2 * (track n a s 2 - track n a s 0) < track n a s (j+2) - track n a s 0 := by
    rcases lj.eq_or_lt with h|h
    · subst j; exact g
    exact E j (Finset.mem_Icc.mpr ⟨h,uj⟩)
  exact ⟨a,ha,low,free,b,p,l,d,r,distinct,fun k hk lo => later k lo hk,
    fun k hk => ⟨elapsed_pos n a s t k,propagate n a s t d early N later k hk⟩⟩

end Drift.Certificate.Cert
end LeanNewton.Weak
end
