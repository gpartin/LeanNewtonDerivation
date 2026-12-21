import Companion.Persistence

noncomputable section
namespace LeanNewton.After
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000


/-- Excess above the matched background at the outer release site. -/
def outer (n : ℕ) (a s : ℝ) (k : ℕ) :=
  excess (R.trial (diagonal n) a s) (history s) k (outward (diagonal n))

/-- Exact test for whether the outer contribution is still nonnegative.
The same drive-free preparation is used throughout. -/
theorem balance (n : ℕ) {s t : ℝ} (h : Bath (history s)) (hm : 0 < load n s)
    (ht : 0 < t) :
    t^2 * outer n t⁻¹ s 2 = t^2 * outer n 1 s 0 - (1/19) * base n s := by
  let j := diagonal n
  let i := outward j
  let q := R.trial j t⁻¹ s
  obtain ⟨link,chart⟩ := radialLink j
  have b : Dressed q (history s) {i,j} := pairDressed _ _ _ h
  have off : ∀ l ∉ ({i,j} : Patch), W (q 2) l = 0 := noOuter _ _ _ h
  have x := (shortCenter b link rfl off inwardChart).2
  rw [chart,mul_one] at x
  change track n t⁻¹ s 2 - track n t⁻¹ s 1 = (2/19)*flow (q 2) i j / load n s at x
  rw [distance n _ h 1 (by decide)] at x
  have f := (div_left_inj₀ hm.ne').mp x
  have z : outer n t⁻¹ s 2 = outer n 1 s 0 - (2/19)*flow (q 2) i j :=
    (counts b link rfl off).1
  rw [z,(signals n h ht).1, mul_sub, ← f]
  ring

private theorem small_product (a b : ℝ) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝 0, t^2*a < (1/19)*b := by
  have c : Continuous (fun t : ℝ => t^2*a) := by fun_prop
  exact c.continuousAt.eventually (gt_mem_nhds (by simpa using
    (mul_pos (by norm_num : (0:ℝ) < 1/19) hb)))

private theorem below_zero {t x a b : ℝ} (ht : 0 < t)
    (eq : t^2*x = t^2*a - (1/19)*b) (small : t^2*a < (1/19)*b) : x < 0 := by
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)).mp
  rw [mul_zero,eq]
  exact sub_neg.mpr small

private theorem same_outer (n : ℕ) (a s : ℝ) : outer n a s 0 = outer n 1 s 0 := rfl

private theorem sign_test (f g : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (e : ∀ t : ℝ, 0 < t → t^2 * f t = t^2 * a - (1/19) * b)
    (u : ∀ t : ℝ, g t = a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < g t ∧ f t < 0 := by
  filter_upwards [(small_product a b hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t h ht
  change 0 < t at ht
  rw [u t]
  exact ⟨ha,below_zero ht (e t ht) h⟩

/-- The asymptotic acceleration test eventually has a negative weight.
The signed center in this regime cannot be read as a positive barycenter. -/
theorem negative_outer (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < outer n t⁻¹ s 0 ∧ outer n t⁻¹ s 2 < 0 := by
  let i := outward (diagonal n)
  obtain ⟨hi,_,_⟩ := nearer (exterior n hn)
  filter_upwards [prepared n hn,
    (matterStart (pair n) (driveAt (diagonal n) 0) 1 i).filter_mono nhdsWithin_le_nhds,
    (positiveDose hi).filter_mono nhdsWithin_le_nhds] with s data init hd
  obtain ⟨env,_,_,hm,hb⟩ := data
  rw [ite_eq_left (show i ∈ pair n by simp [pair,i,LightDeflection.Release.pairSet])] at init
  change outer n 1 s 0 = dose i s / (1/19) at init
  have ho : 0 < outer n 1 s 0 := by rw [init]; exact div_pos hd (by norm_num)
  exact sign_test (fun t => outer n t⁻¹ s 2) (fun t => outer n t⁻¹ s 0)
    (outer n 1 s 0) (base n s) ho hb (fun _ ht => balance n env hm ht)
    (fun t => same_outer n t⁻¹ s)

end LeanNewton.After
end
