import Companion.WeakWindow

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

def reading3 (n : ℕ) (s z : ℝ) :=
  (1/19:ℝ)*((Real.sqrt (mass z ((reduced n s z).chi (detector n)))/19)/(χref/19))

def margin (n : ℕ) (s z : ℝ) :=
  inward n s z * tick n 1 s 2 - base n s * reading3 n s z

private theorem reading_eq (a : ℝ) (v : C3) :
    density (cut a v) = mass (a^2) v := by
  simp [density,cut,mass,Fin.sum_univ_succ,Complex.normSq_ofReal]
  ring

theorem clock3 (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    tick n a s 3 = reading3 n s (a^2) := by
  change (1/19:ℝ)*((Real.sqrt (density ((q n a s 3).chi (detector n)))/19)/(χref/19)) = _
  rw [at_three n a h]
  simp only [shrink,reading_eq,reading3]

private theorem compare_speeds (a b c x y m : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y) (hm : 0 < m) :
    0 < (1/19)*(a^2*b)/m/x ∧
    ((1/19)*(a^2*b)/m/x < (1/19)*(a^2*c)/m/y ↔ 0 < c*x-b*y) := by
  refine ⟨by positivity,?_⟩
  rw [div_lt_div_iff₀ hx hy,div_mul_eq_mul_div _ m y,div_mul_eq_mul_div _ m x,
    div_lt_div_iff_of_pos_right hm]
  simp only [mul_assoc]
  rw [
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/19),
    mul_lt_mul_iff_right₀ (sq_pos_of_pos ha),sub_pos]

theorem acceleration (n : ℕ) {a s : ℝ} (ha : 0 < a)
    (h : Bath (history s)) (hr : 0 < rad s (detector n)) (hx : 0 < tick n 1 s 2)
    (hm : 0 < After.load n s) (hb : 0 < base n s) :
    0 < speed n a s 1 ∧ (speed n a s 1 < speed n a s 2 ↔ 0 < margin n s (a^2)) := by
  have h3 := alive n a h hr
  rw [clock3 n a h] at h3
  have d (k : ℕ) (hk : k+1 ≤ 3) : speed n a s k =
      ((1/19)*flux n (q n a s (k+1))/After.load n s)/tick n a s (k+1) := by
    exact congrArg (fun v : ℝ => v / tick n a s (k+1)) (distance n a h k hk)
  rw [d 1 (by decide),d 2 (by decide),show (1:ℕ)+1 = 2 by rfl,show (2:ℕ)+1 = 3 by rfl,
    first_flux n a h,inward_eq n a h,first_tick n a s h,clock3 n a h]
  exact compare_speeds _ _ _ _ _ _ ha hb hx h3 hm

/-- The one history is confined through layer three, with arbitrarily
small total absolute leakage and a positive core. The two signs remaining
are evaluated on explicit functions of the prepared fields. -/
theorem weak_release (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧
      track n a s 1 = track n a s 0 ∧
      0 < tick n a s 2 ∧ 0 < tick n a s 3 ∧
      0 < speed n a s 1 ∧ on_pair n a s ∧
      (∀ i ∉ pair n, ∀ k ≤ 2, weight n a s k i = 0) ∧
      (∀ i ∉ expand (pair n), weight n a s 3 i = 0) ∧
      leakage n s a < ε * After.load n s ∧
      ((speed n a s 1 < speed n a s 2 ∧ nonnegative n a s) ↔
        (0 < margin n s (a^2) ∧ ∀ i ∈ shell n, 0 ≤ deposit n s (a^2) i)) := by
  filter_upwards [prepared n hn,clear n hn] with s good init
  obtain ⟨h,r,x,m,b⟩ := good
  have small := (leakage_limit n h).eventually (gt_mem_nhds (mul_pos he m))
  filter_upwards [(positive_pair n h init).filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a core leak ha
  change 0 < a at ha
  have body := dressed_pair n a h
  have rest := (shortCenter body (radialLink (diagonal n)).1 rfl
    (noOuter _ _ _ h) inwardChart).1
  have v := acceleration n ha h r x m b
  refine ⟨body.body,rest,?_,alive n a h r,v.1,core,?_,?_,leak,?_⟩
  · rwa [first_tick n a s h]
  · exact fun _ hi k hk => before_shell n a h hi k hk
  · exact fun _ hi => three_out n a h hi
  · exact and_congr v.2 (signs n h ha core)

end LeanNewton.Weak
end
