import Companion.PrefixRate

noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate
set_option maxHeartbeats 1500000

/-- Sum a finite stencil of source derivatives, without an evolution at
any sampled amplitude. Every current includes both bond endpoints. -/
def stencilTotal (n j : ℕ) :=
  ∑ k ∈ Finset.range j, 2 * ∑ i ∈ reach (pair n) (k-1), localRate n k i

def stencilClock (n i : ℕ) :=
  let c := (jets n (i+1) (detector n)).c.val
  (1/19:ℝ) * ((Real.sqrt (Complex.normSq c) / 19) / (χref / 19))

def stencilScore (n : ℕ) (r : ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range (k+1), stencilClock n i *
    (stencilTotal n (i+2) - r * stencilTotal n 2)

theorem stencil_exact (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ) :
    stencilScore n r k = prefixRate n r k := by
  have cur (j) : rateSum n j = stencilTotal n j := by
    simp only [rateSum,native_sum,directed_sum n hn,stencilTotal]
  have w (i) : weightAt n 0 0 i = stencilClock n i := by
    have e : (responseState n 0 0 (i+1)).chi (detector n) 2 =
        (jets n (i+1) (detector n)).c.val := (jets_track n hn (i+1) (detector n)).2.1.1
    simp [weightAt,After.reading,density,cut,Fin.sum_univ_succ,e,stencilClock]
  simp only [prefixRate,w,cur,stencilScore]

/-- Positive late stencil margins after the three already proved
prefixes. One neighborhood for the whole window, no endpoint retuning.
A negative coefficient (including r = 0) refutes that margin. -/
theorem window_signs (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (he : 0 < ε) (N : ℕ) (r : ℝ)
    (hr : r ≤ 0.09) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      let X := track n a s
      let D := X 2 - X 0
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧ on_pair n a s ∧
      leakage n s a < ε * After.load n s ∧ 0 < D ∧ X 3 < X 0 ∧
      ∀ k ≤ N, 0 < elapsed n a s k ∧
        (k ≤ 2 ∨ 0 < stencilScore n r k → r * D < running n a s k) ∧
        (stencilScore n r k < 0 → running n a s k < r * D) := by
  have z := (Finset.eventually_all (Finset.range (N+1))).mpr
    (fun k _ => prefix_sign n (by omega) r k)
  filter_upwards [fourth_bias n hn ε he,measured_bias n (by omega) ε he,z] with s f m signs
  filter_upwards [f,m,(Finset.eventually_all _).mpr signs] with a F M p
  obtain ⟨free,b,o,l,_,d,rev,_,_,_,m1,m2⟩ := F
  have t := M.2.2.2.2.1
  refine ⟨free,b,o,l,d,by linarith only [d,rev],?_⟩
  intro k hk
  have y := p k (Finset.mem_range.mpr (by omega))
  rw [stencil_exact n (by omega)]
  refine ⟨elapsed_pos n a s t k,?_,y.2⟩
  rintro (u|v)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr d.le) ?_
    interval_cases k
    · simp only [running,elapsed,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
        mul_div_cancel_left₀ _ t.ne']
      linarith only [d]
    · simpa [running,elapsed,timeOffset,Finset.sum_range_succ] using m1
    · simp only [timeMean,exposure,Finset.sum_insert (by decide : (2:ℕ) ∉ ({3,4}:Finset ℕ)),
        Finset.sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)), Finset.sum_singleton] at m2
      simpa [running,elapsed,Finset.sum_range_succ,add_assoc] using m2
  · exact y.1 v

end LeanNewton.Weak.Drift
end
