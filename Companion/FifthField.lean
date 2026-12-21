import Companion.FifthHome
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

set_option maxRecDepth 8192
attribute [local irreducible] layers jets responseState component
open private state_cont from Companion.WeakHistory
open private continuous_w from Companion.WeakFlow
open private regular_response from Companion.Fourth

/-- One certified cell of the radius-three calculation. Neither a
current nor its sign can be inferred from this component alone. -/
theorem home_bound (n : ℕ) (hn : 3 < n) :
    (component n 4 (home n) 1 0).im < -1 := by
  have m := List.mem_toFinset.mp (Finset.mem_filter.mp (basis_origin 3)).1
  have v := (valid_fields hn 3 le_rfl origin).2.1
  rw [loc_zero] at v
  have e : (fieldR 3 origin).v = (fifth_home_value : Finite.V).x := by
    unfold fieldR restrictJ
    rw [ite_eq_left m]
    simpa only [Finite.fifthCell,Finite.see] using congrArg Finite.V.x Finite.fifth_home
  have z : ((fifth_home_value : Finite.V).x.im.h) < -unit := by decide
  have h := v.2.2
  rw [e] at h
  have w : (component n 4 (home n) 1 0) = (jets n 4 (home n)).area.val :=
    by unfold component; exact (Quad.area_tracks (jets_track n (by omega) 4 (home n))).1
  rw [w]
  have neg := lt_of_le_of_lt h (show ((fifth_home_value : Finite.V).x.im.h:ℝ) < ((-unit:ℤ):ℝ) by exact_mod_cast z)
  rw [Int.cast_neg] at neg
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (unit:ℝ) by norm_num [unit])
  simpa only [neg_mul,one_mul] using neg

/-- On the actual nonlinear release the signed area at the home site
does not disappear after the fourth reading. Keep the transverse scale
explicit and avoid division by the amplitude. -/
private theorem move_area (n k : ℕ) (hn : 0 < n)
    (bound : (component n k (home n) 1 0).im < -1) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (W (q n a s (k+1)) (home n) 1).im < -a := by
  have c : ContinuousAt (fun s => (component n k (home n) 1 s).im) 0 :=
    by
      unfold component
      exact Complex.continuous_im.continuousAt.comp
        (areaSmooth (regular_response n hn k) (home n) 1).continuousAt
  filter_upwards [(c.eventually (gt_mem_nhds bound)).filter_mono nhdsWithin_le_nhds,
    prepared n (by omega)] with s small data
  have b := continuous_w (fun z => responseState n s z k) (home n)
    (state_cont n s k (home n)) 1
  have t : Continuous (fun a : ℝ => (W (responseState n s (a^2) k) (home n) 1).im) :=
    Complex.continuous_im.comp (b.comp (continuous_id.pow 2))
  have ready : ∀ᶠ a : ℝ in 𝓝 0, (W (responseState n s (a^2) k) (home n) 1).im < -1 :=
    t.continuousAt.eventually (gt_mem_nhds (by simpa [component] using small))
  filter_upwards [ready.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a r ha
  have z := mul_lt_mul_of_pos_left r (show 0 < a from ha)
  rw [live_state n a data.1 k,cut_area]
  simpa [areaCut,c3ScaleReal,Complex.mul_im] using z

theorem live_fifth_area (n : ℕ) (hn : 3 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (W (q n a s (4+1)) (home n) 1).im < -a :=
  move_area n 4 (by omega) (home_bound n hn)

end Drift.Certificate.Cert
end LeanNewton.Weak
end
