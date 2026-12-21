import Companion.SignedCoefficient
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

theorem pair_sum (n : ℕ) (hn : 0 < n) :
    layerRate n 3 = (radiusTwo.map (fun p =>
      localRate n 3 (loc n p) + localRate n 3 (flip n (loc n p)))).sum := by
  have same : (∑ i ∈ reach (pair n) 2, localRate n 3 (flip n i)) =
      ∑ i ∈ reach (pair n) 2, localRate n 3 i := by
    have c : LightDeflection.Dynamic.reflected (mid (home n)) (reach (pair n) 2) =
      reach (pair n) 2 := supportMirror (home n) 1
    conv => rhs; rw [← c]
    rw [LightDeflection.Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
    rfl
  have h : radiusTwo.Nodup := List.nodup_dedup _
  rw [← radius_map,List.sum_toFinset _ (h.map (loc_inj n)),
    List.sum_toFinset _ (h.map (loc_inj n))] at same
  simp only [List.map_map,Function.comp_def] at same
  rw [third_formula n hn,List.sum_map_add,same,two_mul]

theorem estimate (n : ℕ) (hn : 3 ≤ n) :
    ∃ c : P → ℂ, (∀ q, (coeff q).ok (c q)) ∧ (combine n c).im = layerRate n 3 := by
  choose f h e using fun p => (fields n hn p).2.2
  let t (q p : P) := star (f p q) * fluxAt n (loc n p)
  refine ⟨fun q => (radiusTwo.map (t q)).sum,?_,?_⟩
  · intro q
    exact tally_ok radiusTwo (x:=fun p => ((result p).s q).conj.mul (push p))
      (fun p _ => (h p q).conj.mul (push_ok n hn p))
  rw [pair_sum n (by omega)]
  have split (l : List P) : (combine n (fun q => (l.map (t q)).sum)).im =
      (l.map (fun p => localRate n 3 (loc n p) + localRate n 3 (flip n (loc n p)))).sum := by
    induction l with
    | nil => simp [combine]
    | cons p l ih =>
      have y : combine n (fun q => t q p) = star (combine n (f p)) * fluxAt n (loc n p) := by
        simp only [combine,t,star_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp
        ring
      have b : combine n (fun q => ((p::l).map (t q)).sum) =
          combine n (fun q => t q p) + combine n (fun q => (l.map (t q)).sum) := by
        simp only [List.map_cons,List.sum_cons,combine,add_mul,Finset.sum_add_distrib]
      rw [b,Complex.add_im,ih,List.map_cons,List.sum_cons,y,e,local_flux,local_flux,flip_flux n hn]
      simp [skew,sub_eq_add_neg]
      ring
  exact split radiusTwo

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
