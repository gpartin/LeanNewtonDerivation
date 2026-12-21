import Companion.RadiusFlux

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

theorem shell_map (n k : ℕ) : ((shell k).map (loc n)).toFinset = reach (pair n) k := by
  induction k with
  | zero =>
    simp only [shell,List.map_cons,List.map_nil,loc_far,loc_zero,List.toFinset_cons,List.toFinset_nil]
    rfl
  | succ k ih => rw [shell,spread_map,ih,reach]

theorem paired (n k : ℕ) (hn : 0 < n) :
    layerRate n (k+1) = ((shell k).map (fun p =>
      localRate n (k+1) (loc n p) + localRate n (k+1) (flip n (loc n p)))).sum := by
  have mirror : LightDeflection.Dynamic.reflected (mid (home n)) (reach (pair n) k) =
      reach (pair n) k := by
    cases k with
    | zero =>
      ext i
      simp only [LightDeflection.Dynamic.reflected, Finset.mem_image,reach]
      constructor
      · rintro ⟨j,h,rfl⟩
        exact (pairMirror (home n) j).mpr h
      · intro h
        exact ⟨_,(pairMirror (home n) i).mpr h,twice _ _⟩
    | succ k => exact supportMirror (home n) k
  have same : (∑ i ∈ reach (pair n) k, localRate n (k+1) (flip n i)) =
      ∑ i ∈ reach (pair n) k, localRate n (k+1) i := by
    conv => rhs; rw [← mirror]
    rw [LightDeflection.Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
    rfl
  have h : (shell k).Nodup := by
    cases k with
    | zero => decide
    | succ k => exact List.nodup_dedup _
  rw [native_sum,Nat.add_sub_cancel]
  simp only [directed_sum n hn]
  rw [List.sum_map_add]
  rw [← shell_map n k,List.sum_toFinset _ (h.map (loc_inj n)),
    List.sum_toFinset _ (h.map (loc_inj n))] at same
  simp only [List.map_map,Function.comp_def] at same
  rw [← shell_map n k,List.sum_toFinset _ (h.map (loc_inj n))]
  simp only [List.map_map,Function.comp_def,same,two_mul]

theorem enclose_rate {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R) :
    ∃ c : P → ℂ, (∀ q, (coeffR k q).ok (c q)) ∧ (assemble R n c).im = layerRate n (k+1) := by
  choose f h e using fun p => (valid_fields hn k hk p).2.2
  let t (q p : P) := star (f p q) * fluxR n k (loc n p)
  refine ⟨fun q => ((shell k).map (t q)).sum,?_,?_⟩
  · intro q
    exact tally_ok (shell k) (x:=fun p => ((fieldR k p).s q).conj.mul (pushR k p))
      (fun p _ => (h p q).conj.mul (pushR_valid hn k hk p))
  rw [paired n k (by omega)]
  have split (l : List P) : (assemble R n (fun q => (l.map (t q)).sum)).im =
      (l.map (fun p => localRate n (k+1) (loc n p) + localRate n (k+1) (flip n (loc n p)))).sum := by
    induction l with
    | nil => simp [assemble]
    | cons p l ih =>
      have y : assemble R n (fun q => t q p) = star (assemble R n (f p)) * fluxR n k (loc n p) := by
        simp only [assemble,t,star_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        simp
        ring
      have b : assemble R n (fun q => ((p::l).map (t q)).sum) =
          assemble R n (fun q => t q p) + assemble R n (fun q => (l.map (t q)).sum) := by
        simp only [List.map_cons,List.sum_cons,assemble,add_mul,Finset.sum_add_distrib]
      rw [b,Complex.add_im,ih,List.map_cons,List.sum_cons,y,e,local_fluxR,local_fluxR,flip_fluxR hn k hk]
      simp [skew,sub_eq_add_neg]
      ring
  exact split (shell k)

end Drift.Certificate.Cert
end LeanNewton.Weak
end
