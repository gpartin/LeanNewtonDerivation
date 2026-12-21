import Companion.RadiusLayers

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

def pushR (k : ℕ) (p : P) := tally (List.ofFn (fun d =>
  (lit (wt d * jump d)).mul (fieldR k (shift p d)).v))

def coeffR (k : ℕ) (q : P) := tally ((shell k).map (fun p =>
  ((fieldR k p).s q).conj.mul (pushR k p)))

def fluxR (n k : ℕ) (i : CubicSite) :=
  ∑ d, ↑(c19Weight d * rel i (nb i d) : ℝ) * (jets n (k+1) (nb i d)).area.val

theorem pushR_valid {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R) (p : P) :
    (pushR k p).ok (fluxR n k (loc n p)) := by
  let f := fun d => ↑(c19Weight d * rel (loc n p) (nb (loc n p) d) : ℝ) *
    (jets n (k+1) (nb (loc n p) d)).area.val
  let x := fun d => (lit (wt d * jump d)).mul (fieldR k (shift p d)).v
  have h (d : C19Neighbor) : (x d).ok (f d) := by
    have e : rel (loc n p) (nb (loc n p) d) = (jump d:ℝ) := by
      simp [jump,rel,lateral,stepAt]; ring
    unfold x f
    rw [e,weightZ,← Int.cast_mul,loc_step]
    push_cast
    have t := lit_ok (wt d * jump d)
    rw [Int.cast_mul] at t
    exact t.mul (valid_fields hn k hk _).2.1
  have u := tally_ok (x:=x) (f:=f) (List.ofFn id) (fun d _ => h d)
  simpa only [List.map_ofFn,Function.comp_def,id_eq,List.sum_ofFn,pushR,fluxR,x,f] using u

theorem flip_fluxR {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R) (p : P) :
    fluxR n k (flip n (loc n p)) = -fluxR n k (loc n p) := by
  unfold fluxR
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  have r : nb (flip n (loc n p)) (flipDir d) =
      flip n (nb (loc n p) d) := (mirroredNeighbor _ _ _).symm
  have e (i j : CubicSite) : rel (flip n i) (flip n j) = -rel i j := by
    simp [rel,flip,lateral,mirror]; ring
  rw [r,keepWeight,e,loc_step,← (valid_fields hn k hk (shift p d)).1]
  simp

theorem local_fluxR (n k : ℕ) (i : CubicSite) :
    localRate n (k+1) i = skew (jets n (k+1) i).area.slope (fluxR n k i) := by
  simp only [localRate,skew,fluxR,Finset.mul_sum,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp [Complex.mul_im,Complex.mul_re]
  ring

end Drift.Certificate.Cert
end LeanNewton.Weak
end
