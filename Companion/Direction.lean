import Companion.Even
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 380000

def part (n : ℕ) (i : CubicSite) (d : C19Neighbor) :=
  c19Weight d*rel i (nb i d)*skew (grad n i) (imageAt n (nb i d))

theorem amp_initial (n : ℕ) (hn : 2 ≤ n) (i : CubicSite) : amp n i 0 = imageAt n i := by
  have u := actual n i (avoids n hn i) 0 environment.self_of_nhds.1
  rw [zero_image] at u
  exact (congrFun u 1).symm

theorem oriented (n : ℕ) (hn : 2 ≤ n) (i : CubicSite) (d : C19Neighbor) :
    HasDerivAt (fun s => (inwardChart (nb i d)-inwardChart i)*c19Weight d*
      stream n s 0 i (nb i d))
      ((part n i d + part n (nb i d) (c19Reverse d))/722) 0 := by
  let j := nb i d
  have a := localVariation (amplitude_rate n hn i).differentiableAt
    (amplitude_rate n hn j).differentiableAt
  rw [(amplitude_rate n hn i).deriv,(amplitude_rate n hn j).deriv,
    amp_initial n hn,amp_initial n hn] at a
  have b := a.const_mul (c19Weight d * rel i j / 722)
  apply (b.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [environment] with s h
    change (inwardChart j-inwardChart i)*c19Weight d*stream n s 0 i j =
      c19Weight d * rel i j / 722 * (star (amp n i s)*amp n j s).im
    rw [stream,actual n i (avoids n hn i) s h.1,actual n j (avoids n hn j) s h.1]
    simp [bilinear,inwardChart,rel]
    ring
  · simp only [part,weightBack,reverseSite,rel,skew,Complex.add_im,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,j]
    ring

theorem pair_total (n : ℕ) :
    (∑ i ∈ region n, ∑ d, (part n i d+part n (nb i d) (c19Reverse d))/722) =
    (∑ i ∈ region n, term n i)/722 := by
  have eq := Flyby.Modes.reverseWhole (region n) (part n)
    (fun i d h => by
      have v : nb i d ∉ expand (pair n) := fun a => h (in_region a)
      simp [part,clear_image v,skew])
    (fun i d h => by
      have v : i ∉ expand (pair n) := fun a => h (in_region a)
      simp [part,outside_grad n v,skew])
  have e : ∑ i ∈ region n, cost n (flip n i) (grad n (flip n i)) =
      ∑ i ∈ region n, cost n i (grad n i) := by
    have c : LightDeflection.Dynamic.reflected (mid (home n)) (region n) = region n := supportMirror (home n) 2
    conv => rhs; rw [← c]
    rw [LightDeflection.Dynamic.reflected,Finset.sum_image (Function.Involutive.injective (twice _)).injOn]
    rfl
  have y (i) : term n i = cost n i (grad n i)+cost n (flip n i) (grad n (flip n i)) := by
    rw [term,oddG,sub_eq_add_neg,show -grad n (flip n i) = (-1:ℝ)*grad n (flip n i) by simp,
      cost_add,cost_scale,cost_flip]
    simp
  simp only [← Finset.sum_div,Finset.sum_add_distrib,y,e,← eq]
  rfl

end LeanNewton.Weak
end
