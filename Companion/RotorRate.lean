import Companion.SplitRate
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

abbrev ker := c19SliceKernel
abbrev A0 := LeanMetric.alpha
abbrev B0 := carrier
abbrev b0 := Real.sqrt bath

theorem tuning (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (tuned i) ((ker i:ℂ)*slopeB) 0 := by
  have h := (turnSlope i hi).ofReal_comp.fun_add ((pitchSlope i hi).ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext s; apply Complex.ext <;> simp [tuned]
  · apply Complex.ext <;> simp [-Complex.ofReal_div,-Complex.ofReal_mul,slopeB,slopeR,dclock,ker] <;> ring

theorem root_rate (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (fun s => Real.sqrt (pop s i)) (ker i*slopeb) 0 := by
  have p : HasDerivAt (fun s => pop s i) (P1 i) 0 :=
    (matterRate i hi).congr_of_eventuallyEq (normMatter i).symm
  convert p.sqrt (by rw [popZero]; exact background_interior.1.ne') using 1
  rw [popZero]
  unfold slopeb slopeP P1 ker
  ring

theorem supp_rate (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (supplement i) (ker i*slopeD) 0 := by
  have p : HasDerivAt (fun s => pop s i) (P1 i) 0 :=
    (matterRate i hi).congr_of_eventuallyEq (normMatter i).symm
  have r : HasDerivAt (fun s => rad s i) (-ker i) 0 :=
    by simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
  have a := LeanMetric.reference_rotors.2.2.2.1
  convert (p.fun_mul (pitchSlope i hi)).fun_div (r.mul_const A0.im)
    (by simp [rad,radius,A0,a.ne']) using 1
  · rfl
  · rw [popZero,pitchZero]
    simp only [slopeD,slopeP,slopeB,slopeR,P1,ker,dclock,rad,radius,zero_mul,sub_zero,A0]
    ring

theorem first_rate (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (fun s => (history s 1).psi i 2)
      ((ker i:ℂ)*(slopeB*b0+B0*slopeb)) 0 := by
  have t := (tuning i hi).fun_mul (root_rate i hi).ofReal_comp
  apply HasDerivAt.congr_of_eventuallyEq _ (show _ =ᶠ[𝓝 0]
    (fun s => tuned i s * ↑(Real.sqrt (pop s i))) from
    (bathMatter i 1).mono (fun s e => by simpa only [pow_one] using e))
  convert t using 1
  rw [popZero,show tuned i 0 = B0 by rw [tuned,turnZero,pitchZero]; rfl,Complex.ofReal_mul]
  unfold b0
  ring

def mp (u : ℝ) (i : CubicSite) (s : ℝ) :=
  (history s 2).psi i 2 - (u:ℂ)*↑(Real.sqrt (pop s i))
def mc (u : ℝ) (i : CubicSite) (s : ℝ) :=
  A0^2*↑(rad s i+u*supplement i s : ℝ)
def mp0 (u : ℝ) := (B0^2-(u:ℂ))*b0
def mc0 (u : ℝ) := A0^2*↑(χref+u*offset : ℝ)
def mp1 (u : ℝ) := 2*B0*slopeB*b0+(B0^2-(u:ℂ))*slopeb
def mc1 (u : ℝ) := A0^2*↑(-1+u*slopeD : ℝ)

theorem mp_rate (u : ℝ) (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (mp u i) ((ker i:ℂ)*mp1 u) 0 := by
  have a := (root_rate i hi).ofReal_comp
  have v := ((tuning i hi).fun_pow 2).fun_mul a
  have w := v.congr_of_eventuallyEq (show (fun s => (history s 2).psi i 2) =ᶠ[𝓝 0] _
    from bathMatter i 2)
  convert w.fun_sub (a.const_mul (u:ℂ)) using 1
  · rfl
  · rw [popZero,show tuned i 0 = B0 by rw [tuned,turnZero,pitchZero]; rfl,Complex.ofReal_mul]
    simp only [mp1,b0,Nat.cast_ofNat]
    ring

theorem mc_rate (u : ℝ) (i : CubicSite) (hi : i ≠ 0) :
    HasDerivAt (mc u i) ((ker i:ℂ)*mc1 u) 0 := by
  have r : HasDerivAt (fun s => rad s i) (-ker i) 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const (ker i)).const_sub χref
  convert (r.fun_add ((supp_rate i hi).const_mul u)).ofReal_comp.const_mul (A0^2) using 1
  · rfl
  · simp [mc1]; ring

theorem origin_p (u : ℝ) (i : CubicSite) : mp u i 0 = mp0 u := by
  rw [mp,(bathMatter i 2).self_of_nhds,popZero,show tuned i 0 = B0 by rw [tuned,turnZero,pitchZero]; rfl]
  unfold mp0 b0; ring
theorem origin_c (u : ℝ) (i : CubicSite) : mc u i 0 = mc0 u := by
  simp [mc,mc0,supplement,dose,rad,radius,popZero,pitchZero,offset]

end LeanNewton.Weak
end
