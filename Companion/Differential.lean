import Companion.Symmetry
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

def ns (p v : ℂ) : ℝ := 2*(p.re*v.re+p.im*v.im)

private theorem square_rate (p : ℝ → ℂ) {v : ℂ} (h : HasDerivAt p v 0) :
    HasDerivAt (fun s => Complex.normSq (p s)) (ns (p 0) v) 0 := by
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have b := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  simp only [Complex.normSq_apply]
  convert (a.fun_mul a).fun_add (b.fun_mul b) using 1
  · simp
  simp [ns]
  ring

def dc (t h u d : ℝ) (x y p c f l X Y P R F L : ℂ) : ℂ :=
  let m : ℝ := Complex.normSq p + h*(Complex.normSq c - 361)^5
  let M : ℝ := ns p P + h*(5*(Complex.normSq c-361)^4*ns c R)
  let v : ℝ := Complex.normSq p + Complex.normSq c
  let V : ℝ := ns p P + ns c R
  let a := (2-(m:ℂ)*t)*u - (2*(t:ℂ))*((d:ℂ)+star p*f*t)
  let b := (2-(v:ℂ)*t)*p-x
  let e := (2-(m:ℂ)*t)*c-y-(2*(t:ℂ))*l
  let o := (2*(t:ℂ)^2)*star c*f
  let da := (-(M:ℂ)*t)*u - (2*(t:ℂ))*((star P*f+star p*F)*t)
  let db := -(V:ℂ)*t*p + (2-(v:ℂ)*t)*P-X
  let de := -(M:ℂ)*t*c + (2-(m:ℂ)*t)*R-Y-(2*(t:ℂ))*L
  let do' := (2*(t:ℂ)^2)*(star R*f+star c*F)
  da*b+a*db-(de*o+e*do')

theorem cell_rate (t h u d : ℝ) {x y p c f l : ℝ → ℂ} {X Y P R F L : ℂ}
    (hx : HasDerivAt x X 0) (hy : HasDerivAt y Y 0) (hp : HasDerivAt p P 0)
    (hc : HasDerivAt c R 0) (hf : HasDerivAt f F 0) (hl : HasDerivAt l L 0) :
    HasDerivAt (fun s => cell t h (x s) (y s) (p s) (c s) u d (f s) (l s))
      (dc t h u d (x 0) (y 0) (p 0) (c 0) (f 0) (l 0) X Y P R F L) 0 := by
  have r := square_rate _ hp
  have z := square_rate _ hc
  have m := ((r.fun_add (((z.sub_const 361).fun_pow 5).const_mul h)).ofReal_comp.mul_const
    (t:ℂ)).const_sub 2
  have v := ((r.fun_add z).ofReal_comp.mul_const (t:ℂ)).const_sub 2
  have a := (m.mul_const (u:ℂ)).fun_sub
    ((((hp.star.fun_mul hf).mul_const (t:ℂ)).const_add (d:ℂ)).const_mul (2*(t:ℂ)))
  have b := (v.fun_mul hp).fun_sub hx
  have e := ((m.fun_mul hc).fun_sub hy).fun_sub (hl.const_mul (2*(t:ℂ)))
  have o := (hc.star.const_mul (2*(t:ℂ)^2)).fun_mul hf
  convert (a.fun_mul b).fun_sub (e.fun_mul o) using 1
  · rfl
  norm_num only [dc,neg_mul,mul_add,mul_assoc,Nat.cast_ofNat]

def resp (r t h : ℝ) (A B : ℂ) (b D : ℝ) (B' : ℂ) (b' D' u k X Y : ℝ) :=
  let p := (B^2-(u:ℂ))*b
  let c := A^2*↑(r+u*D : ℝ)
  let P := 2*B*B'*b+(B^2-(u:ℂ))*b'
  let R := A^2*↑(-1+u*D' : ℝ)
  let d := 24*u-k
  dc t h u d (B*b) (A*r) p c ((d:ℂ)*((B^2-1)*b)) ((d:ℂ)*(A^2*D))
    ((X:ℂ)*(B'*b+B*b')) ((X:ℂ)*(-A)) ((X:ℂ)*P) ((X:ℂ)*R)
    ((Y:ℂ)*(2*B*B'*b+(B^2-1)*b')) ((Y:ℂ)*(A^2*D'))

end LeanNewton.Weak
end
