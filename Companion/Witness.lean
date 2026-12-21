import Companion.GreenBudget
import Companion.RotorRate
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

open private row_image stencil from Companion.Image

def stencilC (f : CubicSite → ℂ) (i : CubicSite) :=
  ∑ d, (c19Weight d:ℂ)*(f i-f (nb i d))

def weightedC (n : ℕ) (f : CubicSite → ℝ → ℂ) (s : ℝ) (i : CubicSite) :=
  stencilC (fun j => (mask n j:ℂ)*f j s) i
def liftC (i : CubicSite) (s : ℝ) := A0^2*(supplement i s:ℂ)

def amp (n : ℕ) (i : CubicSite) (s : ℝ) :=
  cell (1/361) (3/19^8) ((history s 1).psi i 2) ((history s 1).chi i 2)
    (mp (mask n i) i s) (mc (mask n i) i s) (mask n i) (24*mask n i-count n i)
    (weightedC n (mp 1) s i) (weightedC n liftC s i)

theorem radial_sum (i : CubicSite) (h : i ≠ 0) (s : ℝ) :
    stencilC (fun j => A0^2*(rad s j:ℂ)) i = 0 := by
  have y : rawL c19SliceKernel i = 0 := by
    rw [raw_identity,c19_slice_kernel_fundamental,ite_eq_right h,mul_zero]
  have q : stencilC (fun j => A0^2*(rad s j:ℂ)) i = -(A0^2*(s:ℂ))*↑(rawL c19SliceKernel i) := by
    have e : rawL c19SliceKernel i = ∑ d, c19Weight d * (ker i-ker (nb i d)) := by
      simp only [rawL,nbr,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Flyby.Carrier.total,ker]
    rw [e,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    simp only [rad,radius,Complex.ofReal_sub,Complex.ofReal_mul,ker]; ring
  rw [q,y,Complex.ofReal_zero,mul_zero]

theorem actual (n : ℕ) (i : CubicSite) (hi : i ≠ 0 ∨ i ∉ expand (pair n)) (s : ℝ) (h : Bath (history s)) :
    W (reduced n s 0) i = ![0,amp n i s,0] := by
  let y := middle (pair n) s 1
  have p (j) : y.psi j = ![0,0,mp (mask n j) j s] := by
    by_cases u : j ∈ pair n <;> simp [y,middle,mp,mask,tag,u]
  have c (j) : y.chi j = ![(mask n j:ℂ),0,mc (mask n j) j s] := by
    by_cases u : j ∈ pair n <;> simp [y,middle,mc,mask,tag,u,A0]
  have v (j) : W y j = ![0,(mask n j:ℂ)*mp 1 j s,0] := by
    rw [W,p,c]
    funext k
    fin_cases k <;> by_cases m : j ∈ pair n <;> simp [wedge,mask,tag,m]
  have w : lap (W y) i = ![0,weightedC n (mp 1) s i,0] := by
    funext k
    fin_cases k <;> simp [lap,scalarC19Laplacian,v,weightedC,stencilC]
  let extra := stencilC (fun j => A0^2*(rad s j:ℂ)) i
  have l : lap y.chi i =
      ![↑(24*mask n i-count n i : ℝ),0,extra + weightedC n liftC s i] := by
    funext k
    fin_cases k
    · change lap y.chi i 0 = _
      simpa only [mul_one] using! stencil (pair n) y.chi 0 0 1
        (by intro j; simp [c,mask]) i
    · simp [lap,scalarC19Laplacian,c]
    · change lap y.chi i 2 = extra + weightedC n liftC s i
      unfold extra weightedC stencilC lap scalarC19Laplacian
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      change (c19Weight d:ℂ)*(y.chi i 2-y.chi (nb i d) 2) = _
      simp [c,mc,liftC]; ring
  have m := row_image _ _ _ _ _ _ _ _ _ (h.axis 1 i) (p i) (c i) w l
  rcases hi with z|z
  · rw [show extra = 0 from radial_sum _ z s,zero_add] at m
    exact m
  rw [reduced,show middle (pair n) s 1 = y from rfl,m]
  have v0 : mask n i = 0 := by simp [mask,tag,smaller z]
  have v1 : weightedC n (mp 1) s i = 0 := by
    simp [weightedC,stencilC,mask,tag,smaller z,around z]
  have v2 : count n i = 0 := by simp [count,hits,tag,around z]
  simp [amp,v0,v1,v2,cell]

theorem marked_rate (n : ℕ) (hn : 0 < n) (i : CubicSite)
    (f : CubicSite → ℝ → ℂ) (v V : ℂ)
    (val : ∀ j, f j 0 = v)
    (diff : ∀ j, j ≠ 0 → HasDerivAt (f j) ((ker j:ℂ)*V) 0) :
    weightedC n f 0 i = ↑(24*mask n i-count n i : ℝ)*v ∧
    HasDerivAt (fun s => weightedC n f s i) ((side n i:ℂ)*V) 0 := by
  have fac (g : CubicSite → ℝ) (z : ℂ) :
      stencilC (fun j => (g j:ℂ)*z) i = (rawL g i:ℂ)*z := by
    have q : rawL g i = ∑ d, c19Weight d*(g i-g (nb i d)) := by
      simp only [rawL,nbr,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Flyby.Carrier.total]
    rw [q,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    push_cast; ring
  constructor
  · simp only [weightedC,val]
    exact fac (mask n) v
  have t (j) : HasDerivAt (fun s => (mask n j:ℂ)*f j s) (↑(mask n j*ker j : ℝ)*V) 0 := by
    by_cases m : j ∈ pair n
    · obtain ⟨a,b,_⟩ := nearer (exterior n hn)
      have e : j ≠ 0 := by
        simp only [pair,LightDeflection.Release.pairSet,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl <;> assumption
      rw [Complex.ofReal_mul,mul_assoc]
      exact (diff j e).const_mul _
    simp [mask,tag,m,hasDerivAt_const]
  rw [side,← fac]
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => ((t i).fun_sub (t (nb i d))).const_mul (c19Weight d:ℂ)

end LeanNewton.Weak
end
