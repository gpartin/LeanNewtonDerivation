import Companion.HighStep
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 420000

namespace Drift

open private other from Companion.Scale

/-- Shape of the highest coefficients only. The actual fields spread. -/
structure Peak (n : ℕ) (V : Q) (r : ℝ) : Prop where
  chi : ∀ i, V.chi i = if i ∈ pair n then ![(r:ℂ),0,0] else 0
  psi : ∀ i, V.psi i 1 = 0

variable {n : ℕ} {V : Q} {r : ℝ}

theorem Peak.off (h : Peak n V r) {i : CubicSite} (m : i ∉ pair n) : W V i = 0 := by
  funext k
  fin_cases k <;> simp [W,wedge,h.chi,m]

theorem Peak.area (h : Peak n V r) {i : CubicSite} (m : i ∈ pair n) :
    W V i = ![0,(r:ℂ)*V.psi i 2,0] := by
  funext k
  fin_cases k <;> simp [W,wedge,h.chi,h.psi,m]

theorem Peak.first (h : Peak n V r) (i : CubicSite) : lap (W V) i 0 = 0 := by
  have z (j) : W V j 0 = 0 := by
    by_cases m : j ∈ pair n
    · rw [h.area m]; rfl
    rw [h.off m]; rfl
  simp only [lap,scalarC19Laplacian,z,sub_self,mul_zero,Finset.sum_const_zero]

def strong (r : ℝ) := -(3/(361*19^8))*r^11

theorem Peak.next (h : Peak n V r) : Peak n (high V) (strong r) := by
  constructor
  · intro i
    by_cases m : i ∈ pair n
    · funext k
      fin_cases k <;> norm_num [high,scaledStep,cRow,h.chi,m,density,Fin.sum_univ_succ,strong,
        Complex.normSq_ofReal]
      ring
    funext k
    simp [high,scaledStep,cRow,h.chi,m]
  · intro i
    simp [high,scaledStep,pRow,h.psi,adj,h.first,h.chi]
    split <;> simp

attribute [local irreducible] high coeff

theorem Peak.step (h : Peak n V r) (i j : CubicSite) (d : C19Neighbor)
    (eq : pair n = {i,j}) (near : nb i d = j) (w : c19Weight d = 1) :
    W (high V) i = ![0, (coeff:ℂ)*(r:ℂ)^13*((409/361:ℂ)*V.psi i 2 -
      (2/361:ℂ)*V.psi j 2),0] := by
  have off (b : C19Neighbor) (ne : b ≠ d) : W V (nb i b) 1 = 0 := by
    have v : nb i b ≠ j := fun m => ne (uniqueStep i (m.trans near.symm))
    rw [h.off (by simp [eq,other i b,v])]; rfl
  have mi : i ∈ pair n := by simp [eq]
  have mj : j ∈ pair n := by simp [eq]
  have l : lap (W V) i 1 = 24*((r:ℂ)*V.psi i 2) - (r:ℂ)*V.psi j 2 := by
    change (∑ b, (c19Weight b:ℂ)*(W V i 1 - W V (nb i b) 1)) = _
    have ht : ∑ b : C19Neighbor, (c19Weight b:ℂ) = 24 := by
      rw [← Complex.ofReal_sum,Flyby.Carrier.total]
      norm_num
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht]
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d) (fun b _ hb => by rw [off b hb,mul_zero])]
    simp [near,w,h.area mi,h.area mj]
  rw [h.next.area mi]
  refine congrArg (fun x : ℂ => ![0,x,0]) ?_
  norm_num [high,scaledStep,pRow,h.chi,mi,adj,density,Fin.sum_univ_succ,l,
    Complex.normSq_ofReal,strong,coeff]
  ring

theorem Peak.link (h : Peak n V r) (k l : CubicSite) :
    flow (high V) k l = (After.gain*r^24) * flow V k l := by
  let i := far n
  let j := home n
  have e : Link i j := (radialLink j).1
  have p := h.step i j 15 rfl e.near (by norm_num [c19Weight])
  have q := h.step j i (c19Reverse 15) (Finset.pair_comm _ _)
    (by rw [← e.near,reverseSite]) (by rw [weightBack]; norm_num [c19Weight])
  have diag (x : Q) (m : CubicSite) : flow x m m = 0 := by
    have hh := flowRev x m m
    linarith
  have mi : i ∈ pair n := Finset.mem_insert_self _ _
  have mj : j ∈ pair n := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have factor (x y : ℂ) (t u : ℝ) (ht : u = t^13) :
      -(1/361:ℝ) * (star ((coeff:ℂ)*(u:ℂ)*((409/361:ℂ)*x - (2/361:ℂ)*y)) *
        ((coeff:ℂ)*(u:ℂ)*((409/361:ℂ)*y - (2/361:ℂ)*x))).im =
      (After.gain*t^24) * (-(1/361:ℝ) * (star ((t:ℂ)*x) * ((t:ℂ)*y)).im) := by
    simp [Complex.mul_im,Complex.mul_re,After.gain]
    rw [ht]
    ring
  have cross : flow (high V) i j = After.gain*r^24 * flow V i j := by
    have unit (x y : ℂ) : (∑ k : Fin 3,
        (star (![0,x,0] k)*(![0,y,0] k)).im) = (star x*y).im := by
      simp [Fin.sum_univ_succ]
    rw [flowArea,flowArea,p,q,h.area mi,h.area mj,unit,unit]
    simpa only [Complex.ofReal_pow] using factor (V.psi i 2) (V.psi j 2) r (r^13) rfl
  by_cases a : k ∈ pair n
  · by_cases b : l ∈ pair n
    · change k ∈ ({i,j} : Patch) at a
      change l ∈ ({i,j} : Patch) at b
      simp only [Finset.mem_insert,Finset.mem_singleton] at a b
      rcases a with a|a <;> rcases b with b|b <;> rw [a,b]
      · simp only [diag,mul_zero]
      · exact cross
      · rw [flowRev _ i j,flowRev _ i j,cross,mul_neg]
      · simp only [diag,mul_zero]
    simp [flowArea,h.off b,h.next.off b]
  simp [flowArea,h.off a,h.next.off a]

theorem Peak.drift (h : Peak n V r) (D : Patch) :
    LightDeflection.Matter.drift D inwardChart (high V) =
      After.gain*r^24 * LightDeflection.Matter.drift D inwardChart V := by
  simp only [LightDeflection.Matter.drift,h.link,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

end Drift
end LeanNewton.Weak
end
