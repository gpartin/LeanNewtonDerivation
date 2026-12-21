import Companion.CollectiveRecovery
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open private SmoothRows next_cont from Companion.WeakHistory
open private continuous_w continuous_pair from Companion.WeakFlow

/-- A simultaneous weak family. eta sets the initial radial deficit per
matter amplitude. u carries arbitrary transverse data at quadratic order. -/
def sizeAt (η a : ℝ) : Size := (a^2,η*a)

def beginAt (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (k : ℕ) (z : ℝ) :=
  start A s 1 (pulse u) (Real.sqrt z,η*Real.sqrt z) k

def seqAt (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (z : ℝ) : ℕ → Q
  | 0 => beginAt A s η u 0 z
  | 1 => beginAt A s η u 1 z
  | k+2 => rows z (seqAt A s η u z k) (seqAt A s η u z (k+1))

theorem seqContinuous (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (k : ℕ) :
    SmoothRows (fun z => seqAt A s η u z k) := by
  have init (m : ℕ) : SmoothRows (beginAt A s η u m) := by
    intro i j
    refine ⟨continuous_const,?_⟩
    have t (x : ℂ) : Continuous (fun z => (Real.sqrt z:ℂ)*x) :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).mul continuous_const
    have v (r : ℝ) (x : ℂ) : Continuous (fun z => (↑(1-η*Real.sqrt z*r):ℂ)*x) := by fun_prop
    fin_cases j
    · exact t (if m = 0 then (pulse u).old i else (pulse u).now i)
    · exact continuous_const
    · exact v (if m = 0 then (pulse u).rho i else 0) ((shrink 1 (initial A s m)).chi i 2)
  induction k using Nat.twoStepInduction with
  | zero => exact init 0
  | one => exact init 1
  | more k x y => exact next_cont x y

theorem seqZero (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (k : ℕ) :
    seqAt A s η u 0 k = state A s 0 k := by
  have h (m) : beginAt A s η u m 0 = initial A s m := by
    have eq {x y : Q} (p : x.psi = y.psi) (c : x.chi = y.chi) : x=y := by
      cases x; cases y; congr
    apply eq <;> funext i j <;> obtain ⟨v,w,_⟩ := gravityAxial s m i <;>
      fin_cases j <;> simp [beginAt,start,shrink,cut,initial,v,w]
  induction k using Nat.twoStepInduction with
  | zero => exact h 0
  | one => exact h 1
  | more k x y => rw [seqAt,state,x,y]

theorem seqRun (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) {a : ℝ} (p : 0 < a) (k : ℕ) :
    skyRun A s a (pulse u) (sizeAt η a) k = shrink a (seqAt A s η u (a^2) k) := by
  have h (m) : start A s a (pulse u) (sizeAt η a) m = shrink a (beginAt A s η u m (a^2)) := by
    have eq {x y : Q} (p : x.psi = y.psi) (c : x.chi = y.chi) : x=y := by
      cases x; cases y; congr
    apply eq <;> funext i j <;> fin_cases j <;>
      simp [beginAt,start,sizeAt,shrink,cut,Real.sqrt_mul_self p.le,pow_two,mul_assoc]
  induction k using Nat.twoStepInduction with
  | zero => exact h 0
  | one => exact h 1
  | more k x y => rw [forced (freeSky _ _ _ _ _) k,x,y,advance_cut,seqAt]

def onSky (A : Patch) (n k : ℕ) (s η : ℝ) (u : CubicSite → ℂ) (a : ℝ) :=
  currentStep n k (skyRun A s a (pulse u) (sizeAt η a)) / (a^2*S)

theorem edgeLimit (A : Patch) (s η : ℝ) (u : CubicSite → ℂ) (i j : CubicSite) (m : ℕ) :
    Tendsto (fun a => flow (skyRun A s a (pulse u) (sizeAt η a) m) i j / (a^2*S))
      (𝓝[>] 0) (𝓝 (raw A i j m s 0)) := by
  let y := fun z => seqAt A s η u z m
  have c (l) := continuous_w y l (seqContinuous A s η u m l)
  have t : Continuous (fun a : ℝ => bilinear (a^2) (W (y (a^2)) i) (W (y (a^2)) j) / S) :=
    ((continuous_pair _ _ (c i) (c j)).div_const S).comp (continuous_id.pow 2)
  have h := (t.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  rw [show (0:ℝ)^2 = 0 by norm_num,show y 0 = _ from seqZero A s η u m] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have pos : 0 < a := ha
  rw [seqRun _ _ _ _ pos,split_flow,mul_div_mul_left _ _ (by positivity)]

theorem onLimit (A : Patch) (n k : ℕ) (s η : ℝ) (u : CubicSite → ℂ) :
    Tendsto (onSky A n k s η u) (𝓝[>] 0)
      (𝓝 (raw A (diagonal (n+1)) (diagonal n) (k+1) s 0 -
        raw A (diagonal (n+1)) (diagonal n) k s 0)) := by
  unfold onSky
  simp only [currentStep,sub_div]
  exact (edgeLimit A s η u _ _ _).sub (edgeLimit A s η u _ _ _)

end LeanNewton.Collective
end
