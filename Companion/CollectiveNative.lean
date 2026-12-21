import Companion.CollectiveLink
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LeanNewton.After
open private SmoothRows next_cont from Companion.WeakHistory
open private continuous_w continuous_pair from Companion.WeakFlow

/-- Two initial layers of transverse matter. No prescription after release. -/
def initial (A : Patch) (s : ℝ) (k : ℕ) : Q :=
  ⟨fun i => ![if i ∈ A then tuned i s ^ k else 0,0,(history s k).psi i 2],
   (history s k).chi⟩

def state (A : Patch) (s z : ℝ) : ℕ → Q
  | 0 => initial A s 0
  | 1 => initial A s 1
  | k+2 => rows z (state A s z k) (state A s z (k+1))

def native (A : Patch) (s a : ℝ) :=
  evolve (1/19) (shrink a (initial A s 0)) (shrink a (initial A s 1))

theorem liftState (A : Patch) (s a : ℝ) (k : ℕ) :
    native A s a k = shrink a (state A s (a^2) k) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k u v =>
    rw [forced (show Stage1.FreelyEvolves (1/19) (native A s a) from free _ _ _) k,
        u,v,advance_cut,state]

theorem baseline (A : Patch) {s : ℝ} (h : Bath (history s)) (k : ℕ) :
    native A s 0 k = history s k := by
  have z (m : ℕ) : shrink 0 (initial A s m) = history s m := by
    have eq {x y : Q} (p : x.psi = y.psi) (c : x.chi = y.chi) : x=y := by
      cases x; cases y; congr
    apply eq <;> funext i j <;> obtain ⟨u,v,p,q⟩ := h.axis m i <;>
      fin_cases j <;> simp [shrink,cut,initial,u,v,p,q]
  induction k using Nat.twoStepInduction with
  | zero => exact z 0
  | one => exact z 1
  | more k u v =>
    rw [forced (show Stage1.FreelyEvolves (1/19) (native A s 0) from free _ _ _) k,u,v,
      ← forced (show Stage1.FreelyEvolves (1/19) (history s) from h.free) k]

theorem longitudinal (A : Patch) {s : ℝ} (h : Bath (history s)) (k : ℕ) (i : CubicSite) :
    (state A s 0 k).psi i 2 = axialP k i s ∧ (state A s 0 k).chi i 2 = axialC k i s := by
  have e := baseline A h k
  rw [liftState,show (0:ℝ)^2 = 0 by norm_num] at e
  have u := congrArg (fun q : Q => q.psi i 2) e
  have v := congrArg (fun q : Q => q.chi i 2) e
  exact ⟨u,v.trans (clockMatch k i s)⟩

def raw (A : Patch) (i j : CubicSite) (k : ℕ) (s z : ℝ) :=
  bilinear z (W (state A s z k) i) (W (state A s z k) j) / S

theorem normalized {A : Patch} (i j : CubicSite) (k : ℕ) (s : ℝ) :
    Tendsto (fun a : ℝ => flow (native A s a k) i j / (a^2*S)) (𝓝[>] 0)
      (𝓝 (raw A i j k s 0)) := by
  have sm (m : ℕ) : SmoothRows (fun z => state A s z m) := by
    induction m using Nat.twoStepInduction with
    | zero => exact fun _ _ => ⟨continuous_const,continuous_const⟩
    | one => exact fun _ _ => ⟨continuous_const,continuous_const⟩
    | more m u v => exact next_cont u v
  have c (l) := continuous_w (fun z => state A s z k) l (sm k l)
  have t : Continuous (fun a : ℝ => raw A i j k s (a^2)) :=
    ((continuous_pair _ _ (c i) (c j)).div_const S).comp (continuous_id.pow 2)
  have h := (t.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  rw [show (0:ℝ)^2 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have pos : 0 < a := ha
  rw [liftState,split_flow,mul_div_mul_left _ _ (by positivity)]
  rfl

/-- Both linearized rows, with zero incoming errors on the plateau. -/
def E : ResponseField := fun k => (extendPair 0 0 k).1
def V : ResponseField := fun k => (extendPair 0 0 k).2

theorem matched (A : Patch) : Tangent E V A := by
  constructor
  · intro i _ _
    exact ⟨silentZero,silentZero,silentZero,silentZero⟩
  · intro k i _ s
    unfold E V; rw [extendPair]; rfl
  · intro k i _ s
    unfold E V; rw [extendPair]; rfl

def Matches (A : Patch) (s : ℝ) (k : ℕ) (i : CubicSite) : Prop :=
  let x := state A s 0 k
  x.psi i 0 = tuned i s ^ k + E k i s ∧ x.chi i 0 = V k i s ∧
  x.psi i 1 = 0 ∧ x.chi i 1 = 0

theorem wedgeMatch {A : Patch} {s : ℝ} (h : Bath (history s)) {k : ℕ} {i : CubicSite}
    (u : Matches A s k i) :
    W (state A s 0 k) i 1 = sheet k s i + correction E V k i s ∧
    W (state A s 0 k) i 2 = 0 := by
  obtain ⟨p,c⟩ := longitudinal A h k i
  obtain ⟨r,t,x,y⟩ := u
  simp [W,wedge,r,t,x,y,p,c,LightDeflection.Matter.correction,sheet,axialC]
  ring

end LeanNewton.Collective
end
