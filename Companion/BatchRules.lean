import Companion.BatchGeometry
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- A calculation is valid on a singleton or everywhere outside a dependency mask.
Mask collisions can only cause extra work. -/
inductive Key where
  | one (q : P)
  | away (m : ℕ)
def holds : Key → P → Prop
  | .one x, q => x = q
  | .away m, q => m.testBit (slot q) = false
def subKey : Key → Key → Bool
  | .one x, .one y => decide (x = y)
  | .one x, .away m => !(m.testBit (slot x))
  | .away m, .away n => (m ||| n) == m
  | .away _, .one _ => false

theorem below {a b : Key} {q : P} (h : subKey a b = true)
    (e : holds a q) : holds b q := by
  cases a <;> cases b <;> simp only [subKey,holds,decide_eq_true_eq,
    Bool.not_eq_true',beq_iff_eq] at *
  · exact h.symm.trans e
  · exact e ▸ h
  · contradiction
  · have f := congrArg (fun n : ℕ => n.testBit (slot q)) h
    simpa [Nat.testBit_or,e] using f

def cold (p : P) := bit p ||| bit (rf p)
def dummy : P := (100,100,100)
def pick : Key → P
  | .one q => q
  | .away _ => dummy
def localized (s : Key) (p : P) := match s with
  | .one _ => true
  | .away m => subKey (.away m) (.away (cold p)) && subKey (.one dummy) (.away (cold p))
theorem same_tests (s : Key) (p q : P) (l : localized s p = true) (e : holds s q) :
    (q = p ↔ pick s = p) ∧ (q = rf p ↔ pick s = rf p) := by
  cases s with
  | one x => change x = q at e; subst x; exact ⟨Iff.rfl,Iff.rfl⟩
  | away m =>
    have skip (r : P) (h : holds (.away (cold p)) r) : r ≠ p ∧ r ≠ rf p := by
      simp [holds,cold,Nat.testBit_or,bit_eq] at h
      exact ⟨fun t => h.1 (congrArg slot t.symm),fun t => h.2 (congrArg slot t.symm)⟩
    have v := Bool.and_eq_true _ _ |>.mp l
    have x := skip q (below v.1 e)
    have y := skip dummy (below v.2 rfl)
    simp [pick,x.1,x.2,y.1,y.2]

def stateAt (k : ℕ) (p : P) (s : Key) (x : M) :=
  ∀ q, holds s q → snap q (layers k p) = x
def surface (k : ℕ) := raw k (powerI (k+2)) (layers (k+1))
def onBand (k : ℕ) (p : P) (s : Key) (b : B) :=
  ∀ q, holds s q → surface k q p = b

theorem seed_pf (k : ℕ) (p : P) (s : Key) (x : M)
    (h : decide (k ≤ 1) = true) (l : localized s p = true)
    (v : snap (pick s) (layers k p) = x) : stateAt k p s x := by
  intro q e
  obtain ⟨a,b⟩ := same_tests s p q l e
  have r := of_decide_eq_true h
  rw [← v]
  interval_cases k <;> simp only [layers,start,marked,snap,see,atom,baseJ,zJ,a,b]

theorem band_pf (k m : ℕ) (p : P) (s : Key) (x : M) (a : V) (b : B)
    (g : inShell k m) (f : fits p = true) (i : m.testBit (slot p) = true)
    (l : localized s p = true) (u : stateAt (k+1) p s x)
    (w : see (pick s) (clockI (powerI (k+2)) p) = a) (t : band x a = b) :
    onBand k p s b := by
  intro q e
  have h := (g p f).mp i
  obtain ⟨c,d⟩ := same_tests s p q l e
  have y : see q (clockI (powerI (k+2)) p) = a := by
    rw [← w]
    simp only [see,clockI,atom,c,d]
  unfold surface raw restrictJ
  simp only [ite_eq_left h]
  rw [middle_proj,u q e,y,t]

theorem band_zero (k m : ℕ) (p : P)
    (g : inShell k m) (f : fits p = true) (i : m.testBit (slot p) = false) :
    onBand k p (.away 0) empty := by
  have h : p ∉ shell k := fun t => Bool.false_ne_true (i.symm.trans ((g p f).mpr t))
  intro q _
  simp only [surface,raw,restrictJ,ite_eq_right h]
  rfl

def neighbors (k : ℕ) (p : P) (s : Key) (is : List C19Neighbor) (bs : List (ℤ × B)) :=
  ∀ q, holds s q → is.map (fun i => (wt i, surface k q (shift p i))) = bs

theorem nNil (k : ℕ) (p : P) (s : Key) : neighbors k p s [] [] := fun _ _ => rfl
theorem nCons (k : ℕ) (p : P) (s : Key) (i : C19Neighbor) (is : List C19Neighbor)
    (r : Key) (b : B) (bs : List (ℤ × B)) (w : ℤ)
    (h : onBand k (shift p i) r b) (u : subKey s r = true) (v : wt i = w)
    (a : neighbors k p s is bs) : neighbors k p s (i::is) ((w,b)::bs) := by
  intro q e
  rw [List.map_cons,h q (below u e),v,a q e]

theorem cell_step (k : ℕ) (p : P) (s sx sy sb : Key)
    (x y : M) (b : B) (bs : List (ℤ × B)) (l : B) (z : M)
    (hx : stateAt k p sx x) (hy : stateAt (k+1) p sy y)
    (hb : onBand k p sb b)
    (cx : subKey s sx = true) (cy : subKey s sy = true) (cb : subKey s sb = true)
    (a : neighbors k p s (List.ofFn id) bs)
    (hl : sum b bs = l) (hz : tick x y l = z) : stateAt (k+2) p s z := by
  intro q e
  have t := tick_eq k (powerI (k+2)) (layers k) (layers (k+1)) q p
  rw [layers,t,hx q (below cx e),hy q (below cy e)]
  change tick x y (lapB (surface k q) p) = z
  rw [lapB,hb q (below cb e),a q e,hl,hz]
