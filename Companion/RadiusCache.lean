import Companion.RadiusSum
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

/-- Materialize pure functions on the finite domain where they will be
reused. A miss retains the original calculation. -/
def insertAll {α : Type} (f : P → α) : List P → Std.HashMap P α
  | [] => ∅
  | p::ps => (insertAll f ps).insert p (f p)

@[noinline] def memo {α : Type} (ps : List P) (f : P → α) : P → α :=
  let data := insertAll f ps
  fun p => match data[p]? with
  | some v => v
  | none => f p

theorem memo_eq {α : Type} (ps : List P) (f : P → α) : memo ps f = f := by
  funext p
  unfold memo
  induction ps with
  | nil => simp [insertAll]
  | cons q qs ih =>
    rw [insertAll,Std.HashMap.getElem?_insert]
    by_cases e : q = p
    · subst q; simp
    simpa [e] using ih

def columns (R : ℕ) := (shell R).filter fun p => decide (p.2.1 ≤ p.2.2)


/-- Keep the memo table in a structure. This forces the interpreter to
construct it once, before the function receives individual coordinates. -/
structure Book (α : Type) where
  items : Std.HashMap P α
  fallback : P → α

@[noinline] def makeBook {α : Type} (ps : List P) (f : P → α) : Book α :=
  ⟨insertAll f ps,f⟩

def Book.get {α : Type} (book : Book α) (p : P) :=
  match book.items[p]? with
  | some v => v
  | none => book.fallback p

theorem book_eq {α : Type} (ps : List P) (f : P → α) :
    (makeBook ps f).get = f := memo_eq ps f

def saveJ (qs : List P) (j : J) : J :=
  let b := makeBook qs j.s
  ⟨j.v,b.get⟩

def savePack (qs : List P) (x : Pack) : Pack :=
  ⟨saveJ qs x.p,saveJ qs x.c,saveJ qs x.u,saveJ qs x.v⟩

def stage (D qs : List P) : ℕ → Book Pack
  | 0 => makeBook [] start
  | 1 => makeBook [] marked
  | k+2 =>
    let x := stage D qs k
    let y := stage D qs (k+1)
    makeBook D (fun p => savePack qs (step k (powerI (k+2)) x.get y.get p))

theorem stage_eq (D qs : List P) (j : ℕ) : (stage D qs j).get = layers j := by
  have u (x : J) : saveJ qs x = x := by simp [saveJ,book_eq]
  have v (x : Pack) : savePack qs x = x := by simp [savePack,u]
  induction j using Nat.twoStepInduction with
  | zero => exact book_eq _ _
  | one => exact book_eq _ _
  | more k hx hy => simp only [stage,layers,hx,hy,book_eq,v]

def pieces (qs : List P) (k : ℕ) :=
  let D := shell k
  let x := stage D qs (k+1)
  let y := makeBook D (restrictJ k fun p => saveJ qs (x.get p).area)
  D.map fun p => (y.get p, tally (List.ofFn fun d =>
    (lit (wt d * jump d)).mul (y.get (shift p d)).v))


theorem pieces_eq (qs : List P) (k : ℕ) (q : P) :
    calculate (pieces qs k) q = coeffR k q := by
  have u (x : J) : saveJ qs x = x := by simp [saveJ,book_eq]
  simp only [calculate,pieces,book_eq,stage_eq,u,List.map_map,Function.comp_def,
    coeffR,fieldR,pushR]

end Drift.Certificate.Cert
end LeanNewton.Weak
end
