import Companion.SignedTransfer
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

/- Materialize the table separately. A partially applied function can
recompute the table at every lookup in the interpreter. -/
structure Table (α : Type) where
  data : List (P × α)
  original : P → α

@[noinline] def tabulate {α : Type} (l : List P) (f : P → α) : Table α :=
  ⟨l.map (fun p => (p, f p)), f⟩

def Table.read {α : Type} (t : Table α) (p : P) : α :=
  match t.data.lookup p with
  | some x => x
  | none => t.original p

abbrev cached {α : Type} (l : List P) (f : P → α) : P → α := (tabulate l f).read

theorem cached_eq {α : Type} (l : List P) (f : P → α) : cached l f = f := by
  funext p
  dsimp only [cached,Table.read,tabulate]
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : p = i
    · subst i
      simp
    have z : (p == i) = false := by simpa using h
    simpa only [List.map_cons,List.lookup,z] using ih

def shareJ (j : J) : J := ⟨j.v,(tabulate (bounds.map coords) j.s).read⟩
def sharePack (a : Pack) : Pack := ⟨shareJ a.p,shareJ a.c,shareJ a.u,shareJ a.v⟩

def areaTable : Table J :=
  let v := tabulate radiusTwo (fun p => sharePack (first p))
  let b := step 1 ((aI.mul aI).mul aI) marked v.read
  tabulate radiusTwo (restrictJ 2 (fun p => shareJ (b p).area))

def sharedArea : P → J := areaTable.read

def contributions (f : P → J) :=
  radiusTwo.map fun p => (f p, tally (List.ofFn (fun d =>
    (lit (wt d * jump d)).mul (f (shift p d)).v)))

def calculate (xs : List (J × C)) (q : P) :=
  tally (xs.map fun t => (t.1.s q).conj.mul t.2)

def checkAll : Bool :=
  let xs := contributions sharedArea
  bounds.all fun e => decide (e.lo4 ≤ (calculate xs (coords e)).im.l)

theorem shared_eq : sharedArea = result := by
  have read_eq {α : Type} (l : List P) (f : P → α) : (tabulate l f).read = f := cached_eq l f
  have e : shareJ = id := by funext j; simp [shareJ,read_eq]
  have b : sharePack = id := by funext j; simp [sharePack,e]
  simp only [sharedArea,areaTable,read_eq,b,id_eq,e]
  rfl

theorem calculate_eq (q : P) : calculate (contributions sharedArea) q = coeff q := by
  rw [shared_eq]
  simp only [calculate,contributions,List.map_map,Function.comp_def,coeff,push]

attribute [local irreducible] calculate coeff contributions sharedArea
theorem transfer (h : checkAll = true) (n : ℕ) (hn : 3 ≤ n) :
    Encloses n := by
  apply complete _ n hn
  have e : calculate (contributions sharedArea) = coeff := funext calculate_eq
  unfold checkAll at h
  dsimp only at h
  rw [e] at h
  exact h

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
