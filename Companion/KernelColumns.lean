import Companion.KernelReplay
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite

def dot (q : P) (l : List (P × C)) :=
  tally (l.map fun t => ((second t.1).area.s q).conj.mul t.2)

theorem link (q : P) : coeff q = dot q (pairs radiusTwo) := by
  simp only [coeff,dot,pairs,List.map_map,Function.comp_def]
  apply congrArg tally
  apply List.map_congr_left
  intro p hp
  have mem : p ∈ shell 2 := hp
  simp only [result,restrictJ,ite_eq_left mem]

theorem dot_cons (q p : P) (w : C) (l : List (P × C)) (v : V) (b z : C)
    (h : see q (second p).area = v) (hb : dot q l = b)
    (hz : (v.y.conj.mul w).add b = z) :
    dot q ((p,w)::l) = z := by
  have k : (second p).area.s q = v.y := congrArg V.y h
  rw [← hz,← hb,← k]
  rfl

def weights : List (P × C) :=
  let a := areaProofs origin
  radiusTwo.reverse.map fun p => (p,(pushProof a p).v)
def columnProof (q : P) : W C := Id.run do
  let a := areaProofs q

  let mut r := lit 0
  let mut pf := rc r
  let mut l := nilE cellTy
  for (p,w) in weights do
    let v := a.read p
    let z := (v.v.y.conj.mul w).add r
    pf := mkAppN (mkConst ``dot_cons) #[encP q,encP p,enc w,l,encV v.v,enc r,enc z,
      v.pf,pf,rc z]
    r := z
    l := consE cellTy (pairE p w) l
  return ⟨r,pf⟩


def verdict (xs : List (P × C)) (e : Entry) : Bool :=
  decide (e.lo4 ≤ (dot (coords e) xs).im.l)
def rowsOK (xs : List (P × C)) (l : List Entry) := l.all (verdict xs) = true

theorem accept (xs : List (P × C)) (e : Entry) (c : C) (es : List Entry)
    (h : dot (coords e) xs = c) (ok : decide (e.lo4 ≤ c.im.l) = true)
    (tail : rowsOK xs es) : rowsOK xs (e::es) := by
  have u : verdict xs e = true := by unfold verdict; rw [h,ok]
  unfold rowsOK at *
  rw [List.all_cons,u,tail]
  rfl

theorem last (xs : List (P × C)) : rowsOK xs [] := by rfl
def encEntry (e : Entry) := mkAppN (mkConst ``Entry.mk)
  (#[e.x,e.y,e.z,e.lo2,e.hi2,e.lo3,e.hi3,e.lo4,e.hi4].map encI)
def proofBatch (xs : Expr) (i j : ℕ) : Expr := Id.run do
  let mut pf := mkApp (mkConst ``last) xs
  let mut z := nilE (mkConst ``Entry)
  for e in ((bounds.drop i).take j).reverse do
    let r := columnProof (coords e)
    pf := mkAppN (mkConst ``accept) #[xs,encEntry e,enc r.v,z,r.pf,flag true,pf]
    z := consE (mkConst ``Entry) (encEntry e) z
  return pf

elab "fourth_rows " i:num j:num : tactic => withMainContext do
  let xs := (← getMainTarget).getAppArgs[0]!
  (← getMainGoal).assign (proofBatch xs i.getNat j.getNat)
  replaceMainGoal []

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
