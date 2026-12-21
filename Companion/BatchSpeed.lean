import Companion.BatchRows
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Make accumulation explicit. This allows equal partial sums in
different rows to share the kernel's arithmetic reductions. -/
theorem addTail (x y : B) (w : ℤ) (bs : List (ℤ × B)) (r z : B)
    (u : sum x bs = r) (v : x.combine y w r = z) :
    sum x ((w,y)::bs) = z := by rw [← v,← u]; rfl
def quickStep (k : ℕ) (p : P) (s : Key) (x y : Rec M) (b : Rec B)
    (ys : List (C19Neighbor × Rec B)) : Rec M := Id.run do
  let mut bs := nilE prodB
  let mut is : List C19Neighbor := []
  let mut pf := mkApp3 (mkConst ``nNil) (nk k) (encP p) (ek s)
  let mut l := empty
  let mut acc := rb empty
  for (i,v) in ys.reverse do
    let w := wt i
    pf := mkAppN (mkConst ``nCons) #[nk k,encP p,ek s,toExpr i,toExpr is,ek v.s,
      encB v.v,bs,encI w,v.pf,flag true,re (mkConst ``Int) (encI w),pf]
    let z := b.v.combine v.v w l
    acc := mkAppN (mkConst ``addTail) #[encB b.v,encB v.v,encI w,bs,encB l,encB z,acc,rb z]
    l := z
    bs := bsCons w v.v bs
    is := i::is
  let z := tick x.v y.v l
  return ⟨z,s,mkAppN (mkConst ``cell_step) #[nk k,encP p,ek s,ek x.s,ek y.s,ek b.s,
    encM x.v,encM y.v,encB b.v,bs,encB l,encM z,x.pf,y.pf,b.pf,
    flag true,flag true,flag true,pf,acc,rm z]⟩

def quickTerm (gs : Array Grid) (q : P) : CoreM Expr := do
  let some last := gs.back? | throwError "empty grid"
  let mut xs : MapP (Rec M) := {}
  let mut ys : MapP (Rec M) := {}
  for p in last.ps do
    let s := if (cold p).testBit (slot q) then Key.one q else .away (cold p)
    xs := xs.insert p (seedRec 0 p s)
    ys := ys.insert p (seedRec 1 p s)
  let mut a := lit 0
  let mut pf := rc a
  for g in gs do
    let k := g.k
    let mut t := g.bands
    for (p,b) in g.bands do
      if isHit q b.s then
        let v := bandRec k g.m p (← fetch ys p)
        t := t.insert p v
    let u ← integrate g q t
    if k = 0 then
      a := u.v.neg
      pf := mkAppN (mkConst ``net_begin) #[encP q,enc u.v,enc a,u.pf,rc a]
    else
      let z := a.add u.v
      pf := mkAppN (mkConst ``net_add) #[nk (k-1),encP q,enc a,enc u.v,enc z,pf,u.pf,rc z]
      a := z
    if k < last.k then
      let mut zs := g.cells
      let get := rowB t k g.m
      for (p,v) in g.cells do
        if isHit q v.s then
          let ns := ds.map fun i => (i,get (shift p i))
          let z := quickStep k p (.one q) (← fetch xs p) (← fetch ys p) (get p) ns
          zs := zs.insert p z
      xs := ys
      ys := zs
  return mkAppN (mkConst ``row_done) #[nk last.k,encP q,enc a,pf,flag true]

def quickRows (k : ℕ) (gs : Array Grid) (qs : List P) : CoreM Expr := do
  let mut pf := mkApp (mkConst ``no_rows) (nk k)
  let mut ps := nilE pointTy
  for p in qs.reverse do
    pf := mkAppN (mkConst ``next_row) #[nk k,encP p,ps,← quickTerm gs p,pf]
    ps := consE pointTy (encP p) ps
  return pf


elab "replay_slice " r:num i:num n:num : tactic => withMainContext do
  let gs ← loadGrids r.getNat
  (← getMainGoal).assign (← quickRows r.getNat gs (((columns r.getNat).drop i.getNat).take n.getNat))
  replaceMainGoal []
