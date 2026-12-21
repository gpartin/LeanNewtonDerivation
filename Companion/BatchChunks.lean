import Companion.BatchSlices
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Force a fresh kernel check on a block of at most 24 state equalities.
Project only checked equalities into later proofs. -/
def cellBundle (k : ℕ) (xs : List (P × Rec M)) : Expr × Expr := Id.run do
  let mut ty := mkConst ``True
  let mut pf := mkConst ``True.intro
  for (p,a) in xs.reverse do
    let t := mkApp4 (mkConst ``stateAt) (nk k) (encP p) (ek a.s) (encM a.v)
    pf := mkApp4 (mkConst ``And.intro) t ty a.pf pf
    ty := mkApp2 (mkConst ``And) t ty
  return (ty,pf)

def splitCells (R k : ℕ) (q : P) (zs : MapP (Rec M)) :
    CoreM (MapP (Rec M)) := do
  let mut t := zs
  let entries := zs.toList.filter fun z => match z.2.s with
    | .one _ => true
    | .away _ => false
  if entries.length ≤ 24 then return t
  let mut rest := entries
  for j in [:((entries.length+23)/24)] do
    let batch := rest.take 24
    let (ty,pf) := cellBundle k batch
    let n := tag ("step" ++ toString R ++ "_" ++ toString k ++ "_" ++ toString (slot q) ++ "_") j
    let mut h ← storeProof n ty pf
    let mut ts := ty
    for (p,a) in batch do
      let x := ts.appFn!.appArg!
      let y := ts.appArg!
      t := t.insert p {a with pf := mkApp3 (mkConst ``And.left) x y h}
      h := mkApp3 (mkConst ``And.right) x y h
      ts := y
    rest := rest.drop 24
  return t

/-- The successive masks and bands are the same as in the single-column
proof. Break out the largest terms before checking the final sign. -/
def boundedTerm (gs : Array Grid) (q : P) : CoreM Expr := do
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
      let get := getBand t k g.m
      for (p,v) in g.cells do
        if isHit q v.s then
          let ns := ds.map fun i => (i,get (shift p i))
          let z := quickStep k p (.one q) (← fetch xs p) (← fetch ys p) (get p) ns
          zs := zs.insert p z
      xs := ys
      ys ← splitCells last.k (k+2) q zs
  return mkAppN (mkConst ``row_done) #[nk last.k,encP q,enc a,pf,flag true]


def checkPart (k i count : ℕ) : CoreM Unit := do
  let qs := columns k
  if count == 0 || i+count > qs.length then throwError "invalid interval"
  let gs ← loadGrids k
  for q in (qs.drop i).take count do
    let pf ← boundedTerm gs q
    let ty := mkApp2 (mkConst ``passes) (nk k) (encP q)
    let _ ← storeProof (tag ("passed" ++ toString k ++ "_") (slot q)) ty pf
  let mut vs := nilE pointTy
  let mut proof := mkApp (mkConst ``no_rows) (nk k)
  for q in ((qs.drop i).take count).reverse do
    let h := mkConst (tag ("passed" ++ toString k ++ "_") (slot q))
    proof := mkAppN (mkConst ``next_row) #[nk k,encP q,vs,h,proof]
    vs := consE pointTy (encP q) vs
  let _ ← storeProof (blockName k i) (mkApp2 (mkConst ``covers) (nk k) vs) proof
  IO.println s!"checked radius {k}, range [{i},{i+count})"

elab "bounded_slice " k:num i:num n:num : command =>
  Elab.Command.liftCoreM (checkPart k.getNat i.getNat n.getNat)
