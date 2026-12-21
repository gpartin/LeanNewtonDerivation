import Companion.BatchDot
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def decodeI (e : Expr) : ℤ :=
  let n := e.appArg!.rawNatLit?.getD 0
  if e.isAppOf ``Int.ofNat then .ofNat n else .negSucc n
def decodeR (e : Expr) : R := ⟨decodeI e.appFn!.appArg!, decodeI e.appArg!⟩
def decodeC (e : Expr) : C := ⟨decodeR e.appFn!.appArg!, decodeR e.appArg!⟩
def decodeV (e : Expr) : V := ⟨decodeC e.appFn!.appArg!, decodeC e.appArg!⟩
def decodeB (e : Expr) : B :=
  ⟨decodeV e.appFn!.appFn!.appArg!,decodeV e.appFn!.appArg!,decodeV e.appArg!⟩
def decodeM (e : Expr) : M :=
  ⟨decodeV e.appFn!.appFn!.appFn!.appArg!,decodeV e.appFn!.appFn!.appArg!,
    decodeV e.appFn!.appArg!,decodeV e.appArg!⟩
def cachedRec {α : Type} (f : Expr → α) (n : Name) : CoreM (Rec α) := do
  let t := (← getConstInfo n).type
  let some m := t.appFn!.appArg!.appArg!.rawNatLit? | throwError "bad mask {n}"
  return ⟨f t.appArg!, .away m, mkConst n⟩

structure Grid where
  k : ℕ
  ps : List P
  m : ℕ
  bands : MapP (Rec B)
  cells : MapP (Rec M)
  flows : MapP (W C)

def fluxProof (k : ℕ) (t : P → Rec B) (p : P) : W C := Id.run do
  let mut a := lit 0
  let mut pf := rc a
  let mut is : List C19Neighbor := []
  for i in ds.reverse do
    let v := t (shift p i)
    let z := ((lit (wt i * jump i)).mul v.v.w.x).add a
    pf := mkAppN (mkConst ``flow_cons) #[nk k,encP p,toExpr i,toExpr is,ek v.s,encB v.v,
      enc a,enc z,v.pf,flag true,pf,rc z]
    a := z
    is := i::is
  return ⟨a,mkApp4 (mkConst ``flow_done) (nk k) (encP p) (enc a) pf⟩

def fluxCache (R : ℕ) : CoreM Unit := do
  for k in [:R+1] do
    let ps := shell k
    let m := (packSites ps).1
    let mut bs : MapP (Rec B) := {}
    for p in ps do
      bs := bs.insert p (← cachedRec decodeB (refName "surface" k p))
    for p in ps do
      let n := refName "flow" k p
      if !(← getEnv).contains n then
        let v := fluxProof k (rowB bs k m) p
        let t := mkApp3 (mkConst ``Eq [1]) (mkConst ``C)
          (mkApp2 (mkConst ``pushR) (nk k) (encP p)) (enc v.v)
        let _ ← storeProof n t v.pf
    IO.println s!"kernel push weights radius {k} ({ps.length} sites)"

def loadGrids (R : ℕ) : CoreM (Array Grid) := do
  let mut gs := #[]
  for k in [:R+1] do
    let ps := shell k
    let m := (packSites ps).1
    let mut bands : MapP (Rec B) := {}
    let mut cells : MapP (Rec M) := {}
    let mut flows : MapP (W C) := {}
    for p in ps do
      bands := bands.insert p (← cachedRec decodeB (refName "surface" k p))
      let n := refName "flow" k p
      flows := flows.insert p ⟨decodeC (← getConstInfo n).type.appArg!,mkConst n⟩
    if k < R then
      for p in shell R do
        cells := cells.insert p (← cachedRec decodeM (refName "cell" (k+2) p))
    gs := gs.push ⟨k,ps,m,bands,cells,flows⟩
  return gs

def isHit (q : P) (s : Key) := (mask s).testBit (slot q)
def integrate (g : Grid) (q : P) (t : MapP (Rec B)) : CoreM (W C) := do
  let mut a := lit 0
  let mut pf := rc a
  let mut ps := nilE pointTy
  let k := g.k
  for p in g.ps.reverse do
    let v ← fetch t p
    match v.s with
    | .away m =>
      pf := mkAppN (mkConst ``dot_skip) #[nk k,encP q,encP p,ps,nk m,encB v.v,enc a,
        v.pf,flag true,rc (lit 0),pf]
    | .one _ =>
      let w ← fetch g.flows p
      let z := (v.v.w.y.conj.mul w.v).add a
      pf := mkAppN (mkConst ``dot_step) #[nk k,encP q,encP p,ps,ek v.s,encB v.v,
        enc w.v,enc a,enc z,v.pf,flag true,w.pf,pf,rc z]
      a := z
    ps := consE pointTy (encP p) ps
  return ⟨a,mkAppN (mkConst ``dot_end) #[nk k,encP q,ps,enc a,mkConst (tag "domain" k),pf]⟩

def columnTerm (gs : Array Grid) (q : P) : CoreM Expr := do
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
          let z := stepRec k p (.one q) (← fetch xs p) (← fetch ys p) (get p) ns
          zs := zs.insert p z
      xs := ys
      ys := zs
  return mkAppN (mkConst ``row_done) #[nk last.k,encP q,enc a,pf,flag true]

def rowsTerm (k : ℕ) (gs : Array Grid) (qs : List P) : CoreM Expr := do
  let mut pf := mkApp (mkConst ``no_rows) (nk k)
  let mut ps := nilE pointTy
  for p in qs.reverse do
    pf := mkAppN (mkConst ``next_row) #[nk k,encP p,ps,← columnTerm gs p,pf]
    ps := consE pointTy (encP p) ps
  return pf

elab "cache_flux " r:num : command => Elab.Command.liftCoreM (fluxCache r.getNat)
elab "batch_points " r:num i:num n:num : term =>
  return toExpr (((columns r.getNat).drop i.getNat).take n.getNat)
elab "batch_replay " r:num i:num n:num : tactic => withMainContext do
  let gs ← loadGrids r.getNat
  (← getMainGoal).assign (← rowsTerm r.getNat gs (((columns r.getNat).drop i.getNat).take n.getNat))
  replaceMainGoal []
