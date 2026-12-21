import Companion.BatchRules
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/- The generator supplies explicit proof terms. Each expression sent to addDecl
is checked in the kernel. No trust in the key arithmetic or the caches. -/
structure Rec (α : Type) where
  v : α
  s : Key
  pf : Expr
def nk := mkRawNatLit
def ek : Key → Expr
  | .one p => mkApp (mkConst ``Key.one) (encP p)
  | .away m => mkApp (mkConst ``Key.away) (nk m)
def mask : Key → ℕ
  | .one q => bit q
  | .away m => m
def prodB := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Int) (mkConst ``B)
def bsCons (w : ℤ) (b : B) (bs : Expr) := consE prodB
  (mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``Int) (mkConst ``B) (encI w) (encB b)) bs
def tag (s : String) (k : ℕ) :=
  Name.str `LeanNewton.Weak.Drift.Certificate.Cert.Finite (s ++ toString k)
def refName (t : String) (k : ℕ) (p : P) := tag (t ++ toString k ++ "_") (slot p)
def storeProof (name : Name) (ty pf : Expr) : CoreM Expr := do
  if !(← getEnv).contains name then
    addDecl (.thmDecl { name := name, levelParams := [], type := ty, value := pf })
  return mkConst name

def seedRec (k : ℕ) (p : P) (s : Key) : Rec M :=
  let v := snap (pick s) (layers k p)
  ⟨v,s,mkAppN (mkConst ``seed_pf) #[nk k,encP p,ek s,encM v,flag true,flag true,rm v]⟩

def bandRec (k m : ℕ) (p : P) (x : Rec M) : Rec B :=
  let v := see (pick x.s) (clockI (powerI (k+2)) p)
  let b := band x.v v
  ⟨b,x.s,mkAppN (mkConst ``band_pf) #[nk k,nk m,encP p,ek x.s,encM x.v,encV v,encB b,
    mkConst (tag "grid" k),flag true,flag true,flag true,x.pf,rv v,rb b]⟩
def outsideRec (k m : ℕ) (p : P) : Rec B :=
  ⟨empty,.away 0,mkAppN (mkConst ``band_zero) #[nk k,nk m,encP p,
      mkConst (tag "grid" k),flag true,flag false]⟩

def stepRec (k : ℕ) (p : P) (s : Key) (x y : Rec M) (b : Rec B)
    (ys : List (C19Neighbor × Rec B)) : Rec M := Id.run do
  let mut bs := nilE prodB
  let mut is : List C19Neighbor := []
  let mut pf := mkApp3 (mkConst ``nNil) (nk k) (encP p) (ek s)
  for (i,v) in ys.reverse do
    let w := wt i
    pf := mkAppN (mkConst ``nCons) #[nk k,encP p,ek s,toExpr i,toExpr is,ek v.s,
      encB v.v,bs,encI w,v.pf,flag true,re (mkConst ``Int) (encI w),pf]
    bs := bsCons w v.v bs
    is := i::is
  let l := sum b.v (ys.map fun (i,v) => (wt i,v.v))
  let z := tick x.v y.v l
  return ⟨z,s,mkAppN (mkConst ``cell_step) #[nk k,encP p,ek s,ek x.s,ek y.s,ek b.s,
    encM x.v,encM y.v,encB b.v,bs,encB l,encM z,x.pf,y.pf,b.pf,
    flag true,flag true,flag true,pf,rb l,rm z]⟩

abbrev MapP (α : Type) := Std.HashMap P α
def fetch {α : Type} (t : MapP α) (p : P) : CoreM α := do
  if let some v := t[p]? then return v
  throwError "missing site {toExpr p}"
def rowB (t : MapP (Rec B)) (k m : ℕ) (p : P) :=
  t[p]?.getD (outsideRec k m p)

def buildDefault (R : ℕ) : CoreM Unit := do
  let ps := shell R
  let mut xs : MapP (Rec M) := {}
  let mut ys : MapP (Rec M) := {}
  for p in ps do
    xs := xs.insert p (seedRec 0 p (.away (cold p)))
    ys := ys.insert p (seedRec 1 p (.away (cold p)))
  for k in [:R+1] do
    let ls := shell k
    let m := (packSites ls).1
    let mut t : MapP (Rec B) := {}
    for p in ls do
      let v := bandRec k m p (← fetch ys p)
      let proof ← storeProof (refName "surface" k p)
        (mkApp4 (mkConst ``onBand) (nk k) (encP p) (ek v.s) (encB v.v)) v.pf
      t := t.insert p { v with pf := proof }
    IO.println s!"band {k} checked, {ls.length} cells"
    if k < R then
      let mut zs : MapP (Rec M) := {}
      let atP := rowB t k m
      for p in ps do
        let x ← fetch xs p
        let y ← fetch ys p
        let b := atP p
        let ns := ds.map fun i => (i,atP (shift p i))
        let u := ns.foldl (fun a z => a ||| mask z.2.s) (mask x.s ||| mask y.s ||| mask b.s)
        let z := stepRec k p (.away u) x y b ns
        let proof ← storeProof (refName "cell" (k+2) p)
          (mkApp4 (mkConst ``stateAt) (nk (k+2)) (encP p) (ek z.s) (encM z.v)) z.pf
        zs := zs.insert p {z with pf := proof}
      xs := ys
      ys := zs
      IO.println s!"state {k+2} checked, {ps.length} cells"

elab "common_grid " r:num : command => Elab.Command.liftCoreM (buildDefault r.getNat)
