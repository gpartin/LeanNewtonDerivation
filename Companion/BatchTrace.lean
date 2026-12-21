import Companion.BatchMirror
import Companion.BatchJoin

open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- One theorem covers an entire block for all columns outside its union mask. -/
def quiet (k : ℕ) (ps : List P) (m : ℕ) : Prop :=
  ∀ q, m.testBit (slot q) = false → ∀ tail,
    contraction k q (ps ++ tail) = contraction k q tail

theorem quiet_nil (k : ℕ) : quiet k [] 0 := fun _ _ _ => rfl

theorem quiet_cons (k : ℕ) (p : P) (ps : List P) (m n r : ℕ) (b : B)
    (h : onBand k p (.away m) b) (z : b.w.y = lit 0) (u : quiet k ps n)
    (e : m ||| n = r) : quiet k (p::ps) r := by
  intro q a tail
  rw [← e,Nat.testBit_or,Bool.or_eq_false_iff] at a
  exact dot_skip k q p (ps ++ tail) m b _ h (by simp [subKey,a.1]) z (u q a.2 tail)

theorem skip_group (k : ℕ) (q : P) (ps tail : List P) (m : ℕ) (a : C)
    (h : quiet k ps m) (e : m.testBit (slot q) = false)
    (g : contraction k q tail = a) : contraction k q (ps ++ tail) = a :=
  (h q e tail).trans g

def quietName (k i : ℕ) := tag ("quiet" ++ toString k ++ "_") i
def groups (g : Grid) := (List.range ((g.ps.length+23)/24)).map fun i => (g.ps.drop (24*i)).take 24

def cacheQuiet (k : ℕ) : CoreM Unit := do
  let gs ← loadGrids k
  for g in gs do
    let mut i := 0
    for ps in groups g do
      let mut m := 0
      let mut pf := mkApp (mkConst ``quiet_nil) (nk g.k)
      let mut vs := nilE pointTy
      for p in ps.reverse do
        let v ← fetch g.bands p
        let u := mask v.s
        let r := u ||| m
        pf := mkAppN (mkConst ``quiet_cons) #[nk g.k,encP p,vs,nk u,nk m,nk r,encB v.v,
          v.pf,rc (lit 0),pf,re (mkConst ``Nat) (nk r)]
        vs := consE pointTy (encP p) vs
        m := r
      let _ ← storeProof (quietName g.k i) (mkApp3 (mkConst ``quiet) (nk g.k) vs (nk m)) pf
      i := i+1

elab "cache_quiet " k:num : command => Elab.Command.liftCoreM (cacheQuiet k.getNat)

theorem dot_no_push (k : ℕ) (q p : P) (ps : List P) (a : C)
    (h : pushR k p = lit 0) (g : contraction k q ps = a) :
    contraction k q (p::ps) = a := by
  change (((fieldR k p).s q).conj.mul (pushR k p)).add (contraction k q ps) = a
  rw [h,g]
  generalize ((fieldR k p).s q) = w
  rcases w with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp [lit,realC,num,C.add,C.conj,C.mul,R.mul,R.neg,R.add]

def nullFlow (v : C) : Bool :=
  v.r.l == 0 && v.r.h == 0 && v.im.l == 0 && v.im.h == 0

def sparseDot (g : Grid) (q : P) (t : MapP (Rec B)) : CoreM (W C) := do
  let mut a := lit 0
  let mut pf := rc a
  let mut ps := nilE pointTy
  let k := g.k
  for (xs,i) in (groups g).zipIdx.reverse do
    let n := quietName k i
    let ty := (← getConstInfo n).type
    let some m := ty.appArg!.rawNatLit? | throwError "invalid group"
    if !m.testBit (slot q) then
      pf := mkAppN (mkConst ``skip_group) #[nk k,encP q,ty.appFn!.appArg!,ps,nk m,enc a,
        mkConst n,flag false,pf]
      for p in xs.reverse do
        ps := consE pointTy (encP p) ps
    else
      for p in xs.reverse do
        let v ← fetch t p
        if nullFlow (← fetch g.flows p).v && isHit q v.s then
          pf := mkAppN (mkConst ``dot_no_push) #[nk k,encP q,encP p,ps,enc a,
            (← fetch g.flows p).pf,pf]
          ps := consE pointTy (encP p) ps
          continue
        match v.s with
        | .away mask0 =>
          pf := mkAppN (mkConst ``dot_skip) #[nk k,encP q,encP p,ps,nk mask0,encB v.v,enc a,
            v.pf,flag true,rc (lit 0),pf]
        | .one _ =>
          let w ← fetch g.flows p
          let z := (v.v.w.y.conj.mul w.v).add a
          pf := mkAppN (mkConst ``dot_step) #[nk k,encP q,encP p,ps,ek v.s,encB v.v,
            enc w.v,enc a,enc z,v.pf,flag true,w.pf,pf,rc z]
          a := z
        ps := consE pointTy (encP p) ps
  return ⟨a,mkAppN (mkConst ``dot_end) #[nk k,encP q,ps,enc a,mkConst (tag "domain" k),pf]⟩

/-- Backward slice. Start at the measured contractions, trace both prior
states and all 18 neighbors of each needed cell. A wrong omission still
has to pass the original cell_step and dot theorems in the kernel. -/
def needed (gs : Array Grid) (q : P) : CoreM (Array (Std.HashSet P)) := do
  let mut needs : Array (Std.HashSet P) := Array.replicate (gs.size+1) {}
  for g in gs.reverse do
    let k := g.k
    let mut here := needs[k+1]!
    let mut prev := needs[k]!
    for (p,b) in g.bands do
      if isHit q b.s && !nullFlow (← fetch g.flows p).v then here := here.insert p
    if k+2 < needs.size then
      for p in needs[k+2]! do
        let v ← fetch g.cells p
        if !isHit q v.s then continue
        here := here.insert p
        prev := prev.insert p
        for d in ds do
          let r := shift p d
          if let some b := g.bands[r]? then
            if isHit q b.s then here := here.insert r
    needs := (needs.set! (k+1) here).set! k prev
  return needs

def tracedTerm (gs : Array Grid) (q : P) : CoreM Expr := do
  let some last := gs.back? | throwError "empty grid"
  let wants ← needed gs q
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
      if isHit q b.s && wants[k+1]!.contains p then
        let v := bandRec k g.m p (← fetch ys p)
        t := t.insert p v
    let u ← sparseDot g q t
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
      for p in wants[k+2]! do
        let v ← fetch g.cells p
        if isHit q v.s then
          let ns := ds.map fun i => (i,get (shift p i))
          let z := quickStep k p (.one q) (← fetch xs p) (← fetch ys p) (get p) ns
          zs := zs.insert p z
      xs := ys
      ys ← splitCells last.k (k+2) q zs
  return mkAppN (mkConst ``row_done) #[nk last.k,encP q,enc a,pf,flag true]



def passedName (k : ℕ) (p : P) := tag ("passed" ++ toString k ++ "_") (slot p)

/-- Import only direct proofs. An incorrect lookup fails when next_row checks
the point argument. The origin retains its strictly positive lower bound. -/
def reflectedProof (k : ℕ) (q : P) : CoreM (Option Expr) := do
  let env ← getEnv
  for bs in [[],[true],[false],[true,false]] do
    let mut p := bs.foldl (fun z b => mirror b z) q
    let n := passedName k p
    if env.contains n then
      let mut h := mkConst n
      for b in bs.reverse do
        h := mkAppN (mkConst ``pass_mirror) #[nk k,encP p,toExpr b,h]
        p := mirror b p
      return some h
  return none

def tracePart (k i count : ℕ) : CoreM Unit := do
  let qs := columns k
  if count == 0 || i+count > qs.length then throwError "invalid interval"
  let mut grids := none
  let mut direct := 0
  let mut vs := nilE pointTy
  let mut proof := mkApp (mkConst ``no_rows) (nk k)
  for q in ((qs.drop i).take count).reverse do
    let mut opt ← reflectedProof k q
    if opt.isNone then
      let gs ← match grids with
        | some gs => pure gs
        | none => loadGrids k
      grids := some gs
      direct := direct+1
      let pf ← tracedTerm gs q
      let v ← storeProof (passedName k q) (mkApp2 (mkConst ``passes) (nk k) (encP q)) pf
      opt := some v
    let some h := opt | throwError "missing proof"
    proof := mkAppN (mkConst ``next_row) #[nk k,encP q,vs,h,proof]
    vs := consE pointTy (encP q) vs
  let _ ← storeProof (blockName k i) (mkApp2 (mkConst ``covers) (nk k) vs) proof
  IO.println s!"checked radius {k}, range [{i},{i+count}), direct {direct}, mirrored {count-direct}"

elab "trace_slice " k:num i:num n:num : command =>
  Elab.Command.liftCoreM (tracePart k.getNat i.getNat n.getNat)

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
