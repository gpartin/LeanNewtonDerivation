import Companion.BatchSpeed
import Companion.BatchSitesNext
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Mask encoding is injective only inside the checked box. A neighbor just
outside the box cannot be a member of one of the verified shells. -/
theorem outside_box (k : ℕ) (ps : List P) (p : P) (d : shell k = ps)
    (h : ps.all fits = true) (e : fits p = false) : onBand k p (.away 0) empty := by
  have t : p ∉ shell k := by
    rw [d]
    intro g
    have v := List.all_eq_true.mp h _ g
    simp [e] at v
  intro q _
  simp only [surface,raw,restrictJ,ite_eq_right t]
  rfl

theorem out5 (p : P) (e : fits p = false) : onBand 5 p (.away 0) empty :=
  outside_box 5 _ p domain5 rfl e

def getBand (t : MapP (Rec B)) (k m : ℕ) (p : P) : Rec B :=
  if fits p then rowB t k m p else
    ⟨empty,.away 0,mkApp2 (mkConst (tag "rim" k)) (encP p) (flag false)⟩

abbrev Intern := Std.HashMap Expr Expr
def intern (r : ℕ) (t lhs rhs pf : Expr) : StateT Intern CoreM Expr := do
  let key := mkApp3 (mkConst ``Eq [1]) t lhs rhs
  if let some pr := (← get)[key]? then return pr
  let n := tag ("arith" ++ toString r ++ "_") (← get).size
  let v ← storeProof n key pf
  modify fun s => s.insert key v
  return v

def shareStep (r : ℕ) (a : Rec M) : StateT Intern CoreM (Rec M) := do
  let es := a.pf.getAppArgs
  let f := mkApp2 (mkConst ``sum) es[8]! es[9]!
  let g := mkApp3 (mkConst ``tick) es[6]! es[7]! es[10]!
  let b ← intern r (mkConst ``B) f es[10]! es[19]!
  let c ← intern r (mkConst ``M) g es[11]! es[20]!
  return {a with pf := mkAppN a.pf.getAppFn ((es.set! 19 b).set! 20 c)}

def extendGrid (R : ℕ) : StateT Intern CoreM Unit := do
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
      let atP := getBand t k m
      for p in ps do
        let name := refName "cell" (k+2) p
        if (← getEnv).contains name then
          zs := zs.insert p (← cachedRec decodeM name)
          continue
        let x ← fetch xs p
        let y ← fetch ys p
        let b := atP p
        let ns := ds.map fun i => (i,atP (shift p i))
        let u := ns.foldl (fun a z => a ||| mask z.2.s) (mask x.s ||| mask y.s ||| mask b.s)
        let z ← shareStep R <| quickStep k p (.away u) x y b ns
        let proof ← storeProof (refName "cell" (k+2) p)
          (mkApp4 (mkConst ``stateAt) (nk (k+2)) (encP p) (ek z.s) (encM z.v)) z.pf
        zs := zs.insert p {z with pf := proof}
      xs := ys
      ys := zs
      IO.println s!"state {k+2} checked, {ps.length} cells, {(← get).size} arithmetic terms"


elab "extend_grid " r:num : command => Elab.Command.liftCoreM do
  let _ ← (extendGrid r.getNat).run {}
  pure ()

theorem rim0 (p : P) (e : fits p = false) : onBand 0 p (.away 0) empty :=
  outside_box 0 _ p domain0 rfl e
theorem rim1 (p : P) (e : fits p = false) : onBand 1 p (.away 0) empty :=
  outside_box 1 _ p domain1 rfl e
theorem rim2 (p : P) (e : fits p = false) : onBand 2 p (.away 0) empty :=
  outside_box 2 _ p domain2 rfl e
theorem rim3 (p : P) (e : fits p = false) : onBand 3 p (.away 0) empty :=
  outside_box 3 _ p domain3 rfl e
theorem rim4 (p : P) (e : fits p = false) : onBand 4 p (.away 0) empty :=
  outside_box 4 _ p domain4 rfl e
theorem rim5 (p : P) (e : fits p = false) : onBand 5 p (.away 0) empty :=
  outside_box 5 _ p domain5 rfl e
theorem rim6 (p : P) (e : fits p = false) : onBand 6 p (.away 0) empty :=
  outside_box 6 _ p domain6 rfl e

/-- The outermost flux also looks one step beyond the checked mask.
Use a proof of nonmembership for those neighbors as in the spring. -/
def rimFlux (k : ℕ) : CoreM Unit := do
  let ps := shell k
  let m := (packSites ps).1
  let mut bs : MapP (Rec B) := {}
  for p in ps do
    bs := bs.insert p (← cachedRec decodeB (refName "surface" k p))
  for p in ps do
    let v := fluxProof k (getBand bs k m) p
    let t := mkApp3 (mkConst ``Eq [1]) (mkConst ``C)
      (mkApp2 (mkConst ``pushR) (nk k) (encP p)) (enc v.v)
    let _ ← storeProof (refName "flow" k p) t v.pf

elab "cache_rim " k:num : command => Elab.Command.liftCoreM (rimFlux k.getNat)
