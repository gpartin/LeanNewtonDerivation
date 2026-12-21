import Companion.FiniteJet
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def aux (f : P → B) (p : P) (x : B) (is : List C19Neighbor) : B :=
  sum x (is.map fun i => (wt i,f (shift p i)))
theorem calc_cons (f : P → B) (p : P) (x : B) (i : C19Neighbor)
    (is : List C19Neighbor) (y r z : B)
    (h : f (shift p i) = y) (u : aux f p x is = r) (t : B.combine x y (wt i) r = z) :
    aux f p x (i :: is) = z := by
  rw [← t,← u,← h]
  rfl
theorem done_aux (f : P → B) (p : P) (x r : B) (h : f p = x)
    (t : aux f p x (List.ofFn id) = r) : lapB f p = r := by
  subst x
  exact t
theorem stage_pf (q p : P) (a b : M) (z : B) (m : M)
    (ha : snap q (start p) = a) (hb : snap q (marked p) = b)
    (hz : lapB (raw0 q) p = z) (hm : tick a b z = m) : stage q p = m := by
  rw [first_eq,ha,hb,hz,hm]
theorem middle_pf (q p : P) (m : M) (a : V) (z : B)
    (h : decide (p ∈ shell 1) = true) (hm : stage q p = m)
    (ha : axial q p = a) (hz : band m a = z) : raw1 q p = z := by
  rw [middle_eq _ _ (of_decide_eq_true h),hm,ha,hz]
theorem out_pf (q p : P) (h : decide (p ∈ shell 1) = false) :
    raw1 q p = empty := outside_eq _ _ (of_decide_eq_false h)
theorem end_pf (q p : P) (a m : M) (z : B) (v : V)
    (ha : snap q (marked p) = a)
    (hm : stage q p = m) (hz : lapB (raw1 q) p = z)
    (hv : finish (tick a m z) = v) : see q (second p).area = v := by
  rw [finish_proj]
  have ht : snap q (second p) = tick (snap q (marked p)) (stage q p) (lapB (raw1 q) p) :=
    tick_eq 1 ((aI.mul aI).mul aI) marked first q p
  rw [ht,ha,hm,hz,hv]

def encI (a : Int) : Expr := match a with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def encR (a : R) : Expr := mkApp2 (mkConst ``R.mk) (encI a.l) (encI a.h)
def enc (a : C) : Expr := mkApp2 (mkConst ``C.mk) (encR a.r) (encR a.im)

def encP (p : P) : Expr := toExpr p
def encV (a : V) := mkApp2 (mkConst ``V.mk) (enc a.x) (enc a.y)
def encM (a : M) := mkApp4 (mkConst ``M.mk) (encV a.p) (encV a.c) (encV a.u) (encV a.v)
def encB (a : B) := mkApp3 (mkConst ``B.mk) (encV a.w) (encV a.l) (encV a.d)
def re (t v : Expr) := mkApp2 (mkConst ``Eq.refl [1]) t v
def rb (v : B) := re (mkConst ``B) (encB v)
def rm (v : M) := re (mkConst ``M) (encM v)
def rv (v : V) := re (mkConst ``V) (encV v)
def flag (b : Bool) := re (mkConst ``Bool) (toExpr b)

structure W (α : Type) where
  v : α
  pf : Expr

def ds : List C19Neighbor := List.ofFn id
def lapProof (f : Expr) (p : P) (g : P → W B) : W B := Id.run do
  let a := g p
  let mut b := empty
  let mut proof := rb empty
  let mut l : List C19Neighbor := []
  for i in ds.reverse do
    let y := g (shift p i)
    let prev := b
    b := a.v.combine y.v (wt i) b
    let r := proof
    proof := mkAppN (mkConst ``calc_cons) #[f,encP p,encB a.v,toExpr i,toExpr l,encB y.v,
      encB prev,encB b,y.pf,r,rb b]
    l := i :: l
  return ⟨b,mkAppN (mkConst ``done_aux) #[f,encP p,encB a.v,encB b,a.pf,proof]⟩

def stageProof (q p : P) : W M :=
  let a := snap q (start p)
  let b := snap q (marked p)
  let l := lapProof (mkApp (mkConst ``raw0) (encP q)) p fun i =>
    let v := raw0 q i
    ⟨v,rb v⟩
  let r := tick a b l.v
  ⟨r,mkAppN (mkConst ``stage_pf) #[encP q,encP p,encM a,encM b,encB l.v,encM r,rm a,rm b,l.pf,rm r]⟩

def middleProof (q p : P) (g : P → W M) : W B :=
  if p ∈ shell 1 then
    let t := g p
    let a := axial q p
    let r := band t.v a
    ⟨r,mkAppN (mkConst ``middle_pf) #[encP q,encP p,encM t.v,encV a,encB r,flag true,t.pf,rv a,rb r]⟩
  else ⟨empty,mkApp3 (mkConst ``out_pf) (encP q) (encP p) (flag false)⟩

def endProof (q p : P) (g : P → W M) (j : P → W B) : W V :=
  let a := snap q (marked p)
  let m := g p
  let l := lapProof (mkApp (mkConst ``raw1) (encP q)) p j
  let r := finish (tick a m.v l.v)
  ⟨r,mkAppN (mkConst ``end_pf) #[encP q,encP p,encM a,encM m.v,encB l.v,encV r,
    rm a,m.pf,l.pf,rv r]⟩


def base (p : P) := (result p).v
def side (p : P) (ds' : List C19Neighbor) :=
  tally (ds'.map fun i => (lit (wt i * jump i)).mul (base (shift p i)))
theorem in_base (p : P) (v : V) (h : decide (p ∈ radiusTwo) = true)
    (e : see origin (second p).area = v) : base p = v.x := by
  have u : p ∈ shell 2 := of_decide_eq_true h
  unfold base result restrictJ
  rw [ite_eq_left u]
  exact congrArg V.x e
theorem out_base (p : P) (h : decide (p ∈ radiusTwo) = false) :
    base p = lit 0 := by
  have u : p ∉ shell 2 := of_decide_eq_false h
  unfold base result restrictJ
  rw [ite_eq_right u]
  rfl
theorem side_cons (p : P) (i : C19Neighbor) (is : List C19Neighbor) (a b c : C)
    (ha : base (shift p i) = a) (hb : side p is = b)
    (hc : ((lit (wt i * jump i)).mul a).add b = c) : side p (i::is) = c := by
  rw [← hc,← ha,← hb]
  rfl
theorem side_done (p : P) (a : C) (h : side p (List.ofFn id) = a) : push p = a := by
  simpa only [push,side,base,List.map_ofFn,Function.comp_def,id_eq] using h

def rc (c : C) := re (mkConst ``C) (enc c)
def areaProofs (q : P) :=
  let g := tabulate radiusTwo (stageProof q)
  let h := tabulate (shell 1) (fun p => middleProof q p g.read)
  tabulate radiusTwo (fun p => endProof q p g.read h.read)

def baseProof (a : Table (W V)) (p : P) : W C :=
  if p ∈ radiusTwo then
    let w := a.read p
    ⟨w.v.x,mkApp4 (mkConst ``in_base) (encP p) (encV w.v) (flag true) w.pf⟩
  else ⟨lit 0,mkApp2 (mkConst ``out_base) (encP p) (flag false)⟩

def pushProof (a : Table (W V)) (p : P) : W C := Id.run do
  let mut r := lit 0
  let mut pf := rc r
  let mut l : List C19Neighbor := []
  for i in ds.reverse do
    let y := baseProof a (shift p i)
    let v := ((lit (wt i * jump i)).mul y.v).add r
    pf := mkAppN (mkConst ``side_cons) #[encP p,toExpr i,toExpr l,enc y.v,enc r,enc v,
      y.pf,pf,rc v]
    r := v
    l := i :: l
  return ⟨r,mkApp3 (mkConst ``side_done) (encP p) (enc r) pf⟩

def pairs (xs : List P) := xs.map fun p => (p,push p)
theorem next_pair (p : P) (a : C) (ps : List P) (l : List (P × C))
    (ha : push p = a) (h : pairs ps = l) : pairs (p::ps) = (p,a)::l := by
  rw [← ha,← h]
  rfl
def pointTy := mkConst ``LeanNewton.Weak.Drift.Certificate.P
def cellTy := mkApp2 (mkConst ``Prod [0,0]) pointTy (mkConst ``C)
def listTy (t : Expr) := mkApp (mkConst ``List [0]) t
def nilE (t : Expr) := mkApp (mkConst ``List.nil [0]) t
def consE (t x xs : Expr) := mkApp3 (mkConst ``List.cons [0]) t x xs
def pairE (p : P) (a : C) := mkApp4 (mkConst ``Prod.mk [0,0]) pointTy (mkConst ``C) (encP p) (enc a)

def makePairs : Expr × Expr := Id.run do
  let f := areaProofs origin
  let mut ps := nilE pointTy
  let mut l := nilE cellTy
  let mut pf := re (listTy cellTy) l
  for p in radiusTwo.reverse do
    let r := pushProof f p
    pf := mkAppN (mkConst ``next_pair) #[encP p,enc r.v,ps,l,r.pf,pf]
    ps := consE pointTy (encP p) ps
    l := consE cellTy (pairE p r.v) l
  return (l,pf)
elab "fourth_data" : term => return makePairs.1
elab "fourth_proof" : tactic => withMainContext do
  (← getMainGoal).assign makePairs.2
  replaceMainGoal []

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
