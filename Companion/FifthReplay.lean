import Companion.RadiusMotion
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

/- Reuse the previous staged arithmetic but carry the whole fourth
response into the next spring. Retaining only its area loses information. -/
def retained (q p : P) := snap q (second p)
def axial4 (q p : P) := see q (clockI (powerI 4) p)
def raw2 := raw 2 (powerI 4) second
def fifthCell (q p : P) := see q (layers 4 p).area

theorem retained_pf (q p : P) (a m : M) (z : B) (v : M)
    (ha : snap q (marked p) = a) (hm : stage q p = m)
    (hz : lapB (raw1 q) p = z) (hv : tick a m z = v) : retained q p = v := by
  have e : retained q p = tick (snap q (marked p)) (stage q p) (lapB (raw1 q) p) :=
    tick_eq 1 ((aI.mul aI).mul aI) marked first q p
  rw [e,ha,hm,hz,hv]

theorem core_pf (q p : P) (m : M) (a : V) (z : B)
    (h : decide (p ∈ shell 2) = true) (hm : retained q p = m)
    (ha : axial4 q p = a) (hz : band m a = z) : raw2 q p = z := by
  rw [← hz,← ha,← hm]
  unfold raw2 raw restrictJ
  simp only [ite_eq_left (of_decide_eq_true h)]
  exact middle_proj q (second p) _

theorem exterior_pf (q p : P) (h : decide (p ∈ shell 2) = false) :
    raw2 q p = empty := by
  unfold raw2 raw restrictJ
  simp only [ite_eq_right (of_decide_eq_false h)]
  rfl

theorem cell_pf (q p : P) (x y : M) (b : B) (v : V)
    (hx : stage q p = x) (hy : retained q p = y)
    (hb : lapB (raw2 q) p = b) (hv : finish (tick x y b) = v) :
    fifthCell q p = v := by
  have h : snap q (layers 4 p) = tick (stage q p) (retained q p) (lapB (raw2 q) p) :=
    tick_eq 2 (powerI 4) first second q p
  unfold fifthCell
  rw [finish_proj,h,hx,hy,hb,hv]

def retainedProof (q p : P) (g : P → W M) (j : P → W B) : W M :=
  let a := snap q (marked p)
  let m := g p
  let l := lapProof (mkApp (mkConst ``raw1) (encP q)) p j
  let r := tick a m.v l.v
  ⟨r,mkAppN (mkConst ``retained_pf) #[encP q,encP p,encM a,encM m.v,encB l.v,encM r,
    rm a,m.pf,l.pf,rm r]⟩

def coreProof (q p : P) (r : P → W M) : W B :=
  if p ∈ shell 2 then
    let m := r p
    let a := axial4 q p
    let b := band m.v a
    ⟨b,mkAppN (mkConst ``core_pf) #[encP q,encP p,encM m.v,encV a,encB b,
      flag true,m.pf,rv a,rb b]⟩
  else ⟨empty,mkApp3 (mkConst ``exterior_pf) (encP q) (encP p) (flag false)⟩

def cellProof (q p : P) : W V :=
  let g := tabulate radiusTwo (stageProof q)
  let h := tabulate (shell 1) (fun i => middleProof q i g.read)
  let r := fun i => retainedProof q i g.read h.read
  let x := g.read p
  let y := r p
  let z := lapProof (mkApp (mkConst ``raw2) (encP q)) p (fun i => coreProof q i r)
  let v := finish (tick x.v y.v z.v)
  ⟨v,mkAppN (mkConst ``cell_pf) #[encP q,encP p,encM x.v,encM y.v,encB z.v,encV v,
    x.pf,y.pf,z.pf,rv v]⟩

elab "fifth_home_value" : term => return encV (cellProof origin origin).v
elab "fifth_home_proof" : tactic => withMainContext do
  (← getMainGoal).assign (cellProof origin origin).pf
  replaceMainGoal []

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
