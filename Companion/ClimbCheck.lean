import Companion.BatchMirror
import Companion.BatchWeights

open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Test the last increment alone, independently of the accumulated margin. -/
def climbing (q : P) := 0 < (coeffR 3 q).im.l

theorem climb_direct (q : P) (v : C) (h : coeffR 3 q = v)
    (e : decide (0 < v.im.l) = true) : climbing q := by
  unfold climbing
  rw [h]
  exact of_decide_eq_true e

theorem climb_mirror (q : P) (b : Bool) (h : climbing q) : climbing (mirror b q) := by
  simpa only [climbing,coeff_mirror] using h

theorem climb_cons (q : P) (qs : List P) (u : climbing q) (v : ∀ p ∈ qs, climbing p) :
    ∀ p ∈ q::qs, climbing p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact u
  · exact v p h

theorem climb_empty : ∀ p ∈ ([] : List P), climbing p := by simp

theorem climb_finish (ps : List P) (d : shell 3 = ps)
    (h : ∀ q ∈ ps.filter (fun p => decide (p.2.1 ≤ p.2.2)), climbing q) :
    ∀ q ∈ columns 3, climbing q := by
  simpa only [columns,d] using h

def climbName (q : P) := tag "climb_" (slot q)

def climbColumn (gs : Array Grid) (q : P) : CoreM Expr := do
  let env ← getEnv
  for bs in [[],[true],[false],[true,false]] do
    let mut p := bs.foldl (fun z b => mirror b z) q
    if env.contains (climbName p) then
      let mut h := mkConst (climbName p)
      for b in bs.reverse do
        h := mkApp3 (mkConst ``climb_mirror) (encP p) (toExpr b) h
        p := mirror b p
      return h
  -- Extract the final contraction proof from the existing generator.
  -- No assertion about the sign of the sum is used or checked here.
  if gs.isEmpty then throwError "missing direct or reflected column"
  let row ← boundedTerm gs q
  let last := row.getAppArgs[3]!
  unless last.isAppOf ``net_add do throwError "expected a final column addition"
  let args := last.getAppArgs
  let proof := mkApp4 (mkConst ``climb_direct) (encP q) args[3]! args[6]! (flag true)
  storeProof (climbName q) (mkApp (mkConst ``climbing) (encP q)) proof

/-- Save only the independent proofs. The final assembly below still
requires all columns of the actual filtered support in the kernel. -/
def saveClimb (lo hi : Nat) : CoreM Unit := do
  let gs ← loadGrids 3
  for q in ((columns 3).drop lo).take (hi-lo) do
    let _ ← climbColumn gs q

elab "climb_range " lo:num hi:num : command =>
  Elab.Command.liftCoreM (saveClimb lo.getNat hi.getNat)

def climbs : CoreM Expr := do
  let mut vs := nilE pointTy
  let mut proof := mkConst ``climb_empty
  for q in (columns 3).reverse do
    let h ← climbColumn #[] q
    proof := mkApp4 (mkConst ``climb_cons) (encP q) vs h proof
    vs := consE pointTy (encP q) vs
  return mkApp3 (mkConst ``climb_finish) (toExpr (shell 3)) (mkConst (tag "domain" 3)) proof

elab "verify_climb" : tactic => withMainContext do
  (← getMainGoal).assign (← climbs)
  replaceMainGoal []

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
