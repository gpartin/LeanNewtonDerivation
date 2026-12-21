import Companion.SevenBound
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

def paidName (q : P) := tag "pair57_" (slot q)

/-- Use just the last two dot products. Both the values and the
corresponding equalities are recovered, then checked by the kernel. -/
def useLastPair (q : P) (row : Expr) : CoreM Expr := do
  unless row.isAppOfArity ``row_done 5 do throwError "unexpected endpoint certificate"
  let y := row.getAppArgs[3]!
  unless y.isAppOfArity ``net_add 8 do throwError "missing last increment"
  let x := y.getAppArgs[5]!
  unless x.isAppOfArity ``net_add 8 do throwError "missing preceding increment"
  let d := (ds.find? fun i => shift origin i == q).getD 0
  let a := x.getAppArgs
  let b := y.getAppArgs
  let pf := mkAppN (mkConst ``paid_direct)
    #[encP q,a[3]!,b[3]!,toExpr d,a[6]!,b[6]!,flag true]
  storeProof (paidName q) (mkApp (mkConst ``Paid) (encP q)) pf

def paySaved (lo hi : ℕ) : CoreM Unit := do
  let ps := columns 5
  if hi > ps.length || lo >= hi then throwError "bad interval"
  let mut count := 0
  for q in (ps.drop lo).take (hi-lo) do
    if let some (.thmInfo t) := (← getEnv).find? (passedName 5 q) then
      let _ ← useLastPair q t.value
      count := count+1
  IO.println s!"rechecked {count} individual two-step proofs for [{lo},{hi})"

elab "pay_saved " lo:num hi:num : command =>
  Elab.Command.liftCoreM (paySaved lo.getNat hi.getNat)

def paidAt (q : P) : CoreM Expr := do
  let env ← getEnv
  for bs in [[],[true],[false],[true,false]] do
    let mut p := bs.foldl (fun z b => mirror b z) q
    if env.contains (paidName p) then
      let mut h := mkConst (paidName p)
      for b in bs.reverse do
        h := mkApp3 (mkConst ``paid_mirror) (toExpr b) (encP p) h
        p := mirror b p
      return h
  throwError "missing checked pair at {encP q}"

def allPaid : CoreM Expr := do
  let mut vs := nilE pointTy
  let mut pf := mkConst ``paid_nil
  for q in (columns 5).reverse do
    pf := mkApp4 (mkConst ``paid_cons) (encP q) vs (← paidAt q) pf
    vs := consE pointTy (encP q) vs
  return mkApp3 (mkConst ``paid_finish) (toExpr (shell 5)) (mkConst (tag "domain" 5)) pf

elab "check_pairs" : tactic => withMainContext do
  (← getMainGoal).assign (← allPaid)
  replaceMainGoal []

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
