import Companion.BatchSlices
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Recompute the covered list from the types of checked theorems.
The final equality checks the exact filtered shell, including order. -/
def closeSlices (k : ℕ) : CoreM Expr := do
  let qs := columns k
  let mut i := 0
  let mut parts := #[]
  for _ in [:qs.length] do
    if i == qs.length then break
    let mut n := blockName k i
    if !(← getEnv).contains n then n := tag ("part" ++ toString k ++ "_") i
    let xs := (← getConstInfo n).type.appArg!
    let mut t := xs
    let mut len := 0
    for _ in [:qs.length] do
      if !(t.isAppOf ``List.cons) then break
      len := len + 1
      t := t.appArg!
    if len == 0 then throwError "empty proof block at {i}"
    i := i + len
    parts := parts.push (xs,mkConst n,len)
  if i != qs.length then throwError "wrong coverage"
  let mut pf := mkApp (mkConst ``no_rows) (nk k)
  for (xs,h,len) in parts.reverse do
    pf := mkAppN (mkConst ``join_rows) #[nk k,xs,toExpr (qs.drop i),h,pf]
    i := i - len
  return mkApp4 (mkConst ``finish_rows) (nk k) (toExpr (shell k)) (mkConst (tag "domain" k)) pf

elab "join_checked " k:num : tactic => withMainContext do
  (← getMainGoal).assign (← closeSlices k.getNat)
  replaceMainGoal []
