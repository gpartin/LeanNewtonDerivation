import Companion.BatchExtend
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- Generate independent, named theorems. Each has its own kernel
check, with only the verified result shared between blocks. -/
def blockName (k i : ℕ) := tag ("slice" ++ toString k ++ "_") i
def runSlices (k start count size : ℕ) : CoreM Unit := do
  let gs ← loadGrids k
  let qs := columns k
  if start + count > qs.length || size == 0 then throwError "invalid block"
  for j in [:((count+size-1)/size)] do
    let i := start+j*size
    let vs := (qs.drop i).take (min size (start+count-i))
    let pf ← quickRows k gs vs
    let target := mkApp2 (mkConst ``covers) (nk k) (toExpr vs)
    let _ ← storeProof (blockName k i) target (ShareCommon.shareCommon pf)
    IO.println s!"kernel radius {k} columns [{i},{i+vs.length})"
    (← IO.getStdout).flush

elab "slices " k:num i:num n:num w:num : command =>
  Elab.Command.liftCoreM (runSlices k.getNat i.getNat n.getNat w.getNat)
