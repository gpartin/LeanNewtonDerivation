import Companion.RadiusMotion

/- Exact integer interval calculation in Lean's interpreter. No result of
this command is imported by a theorem. Kernel closure requires a proof of
checkCols 3 = true. -/
namespace LeanNewton.Weak.Drift.Certificate.Cert

#eval show IO Unit from do
  let k := 3
  let count := (columns k).length
  unless count == 148 do throw (IO.userError "Unexpected radius-three coverage")
  unless checkCols k do throw (IO.userError "A layer-five comparison failed")
  IO.println s!"Layer {k+2}, {count} reflected columns passed (interpreter)"

end LeanNewton.Weak.Drift.Certificate.Cert
