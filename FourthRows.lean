import Companion.SignedCoefficient
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def report : IO Unit := do
  let values := radiusTwo.map (fun p => (result p, push p))
  let mut k := 0
  for e in bounds do
    let a := tally (values.map (fun (r,t) => (r.s (coords e)).conj.mul t))
    if e.lo4 > a.im.l then
      throw (IO.userError s!"lo4 failure at {coords e}")
    IO.println s!"{coords e} {a.im.l} {e.lo4} {a.im.l - e.lo4}"
    k := k + 1
  IO.println s!"{k} passes"
#eval report

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
