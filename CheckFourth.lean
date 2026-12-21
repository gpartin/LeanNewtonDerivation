import Companion.SignedCache
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

/- Executable arithmetic check, kept separate from the kernel theorem. -/
#eval show IO Unit from do
  unless checkAll do
    throw (IO.userError "A fourth coefficient failed its certified comparison.")
  IO.println "Signed fourth derivative: all 55 lower endpoints pass"

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
