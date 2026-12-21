import Companion.ClimbE
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
theorem fifth_climbs : ∀ q ∈ columns 3, climbing q := by verify_climb
end LeanNewton.Weak.Drift.Certificate.Cert.Finite
