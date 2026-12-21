import Companion.FifthReplay

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 45000000

/-- Kernel replay for one site and the home Green input. The full
coefficient still sums this kind of term over all affected sites. -/
theorem fifth_home : fifthCell origin origin = fifth_home_value := by fifth_home_proof

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
