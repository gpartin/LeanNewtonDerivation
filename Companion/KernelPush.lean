import Companion.KernelReplay
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 24000000

def data : List (P × C) := fourth_data

set_option profiler true in
theorem checked_push : pairs radiusTwo = data := by fourth_proof

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
