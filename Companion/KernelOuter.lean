import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000
set_option profiler true in
theorem rowsOuter : rowsOK data ((bounds.drop 1).take 4) := by fourth_rows 1 4

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
