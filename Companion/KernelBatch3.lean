import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem rows41 : rowsOK data ((bounds.drop 41).take 4) := by fourth_rows 41 4
theorem rows45 : rowsOK data ((bounds.drop 45).take 4) := by fourth_rows 45 4
theorem rows49 : rowsOK data ((bounds.drop 49).take 4) := by fourth_rows 49 4
theorem rows53 : rowsOK data ((bounds.drop 53).take 2) := by fourth_rows 53 2
end LeanNewton.Weak.Drift.Certificate.Cert.Finite
