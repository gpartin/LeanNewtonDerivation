import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem rows29 : rowsOK data ((bounds.drop 29).take 4) := by fourth_rows 29 4
theorem rows33 : rowsOK data ((bounds.drop 33).take 4) := by fourth_rows 33 4
theorem rows37 : rowsOK data ((bounds.drop 37).take 4) := by fourth_rows 37 4
end LeanNewton.Weak.Drift.Certificate.Cert.Finite
