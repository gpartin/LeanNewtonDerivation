import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem rows5 : rowsOK data ((bounds.drop 5).take 4) := by fourth_rows 5 4
theorem rows9 : rowsOK data ((bounds.drop 9).take 4) := by fourth_rows 9 4
theorem rows13 : rowsOK data ((bounds.drop 13).take 4) := by fourth_rows 13 4
end LeanNewton.Weak.Drift.Certificate.Cert.Finite
