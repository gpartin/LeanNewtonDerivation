import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem rows17 : rowsOK data ((bounds.drop 17).take 4) := by fourth_rows 17 4
theorem rows21 : rowsOK data ((bounds.drop 21).take 4) := by fourth_rows 21 4
theorem rows25 : rowsOK data ((bounds.drop 25).take 4) := by fourth_rows 25 4
end LeanNewton.Weak.Drift.Certificate.Cert.Finite
