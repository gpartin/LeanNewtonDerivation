import Companion.KernelColumns
import Companion.KernelPush

namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
set_option maxRecDepth 16384
set_option maxHeartbeats 60000000

theorem rowsCentral : rowsOK data ((bounds.drop 0).take 1) := by fourth_rows 0 1

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
