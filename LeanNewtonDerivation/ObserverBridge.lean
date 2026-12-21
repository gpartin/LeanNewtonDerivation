import LeanMetric.OpticalMetric

/-!
Observer bridge for the Newton derivation.

This module imports the pinned, accepted optical-observer result as a readout
only.  It does not add a force, alter the V40.5 action, or identify the optical
metric with material motion.  Newton's missing step remains the native
coupled-packet acceleration theorem.
-/

namespace LeanNewton.Observer

open LeanMetric.LocalTensor LeanMetric.Interval

theorem opticalReadout {r p : ℝ} (hr : r ≠ 0) (hp : p ≠ 0) :
    OpticalResult r p (r ^ 2 / 361)
      (spatial (r ^ 2 / 361) (p ^ 2 / 361))
      (fast (r ^ 2 / 361) (p ^ 2 / 361)) :=
  LeanMetric.LocalTensor.opticalMetric hr hp

end LeanNewton.Observer
