import LeanNewtonDerivation.OccupiedBalance
import Electron.Extract
import Electron.PairDirection

noncomputable section

namespace LeanNewton.Electron.Wave

open Filter Topology

/-! The packet-specific form of the weak threshold bridge.  `transferLimit`
supplies the already-proved extracted pair slope.  The only new packet
obligation is the derivative certificate for the complete `balanceTerm` and,
when the baseline balance vanishes, its zero-source value. -/
theorem weak_packet_threshold_from_balance_derivative
    (n : ℕ) (a β : ℝ)
    (hzero : balanceTerm n a 0 = 0)
    (hbalance : HasDerivAt (fun s : ℝ => balanceTerm n a s) β 0)
    (hgap : 0 < lagScale a * slopeAt n a + β) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, -pairTerm n a s < balanceTerm n a s := by
  apply LeanNewton.weak_threshold_of_positive_combined_slope
      (transferLimit n a)
      (LeanNewton.tendsto_div_of_hasDerivAt_zero hzero hbalance)
      hgap

end LeanNewton.Electron.Wave
end
