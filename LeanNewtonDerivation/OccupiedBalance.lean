import LeanNewtonDerivation.OccupiedBackground

noncomputable section

namespace LeanNewton

open LeanEinstein
open LeanEinstein.Stage2

/-!
# Occupied-background contribution to the material balance

`C19Core` proves an action-level local chi gradient on an occupied state.  The
electron release calculation has a different observable, `balanceTerm`, made
from the axial area-current remainder and the remaining C19 links.  This file
does not identify those quantities by naming convention.  It records the exact
bridge and leaves its residual as an explicit hypothesis for the Newton gate.
-/

def occupiedChiGradient (q : V37Substrate.State Site) (i : Site) : ℝ :=
  deriv (LeanDirac.canonicalUniformSitePotential
    (LeanDirac.matterBackgroundDensity (occupiedState q) i)) 19

theorem occupiedChiGradient_formula
    (q : V37Substrate.State Site) (i : Site) :
    occupiedChiGradient q i = 19 * V37Substrate.density (q.psi i) := by
  unfold occupiedChiGradient
  exact occupiedState_gradient_formula q i

theorem occupiedChiGradient_positive
    (q : V37Substrate.State Site) (i : Site)
    (hpos : 0 < V37Substrate.density (q.psi i)) :
    0 < occupiedChiGradient q i := by
  rw [occupiedChiGradient_formula]
  positivity

/-! The scale-normalized local contribution has the same units as the
`balanceTerm`; the residual is what remains to be derived from the native
area-current response. -/
def occupiedBalanceContribution (q : V37Substrate.State Site) (i : Site) : ℝ :=
  occupiedChiGradient q i / 19

def occupiedBalanceResidual (balance contribution : ℝ) : ℝ :=
  balance - contribution

theorem balanceTerm_decomposition (balance contribution : ℝ) :
    balance = contribution + occupiedBalanceResidual balance contribution := by
  unfold occupiedBalanceResidual
  ring

theorem threshold_with_occupied_background
    (pair balance contribution : ℝ) :
    0 < pair + balance ↔
      -pair < contribution + occupiedBalanceResidual balance contribution := by
  simp only [occupiedBalanceResidual]
  constructor <;> intro h <;> linarith

theorem occupied_background_alone_does_not_close_threshold
    (pair contribution : ℝ) :
    ∃ r : ℝ, ¬ (-pair < contribution + r) := by
  refine ⟨-pair - contribution - 1, ?_⟩
  linarith

end LeanNewton
end
