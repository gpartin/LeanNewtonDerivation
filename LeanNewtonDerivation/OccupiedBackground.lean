import LeanGravityDerivation.Stage2.PointSource
import C19Core.Background

noncomputable section
namespace LeanNewton
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open scoped LeanEinstein.Stage2

/-!
The C19Core occupied-background contract is an action-level certificate.  The
adapter below is deliberately structural: it does not add a field or change
the v40.5 action.  It only repackages an existing two-field native state in
the `LeanDirac.State` type consumed by the contract.
-/

def occupiedState (q : V37Substrate.State Site) : LeanDirac.State Site :=
  ⟨q.psi, q.chi⟩

theorem occupiedState_background
    (q : V37Substrate.State Site)
    (hpos : ∀ i, 0 < V37Substrate.density (q.psi i)) :
    LeanDirac.OccupiedMatterBackground (occupiedState q) := by
  constructor
  intro i
  simpa [occupiedState, LeanDirac.matterBackgroundDensity,
    LeanDirac.density, V37Substrate.density] using hpos i

theorem occupiedState_nonstationary
    (q : V37Substrate.State Site)
    (hpos : ∀ i, 0 < V37Substrate.density (q.psi i))
    (i : Site) :
    deriv (LeanDirac.canonicalUniformSitePotential
      (LeanDirac.matterBackgroundDensity (occupiedState q) i)) 19 > 0 := by
  exact LeanDirac.occupied_background_site_is_not_stationary
    (occupiedState q) i (occupiedState_background q hpos)

theorem occupiedState_gradient_formula
    (q : V37Substrate.State Site)
    (i : Site) :
    deriv (LeanDirac.canonicalUniformSitePotential
      (LeanDirac.matterBackgroundDensity (occupiedState q) i)) 19 =
        19 * LeanDirac.matterBackgroundDensity (occupiedState q) i := by
  rw [LeanDirac.canonicalUniformSitePotential_deriv]
  norm_num
  ring

/-! The already-proved positive-density point histories therefore satisfy the
new C19Core contract without replaying a lattice evolution. -/
theorem pointHistories_occupied :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n,
      LeanDirac.OccupiedMatterBackground (occupiedState (history s n)) := by
  filter_upwards [point_histories] with s hs
  intro n
  exact occupiedState_background _ (fun i => (hs.2 n).1 i)

theorem pointHistories_nonstationary :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ n i,
      deriv (LeanDirac.canonicalUniformSitePotential
        (LeanDirac.matterBackgroundDensity (occupiedState (history s n)) i)) 19 > 0 := by
  filter_upwards [pointHistories_occupied] with s hs
  intro n i
  exact LeanDirac.canonical_occupied_state_site_is_not_stationary
    ⟨occupiedState (history s n), hs n⟩ i

end LeanNewton
end
