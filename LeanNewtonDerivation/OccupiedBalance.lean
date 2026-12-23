import LeanNewtonDerivation.OccupiedBackground

noncomputable section

namespace LeanNewton

open LeanEinstein
open LeanEinstein.Stage2
open Filter Topology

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

/-! Even if a separate argument supplied only a nonnegative residual, that
information would still not close the outward-pair case.  The residual has
to beat the magnitude of the extracted pair term, not merely have a sign. -/
theorem nonnegative_residual_does_not_close_outward_pair
    {pair : ℝ} (hp : pair < 0) :
    ∃ residual : ℝ, 0 ≤ residual ∧ ¬ (-pair < residual) := by
  refine ⟨-pair, le_of_lt (neg_pos.mpr hp), ?_⟩
  exact lt_irrefl _

/-! The exact weak-source bridge needed by the electron calculation.  It does
not assume a sign for either summand: a strictly positive slope of their sum
is enough to obtain the full threshold for every sufficiently small positive
source. -/
theorem weak_threshold_of_positive_combined_slope
    {pair balance : ℝ → ℝ} {α β : ℝ}
    (hp : Tendsto (fun s : ℝ => pair s / s) (𝓝[>] 0) (𝓝 α))
    (hb : Tendsto (fun s : ℝ => balance s / s) (𝓝[>] 0) (𝓝 β))
    (hgap : 0 < α + β) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, -pair s < balance s := by
  have hsum0 := hp.add hb
  have hsum : Tendsto (fun s : ℝ => (pair s + balance s) / s)
      (𝓝[>] 0) (𝓝 (α + β)) := by
    apply hsum0.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    field_simp [ne_of_gt hs']
  filter_upwards [hsum.eventually (Ioi_mem_nhds hgap), self_mem_nhdsWithin]
    with s hs hpos
  have hsum_pos : 0 < pair s + balance s :=
    by simpa using (lt_div_iff₀ hpos).mp hs
  linarith

/-! A derivative certificate is enough to supply the normalized weak-source
limit used above.  This is deliberately generic: it does not assert that the
current Electron packet has this certificate. -/
theorem tendsto_div_of_hasDerivAt_zero
    {f : ℝ → ℝ} {β : ℝ}
    (hzero : f 0 = 0) (hderiv : HasDerivAt f β 0) :
    Tendsto (fun s : ℝ => f s / s) (𝓝[>] 0) (𝓝 β) := by
  apply hderiv.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := ne_of_gt hs
  simp [smul_eq_mul, div_eq_mul_inv, hzero, add_comm, mul_comm]

end LeanNewton
end
