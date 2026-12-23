import LeanNewtonDerivation.Continuity
import C19Core.Geometry

noncomputable section

namespace LeanNewton

open BigOperators
open LeanDirac

/-!
# Centered phase balance for a native C19 channel

This file proves the exact finite-step continuity identity for a complex C3
channel when its centered acceleration has the v40.5 spatial-bond form.  The
local phase-covariant force is kept as an explicit hypothesis: its imaginary
pairing with the current field must vanish.  This separates the algebraic
centered-update result from the still-open proof that a chosen nonlinear
material readout satisfies that hypothesis.
-/

variable {Site : Type} [Fintype Site]

def phasePair (u v : C3) : ℝ :=
  ∑ component, (star (u component) * v component).im

def phaseChargeHalfStep (dt : ℝ) (left right : Site → C3) (site : Site) : ℝ :=
  phasePair (left site) (right site) / dt

def phaseBondCurrent (weight : ℝ) (source target : C3) : ℝ :=
  -2 * weight * phasePair source target

def phaseCurrentDivergence (geometry : C19Lattice Site)
    (position : Site → C3) (site : Site) : ℝ :=
  ∑ direction : C19Neighbor,
    phaseBondCurrent (c19Weight direction)
      (position site) (position (geometry.neighbor site direction))

def centeredAcceleration (dt : ℝ) (previous current next : Site → C3)
    (site : Site) : C3 :=
  fun component =>
    (next site component - 2 * current site component + previous site component) /
      (dt : ℂ)^2

def c19SpatialForce (geometry : C19Lattice Site)
    (position : Site → C3) (site : Site) : C3 :=
  fun component =>
    -2 * ∑ direction : C19Neighbor,
      (c19Weight direction : ℂ) *
        (position site component -
          position (geometry.neighbor site direction) component)

theorem phasePair_swap (u v : C3) :
    phasePair v u = -phasePair u v := by
  simp [phasePair, Complex.mul_im, Fin.sum_univ_three]
  ring

theorem phasePair_self (u : C3) : phasePair u u = 0 := by
  simp [phasePair, Complex.mul_im, Fin.sum_univ_three]
  ring

theorem phasePair_add_right (u v w : C3) :
    phasePair u (fun component => v component + w component) =
      phasePair u v + phasePair u w := by
  unfold phasePair
  simp only [mul_add, Complex.add_im]
  rw [Finset.sum_add_distrib]

theorem phasePair_sub_right (u v w : C3) :
    phasePair u (fun component => v component - w component) =
      phasePair u v - phasePair u w := by
  have h := phasePair_add_right u v (fun component => -w component)
  have hneg : phasePair u (fun component => -w component) =
      -phasePair u w := by
    simp [phasePair, Complex.mul_im, Fin.sum_univ_three]
    ring
  simpa [sub_eq_add_neg, hneg] using h

theorem phasePair_scale_real (a : ℝ) (u v : C3) :
    phasePair u (fun component => (a : ℂ) * v component) =
      a * phasePair u v := by
  unfold phasePair
  simp [Complex.mul_im, Fin.sum_univ_three]
  ring_nf

theorem phasePair_sum_right (u : C3) (weight : C19Neighbor → ℝ)
    (vectors : C19Neighbor → C3) :
    phasePair u (fun component =>
      ∑ direction, (weight direction : ℂ) * vectors direction component) =
      ∑ direction, weight direction * phasePair u (vectors direction) := by
  unfold phasePair
  simp [Complex.mul_im, Fin.sum_univ_three, Finset.mul_sum]
  simp_rw [mul_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro direction _
  ring

omit [Fintype Site] in
theorem phasePair_spatialForce
    (geometry : C19Lattice Site) (position : Site → C3) (site : Site) :
    phasePair (position site) (c19SpatialForce geometry position site) =
      -phaseCurrentDivergence geometry position site := by
  unfold c19SpatialForce
  rw [show (fun component =>
      -2 * ∑ direction : C19Neighbor,
        (c19Weight direction : ℂ) *
          (position site component -
            position (geometry.neighbor site direction) component)) =
      (fun component => ((-2 : ℝ) : ℂ) * ∑ direction : C19Neighbor,
        (c19Weight direction : ℂ) *
          (position site component -
            position (geometry.neighbor site direction) component)) by
    funext component
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro direction _
    norm_num
    ]
  rw [phasePair_scale_real]
  rw [phasePair_sum_right]
  unfold phaseCurrentDivergence phaseBondCurrent
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro direction _
  rw [phasePair_sub_right, phasePair_self]
  ring

omit [Fintype Site] in
theorem centered_charge_difference
    (dt : ℝ) (hdt : dt ≠ 0)
    (previous current next : Site → C3) (site : Site) :
    (phaseChargeHalfStep dt current next site -
      phaseChargeHalfStep dt previous current site) / dt =
      phasePair (current site) (centeredAcceleration dt previous current next site) := by
  unfold phaseChargeHalfStep
  have haccel : centeredAcceleration dt previous current next site =
      fun component => ((1 / dt^2 : ℝ) : ℂ) *
        (next site component - 2 * current site component + previous site component) := by
    funext component
    simp [centeredAcceleration]
    field_simp [hdt]
  have hself : phasePair (current site) (current site) = 0 :=
    phasePair_self (current site)
  have hswap : phasePair (previous site) (current site) =
      -phasePair (current site) (previous site) :=
    phasePair_swap (current site) (previous site)
  rw [haccel, phasePair_scale_real]
  simp only [div_eq_mul_inv]
  unfold phasePair
  simp [Complex.mul_im, Fin.sum_univ_three]
  field_simp [hdt]
  ring_nf

omit [Fintype Site] in
theorem centered_phase_balance_of_spatial_force
    (geometry : C19Lattice Site) (dt : ℝ) (hdt : dt ≠ 0)
    (previous current next localForce : Site → C3)
    (haccel : ∀ site,
      centeredAcceleration dt previous current next site =
        (fun component =>
          localForce site component +
            c19SpatialForce geometry current site component))
    (hlocal : ∀ site, phasePair (current site) (localForce site) = 0) :
    ∀ site,
      (phaseChargeHalfStep dt current next site -
        phaseChargeHalfStep dt previous current site) / dt +
        phaseCurrentDivergence geometry current site = 0 := by
  intro site
  rw [centered_charge_difference dt hdt previous current next site]
  rw [haccel site]
  rw [phasePair_add_right]
  rw [hlocal site]
  rw [phasePair_spatialForce]
  ring

end LeanNewton
end
