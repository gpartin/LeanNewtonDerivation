import LeanNewtonDerivation.NewtonComparison

noncomputable section

namespace LeanNewton

open BigOperators

variable {Site : Type} [Fintype Site]

/-!
# Red-team boundary for Newton closure

The current-balance and reverse-bond identities are exact, but by themselves
they do not select an attractive material response.  The zero-current history
below satisfies every kinematic hypothesis of the center theorem and has zero
center acceleration.  This makes the missing native packet-response equation
mathematically explicit: it cannot be replaced by charge conservation or
antisymmetry alone.
-/

theorem centered_center_acceleration_zero_of_zero_current
    (dt total : ℝ) (coordinate : Site → ℝ)
    (chargePrev chargeCurrent chargeNext : Site → ℝ)
    (currentPrev currentNext : Site → Site → ℝ)
    (hdt : dt ≠ 0) (htotal : total ≠ 0)
    (hbalancePrev : localCurrentBalance chargePrev chargeCurrent currentPrev)
    (hbalanceNext : localCurrentBalance chargeCurrent chargeNext currentNext)
    (hantiPrev : ∀ i j, currentPrev i j = -currentPrev j i)
    (hantiNext : ∀ i j, currentNext i j = -currentNext j i)
    (hzeroPrev : ∀ i j, currentPrev i j = 0)
    (hzeroNext : ∀ i j, currentNext i j = 0) :
    centeredCenterAcceleration dt coordinate chargePrev chargeCurrent chargeNext total = 0 := by
  rw [center_of_charge_acceleration_eq_current_variation dt total coordinate
    chargePrev chargeCurrent chargeNext currentPrev currentNext hdt htotal
    hbalancePrev hbalanceNext hantiPrev hantiNext]
  unfold centeredCurrentMomentVariation bondCurrentMoment
  simp [hzeroPrev, hzeroNext]

theorem kinematic_hypotheses_do_not_force_newton_response
    (K r b : ℝ) (hK : 0 < K) (hr : 0 < r) (hb : 0 < b) :
    ∃ (coordinate : Site → ℝ)
      (chargePrev chargeCurrent chargeNext : Site → ℝ)
      (currentPrev currentNext : Site → Site → ℝ),
      localCurrentBalance chargePrev chargeCurrent currentPrev ∧
      localCurrentBalance chargeCurrent chargeNext currentNext ∧
      (∀ i j, currentPrev i j = -currentPrev j i) ∧
      (∀ i j, currentNext i j = -currentNext j i) ∧
      centeredCenterAcceleration 1 coordinate chargePrev chargeCurrent chargeNext 1 = 0 ∧
      centeredCenterAcceleration 1 coordinate chargePrev chargeCurrent chargeNext 1 ≠
        responseAccelerationAt K r b := by
  let coordinate : Site → ℝ := fun _ => 0
  let chargePrev : Site → ℝ := fun _ => 0
  let chargeCurrent : Site → ℝ := fun _ => 0
  let chargeNext : Site → ℝ := fun _ => 0
  let currentPrev : Site → Site → ℝ := fun _ _ => 0
  let currentNext : Site → Site → ℝ := fun _ _ => 0
  have hbalancePrev : localCurrentBalance chargePrev chargeCurrent currentPrev := by
    intro i
    simp [localCurrentBalance, currentDivergence, chargePrev, chargeCurrent, currentPrev]
  have hbalanceNext : localCurrentBalance chargeCurrent chargeNext currentNext := by
    intro i
    simp [localCurrentBalance, currentDivergence, chargeCurrent, chargeNext, currentNext]
  have hantiPrev : ∀ i j, currentPrev i j = -currentPrev j i := by
    intro i j
    simp [currentPrev]
  have hantiNext : ∀ i j, currentNext i j = -currentNext j i := by
    intro i j
    simp [currentNext]
  have hcenter :
      centeredCenterAcceleration 1 coordinate chargePrev chargeCurrent chargeNext 1 = 0 := by
    apply centered_center_acceleration_zero_of_zero_current
      (coordinate := coordinate) (chargePrev := chargePrev)
      (chargeCurrent := chargeCurrent) (chargeNext := chargeNext)
      (currentPrev := currentPrev) (currentNext := currentNext)
    · norm_num
    · norm_num
    · exact hbalancePrev
    · exact hbalanceNext
    · exact hantiPrev
    · exact hantiNext
    · intro i j
      simp [currentPrev]
    · intro i j
      simp [currentNext]
  refine ⟨coordinate, chargePrev, chargeCurrent, chargeNext, currentPrev, currentNext,
    hbalancePrev, hbalanceNext, hantiPrev, hantiNext, hcenter, ?_⟩
  have hnegative := (positive_response_inverse_square K r hK hr).2 b hb
  rw [hcenter]
  linarith

end LeanNewton

end
