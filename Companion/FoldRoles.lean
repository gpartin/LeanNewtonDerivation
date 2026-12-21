import Companion.FoldGeometry
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

def share (e : Entry) : ℤ :=
  if e.lo3 = (-1327492943653900616) then 4900000000000000000 else
  if e.lo3 = 2298877347005796108 then 900000000000000000 else
  if e.lo3 = 767277934295172510 then 300000000000000000 else
  if e.lo3 = (-6137897215639445308) then 19700000000000000000 else
  if e.lo3 = (-3038034391901910756) then 9700000000000000000 else
  (-3782300000000000000000) - e.lo3

def signature (p : P) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (hitsZ p, mom p (-1),mom p 1,mom p 2,mom p 4)

def MatchRow (e : Entry) : Prop :=
    (coords e = origin ∧ e.lo3 = (-3719859178534999316142) ∧ share e = (-3782300000000000000000) - (-3719859178534999316142) ∧
      signature (coords e) = (1,2,-6,0,4)) ∨
    (coords e ≠ origin ∧ e.lo3 = (-1327492943653900616) ∧ share e = 4900000000000000000 ∧
      signature (coords e) = (1,1,0,4,0)) ∨
    (coords e ≠ origin ∧ e.lo3 = 2298877347005796108 ∧ share e = 900000000000000000 ∧
      signature (coords e) = (2,0,-4,4,2)) ∨
    (coords e ≠ origin ∧ e.lo3 = 767277934295172510 ∧ share e = 300000000000000000 ∧
      signature (coords e) = (1,0,0,0,2)) ∨
    (coords e ≠ origin ∧ e.lo3 = (-6137897215639445308) ∧ share e = 19700000000000000000 ∧
      signature (coords e) = (2,2,0,2,2)) ∨
    (coords e ≠ origin ∧ e.lo3 = (-3038034391901910756) ∧ share e = 9700000000000000000 ∧
      signature (coords e) = (1,2,4,4,0))

set_option synthInstance.maxSize 2048 in
instance (e : Entry) : Decidable (MatchRow e) := by unfold MatchRow; infer_instance
instance (p : P) : Decidable (allowed p) := by unfold allowed; infer_instance

set_option maxHeartbeats 8000000 in
theorem roles (e : Entry) (m : e ∈ slice3) :
    allowed (coords e) ∧ e.y ≤ e.z ∧ MatchRow e := by
  have t : slice3.all (fun j => decide (allowed (coords j) ∧ j.y ≤ j.z ∧ MatchRow j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp t e m)

theorem balance : 0 ≤ (slice3.map share).sum := by decide +kernel

end Drift.Certificate
end LeanNewton.Weak
end
