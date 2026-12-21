import Companion.CycleCapacity
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 2000000

namespace Cycles
open LightDeflection.PairReflection
local notation "Area" => LightDeflection.PairReflection.Field

def scaled (z : ℂ) (f : Area) : Area := fun i j => z * f i j

theorem scaled_pair (D : Patch) (f : Area) (z : ℂ) :
    LightDeflection.PairReflection.pairing D (scaled z f) (scaled z f) = Complex.normSq z * LightDeflection.PairReflection.pairing D f f := by
  simp only [LightDeflection.PairReflection.pairing,scaled,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  ring

/-- The smaller support can be enlarged before comparing the two fields. -/
theorem enlarge (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (k : ℕ) :
    crossTerm n a s k = 2 * LightDeflection.PairReflection.pairing (cells (diagonal n) (k+1)) (live n a s k) (live n a s k) := by
  have b := dressed_pair n a h
  have cover : reach (pair n) (k+1) ⊆ cells (diagonal n) (k+1) :=
    reachMono (pair n) (Nat.le_succ (k+1))
  have sub : reach (pair n) k ⊆ cells (diagonal n) k := reachMono (pair n) (Nat.le_succ k)
  have e := LightDeflection.Matter.momentStep b sub LightDeflection.Release.axis
  have g := LightDeflection.Matter.momentStep b (sub.trans cover) LightDeflection.Release.axis
  rw [fullMoment b cover,fullMoment b (sub.trans cover)] at g
  rw [fullMoment b sub] at e
  have same := e.symm.trans g
  rw [crossTerm,oddField,evenField,momentPair,live,driftSquare,driftSquare]
  exact congrArg (fun y : ℝ => 2 * (2 * y)) (mul_left_cancel₀ (by norm_num : (1/19:ℝ) ≠ 0) same)

/-- One exact v40.5 advance, expressed in the two committed layers. -/
def predicted (n : ℕ) (a s : ℝ) (k : ℕ) : Area :=
  W (advance (1/19) (q n a s k) (q n a s (k+1)))

def varianceCost (D : Patch) (f g : Area) := LightDeflection.PairReflection.cost D (f-g) * LightDeflection.PairReflection.cost D (f+g)

theorem polarization_bound (D : Patch) (f g : Area) :
    (361 * (LightDeflection.PairReflection.pairing D f f - LightDeflection.PairReflection.pairing D g g))^2 ≤ varianceCost D f g := by
  have pol : LightDeflection.PairReflection.pairing D (f-g) (f+g) = LightDeflection.PairReflection.pairing D f f - LightDeflection.PairReflection.pairing D g g := by
    rw [splitPlus,splitLeft,splitLeft,LightDeflection.PairReflection.symmetric D g f]
    ring
  rw [← pol]
  exact squarePrice (costPos _ _) (costPos _ _) fun _ h => LightDeflection.PairReflection.price _ _ _ h

theorem continuation_bound (n : ℕ) {s : ℝ} (h : Bath (history s)) (a : ℝ) (k : ℕ) (z : ℂ) :
    (361 * ((crossTerm n a s (k+1) - Complex.normSq z * crossTerm n a s k)/2))^2 ≤
      varianceCost (cells (diagonal n) (k+1)) (predicted n a s k) (scaled z (live n a s k)) := by
  have eq : predicted n a s k = live n a s (k+1) := by
    unfold predicted live
    rw [← forced (dressed_pair n a h).body k]
  have w := polarization_bound (cells (diagonal n) (k+1))
    (predicted n a s k) (scaled z (live n a s k))
  rw [scaled_pair,eq] at w
  rw [enlarge n h a k,crossTerm,oddField,evenField,momentPair,eq]
  convert w using 1
  ring

/-- Only an incomplete inward rebound needs a field estimate.
The complex multiplier is for comparison only. -/
def Protected (n : ℕ) (a s : ℝ) : Prop :=
  ∀ k, 0 < crossTerm n a s k → crossTerm n a s k < debt (crossTerm n a s) k →
    ∃ z : ℂ, varianceCost (cells (diagonal n) (k+1)) (predicted n a s k)
      (scaled z (live n a s k)) ≤ (361 * (Complex.normSq z * crossTerm n a s k / 2))^2

theorem protected_advances (n : ℕ) {a s : ℝ} (h : Bath (history s))
    (v : Verdict (track n a s) (crossTerm n a s)) (guarded : Protected n a s) :
    Advances (track n a s) := by
  apply v.2.2.2.2.2.1.mpr
  intro k pos low
  obtain ⟨z,b⟩ := guarded k pos low
  have cmp := sq_le_sq.mp ((continuation_bound n h a k z).trans b)
  have plus := mul_nonneg (Complex.normSq_nonneg z) pos.le
  rw [abs_of_nonneg (by positivity : 0 ≤ 361 * (Complex.normSq z * crossTerm n a s k / 2))] at cmp
  linarith only [(abs_le.mp cmp).1]

end Cycles
end LeanNewton.Weak.Drift
end
