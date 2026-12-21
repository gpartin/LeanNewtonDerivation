import Companion.PacketForce
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LeanNewton.Weak

/-- Sum over both currents on one common patch. -/
def region (n k : ℕ) := reach (pair n) (k+2)

def signal (n : ℕ) (a s : ℝ) (k : ℕ) :=
  h2 * total (region n k) (drive s (W (q n a s (k+1))))

def correction (n : ℕ) (a s : ℝ) (k : ℕ) :=
  total (region n k) (cost s (q n a s k) (q n a s (k+1))) +
  361 * sine * LightDeflection.Matter.drift (region n k) inwardChart (q n a s (k+1)) *
    (tick n a s (k+2) / tick n a s (k+1) - 1)

def scale (n : ℕ) (a s : ℝ) (k : ℕ) :=
  361 * sine * 19 * After.load n s * tick n a s (k+2)

private theorem ratio (x y t r m F E u : ℝ) (ht : 0 < t) (hr : 0 < r) (hm : 0 < m)
    (hu : 0 < u) (law : 361*u*(y-x) = F-E) :
    (1/19)*y/m/r - (1/19)*x/m/t =
      F / (361*u*19*m*r) - (E + 361*u*x*(r/t-1))/(361*u*19*m*r) := by
  field_simp
  linear_combination t * law

/-- Exact velocity change on the off-pair clock. The correction includes
the change of the clock itself between the two intervals. -/
theorem step (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (k : ℕ) (t : 0 < tick n a s (k+1)) (r : 0 < tick n a s (k+2)) :
    After.speed n a s (k+1) - After.speed n a s k =
      signal n a s k / scale n a s k - correction n a s k / scale n a s k := by
  have b := dressed_pair n a h
  have sub : reach (pair n) (k+1) ⊆ region n k := reachMono _ (Nat.le_succ _)
  have e := current_law s (q n a s k) (q n a s (k+1)) (live_inside b k sub)
  have upd : future (q n a s k) (q n a s (k+1)) = q n a s (k+2) := (forced b.body k).symm
  rw [upd] at e
  have dx (j : ℕ) (hj : reach (pair n) (j+1) ⊆ region n k) :
      After.speed n a s j = (1/19) *
        LightDeflection.Matter.drift (region n k) inwardChart (q n a s (j+1)) /
        After.load n s / tick n a s (j+1) := by
    unfold After.speed
    have eq : amount (pair n) (q n a s) (history s) = After.load n s := by
      unfold amount LightDeflection.Matter.moment
      change (∑ i ∈ pair n, 1 * weight n a s 0 i) = _
      rw [Weak.initial]
      rfl
    rw [← eq]
    exact congrArg (fun w : ℝ => w / tick n a s (j+1)) (bodyVelocity b hj inwardChart)
  rw [dx (k+1) (le_refl _),dx k sub]
  exact ratio _ _ _ _ _ _ _ _ t r u sine_pos e

def accumulated (n : ℕ) (a s : ℝ) (m N : ℕ) (F : ℕ → ℝ) :=
  ∑ l ∈ Finset.range N, F (m+l) / scale n a s (m+l)

/-- The two sides of the test use only the native fields. Both use
the same release, the same evolving detector and the complete exterior. -/
theorem window (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (m N : ℕ) (clock : ∀ l ≤ N, 0 < tick n a s (m+l+1)) :
    After.speed n a s (m+N) - After.speed n a s m =
      accumulated n a s m N (signal n a s) - accumulated n a s m N (correction n a s) := by
  unfold accumulated
  rw [← Finset.sum_sub_distrib]
  have eq := Finset.sum_range_sub (fun i => After.speed n a s (m+i)) N
  rw [Nat.add_zero] at eq
  rw [← eq]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [← Nat.add_assoc]
  exact step n h u a (m+i) (clock i lt.le) (by simpa only [← Nat.add_assoc] using clock (i+1) lt)

end LeanNewton.Packet
end
