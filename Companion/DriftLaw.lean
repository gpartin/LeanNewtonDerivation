import Companion.CycleCapacity
noncomputable section
namespace LeanNewton.Weak.Drift
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
open Certificate.Cert
set_option maxHeartbeats 1600000
namespace Secular

/-- All windows receive the same allowance B for an unfinished oscillation.
Positive v is meaningful on an unbounded clock. X can be position or speed. -/
def LowerRate (X T : ℕ → ℝ) (v B : ℝ) : Prop :=
  ∀ i j, i ≤ j → v * (T j - T i) - B ≤ X j - X i

/-- A bounded oscillatory component. A proof may supply any formula
for f on the current state. The constructor in the converse is noncomputable. -/
def Corrected (J τ : ℕ → ℝ) (v B : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ B) ∧
    ∀ i, v * τ i + f (i+1) - f i ≤ J i

/-- Sharp with the SAME B in both directions. An arbitrarily large
number of reversals is allowed, with no assumption of a period. -/
theorem rate_iff {X T J τ : ℕ → ℝ} (v B : ℝ)
    (dj : ∀ i, J i = X (i+1) - X i) (dt : ∀ i, T (i+1) = T i + τ i) :
    LowerRate X T v B ↔ Corrected J τ v B := by
  constructor
  · intro law
    let loss (i : ℕ) := {d : ℝ | ∃ j, i ≤ j ∧ d = v * (T j - T i) - (X j - X i)}
    have zero (i) : 0 ∈ loss i := ⟨i, le_rfl, by ring⟩
    have cap (i) : B ∈ upperBounds (loss i) := by
      rintro _ ⟨j,h,rfl⟩
      linarith only [law i j h]
    have ub (i) : BddAbove (loss i) := ⟨B, cap i⟩
    refine ⟨fun i => sSup (loss i), fun i =>
      ⟨le_csSup (ub i) (zero i), csSup_le ⟨0,zero i⟩ (cap i)⟩, ?_⟩
    intro i
    have claim : sSup (loss (i+1)) ≤ sSup (loss i) + J i - v * τ i := by
      apply csSup_le ⟨0,zero _⟩
      rintro _ ⟨j,h,rfl⟩
      have a := le_csSup (ub i) (show v * (T j - T i) - (X j - X i) ∈ loss i from
        ⟨j, Nat.le_of_succ_le h,rfl⟩)
      rw [dt i,dj i]
      linarith only [a]
    linarith only [claim]
  · rintro ⟨f,b,step⟩ i j h
    have mono : Monotone (fun k => X k - v * T k - f k) := by
      apply monotone_nat_of_le_succ
      intro k
      have hk := step k
      rw [dj k] at hk
      rw [dt k]
      linarith only [hk]
    have d : X i - v * T i - f i ≤ X j - v * T j - f j := mono h
    linarith only [d,(b i).2,(b j).1]

/-- One invariant proof suffices. Neither the invariant nor the correcting
function is used in the field evolution. -/
theorem invariant {S : Type*} {F : S → S} {P : S → Prop} {z : ℕ → S}
    (init : P (z 0)) (advance : ∀ i, z (i+1) = F (z i))
    (closed : ∀ y, P y → P (F y)) (j t f : S → ℝ) (v B : ℝ)
    (bound : ∀ y, P y → 0 ≤ f y ∧ f y ≤ B)
    (localLaw : ∀ y, P y → v * t y + f (F y) - f y ≤ j y) :
    Corrected (j ∘ z) (t ∘ z) v B := by
  have ok (i) : P (z i) := by
    induction i with
    | zero => exact init
    | succ i ih => rw [advance]; exact closed _ ih
  refine ⟨fun i => f (z i), fun i => bound _ (ok i), fun i => ?_⟩
  simp only [Function.comp_apply, advance]
  exact localLaw _ (ok i)

def time (n : ℕ) (a s : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, tick n a s (i+2)

def flow (n : ℕ) (a s : ℝ) (i : ℕ) :=
  crossTerm n a s (i+1) / (152 * After.load n s)

theorem flow_eq (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a : ℝ) (i : ℕ) :
    flow n a s i = track n a s (i+2) - track n a s (i+1) := by
  rw [flow,Cycles.live_step n h u]
  exact mul_div_cancel_left₀ _ (by positivity)

/-- The current is measured on the full live field, including material
outside the original pair. Time zero here is position layer one. -/
theorem motion_rule (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a v B : ℝ) :
    LowerRate (fun i => track n a s (i+1)) (time n a s) v B ↔
      Corrected (flow n a s) (fun i => tick n a s (i+2)) v B :=
  rate_iff v B (flow_eq n h u a) (fun i => Finset.sum_range_succ _ i)

/-- An acceleration test uses changes of current per tick. A constant
inward current alone cannot certify a positive mean acceleration. -/
theorem acceleration_rule (n : ℕ) {s : ℝ} (h : Bath (history s)) (u : 0 < After.load n s)
    (a g B : ℝ) (clock : ∀ i, 0 < tick n a s (i+2)) :
    LowerRate (fun i => After.speed n a s (i+1)) (fun i => time n a s (i+1)) g B ↔
      Corrected (fun i => flow n a s (i+1) / tick n a s (i+3) -
        flow n a s i / tick n a s (i+2)) (fun i => tick n a s (i+3)) g B ∧
        ∀ i, 0 < time n a s (i+2) - time n a s (i+1) := by
  have step (i) : time n a s (i+2) = time n a s (i+1) + tick n a s (i+3) :=
    Finset.sum_range_succ _ (i+1)
  have pos (i) : 0 < time n a s (i+2) - time n a s (i+1) := by
    rw [step,add_sub_cancel_left]
    exact clock (i+1)
  rw [and_iff_left pos]
  refine rate_iff g B ?_ step
  intro i
  rw [flow_eq n h u,flow_eq n h u]
  rfl

end Secular
end LeanNewton.Weak.Drift
end
