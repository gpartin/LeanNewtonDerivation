import Companion.AdvanceJet
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

open private regular_response from Companion.Fourth

def seed (x : ℝ → Q) (i : CubicSite) : Quad :=
  ⟨Jet.atZero (fun s => (x s).psi i 2), Jet.atZero (fun s => (x s).chi i 2),
   Jet.atZero (fun s => (x s).chi i 0), Jet.atZero (fun s => (x s).psi i 0)⟩

theorem seed_tracks (x : ℝ → Q) (h : regular x) (i : CubicSite) :
    (seed x i).tracks x i :=
  ⟨⟨rfl,(h.2 i 2).hasDerivAt⟩,⟨rfl,(h.1 i 2).hasDerivAt⟩,
    ⟨rfl,(h.1 i 0).hasDerivAt⟩,⟨rfl,(h.2 i 0).hasDerivAt⟩⟩

def jets (n : ℕ) : ℕ → CubicSite → Quad
  | 0 => seed (fun s => history s 1)
  | 1 => seed (fun s => middle (pair n) s 1)
  | k+2 => advanceJet (jets n k) (jets n (k+1))

theorem jets_track (n : ℕ) (hn : 0 < n) (k : ℕ) (i : CubicSite) :
    (jets n k i).tracks (fun s => responseState n s 0 k) i := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero => exact seed_tracks _ (regular_response n hn 0) i
  | one => exact seed_tracks _ (regular_response n hn 1) i
  | more k hx hy => exact advance_tracks hx hy i

def localRate (n k : ℕ) (i : CubicSite) :=
  ∑ d, c19Weight d * rel i (nb i d) *
    skew (jets n k i).area.slope (jets n k (nb i d)).area.val

theorem directed_sum (n : ℕ) (hn : 0 < n) (k : ℕ) (i : CubicSite) :
    (∑ d, directed n k i d) = localRate n k i := by
  have t (j) : Jet.atZero (component n k j 1) = (jets n k j).area :=
    (Quad.area_tracks (jets_track n hn k j)).eq
  unfold localRate
  apply Finset.sum_congr rfl
  intro d _
  rw [← t,← t]
  rfl

theorem third_formula (n : ℕ) (hn : 0 < n) :
    layerRate n 3 = 2 * (radiusTwo.map (fun p => localRate n 3 (loc n p))).sum := by
  rw [third_exact]
  have e : atPoint n = fun p => localRate n 3 (loc n p) := by
    funext p
    exact directed_sum n hn 3 _
  rw [e]

end Drift.Certificate
end LeanNewton.Weak
end
