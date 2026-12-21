import Companion.JetSeeds
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

namespace Jet

def radial (a : Jet) (k : ℝ) : Jet := ⟨a.val,(k:ℂ)*a.slope⟩

/-- A constant value plus a first variation proportional to the Green
kernel drops out of the full directed spring away from the source. -/
theorem remove_radial (i : CubicSite) (hi : i ≠ 0) (a : Jet) (f : CubicSite → Jet) :
    L (fun j => (f j).sub (a.radial (ker j))) i = L f i := by
  have e : (∑ d, c19Weight d * (ker i-ker (nb i d))) = 0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Flyby.Carrier.total]
    change rawL c19SliceKernel i = 0
    rw [raw_identity,c19_slice_kernel_fundamental,ite_eq_right hi,mul_zero]
  have h : (∑ d, (c19Weight d:ℂ)*(((ker i:ℂ)-ker (nb i d))*a.slope)) = 0 := by
    have u := congrArg (fun x : ℝ => (x:ℂ)*a.slope) e
    simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
      Finset.sum_mul,Complex.ofReal_zero,zero_mul,mul_assoc] using u
  unfold L
  apply congrArg₂ Jet.mk
  · simp [sub,radial]
  · conv => rhs; rw [← sub_zero (∑ d, _),← h,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [sub,radial]
    ring

theorem prod_radial (a b : Jet) (k : ℝ) :
    (a.radial k).times (b.radial k) = (a.times b).radial k := by
  simp only [times,radial,mul_add,mul_assoc]
  congr 2
  ring

theorem well_radial (a b : Jet) (k : ℝ) :
    well (a.radial k) (b.radial k) = (well a b).radial k := by
  have eq (z w : ℂ) : ns z ((k:ℂ)*w) = k*ns z w := by
    simp [ns]; ring
  simp only [well,radial,eq,← Complex.ofReal_mul]
  congr 2
  ring

end Jet

def bath2 := (secondSeed 0 1).c
def bath3 :=
  let b := secondSeed 0 1
  let m := Jet.well b.p b.c
  ((b.c.scale 2).sub (firstSeed 1).c).plus (((m.scale (-1)).times b.c).scale (1/361))

theorem bath2_eq (k : ℝ) : bath2.radial k = (secondSeed 0 k).c := by
  simp [bath2,Jet.radial,secondSeed]

theorem bath3_eq (k : ℝ) :
    bath3.radial k =
      let b := secondSeed 0 k
      let m := Jet.well b.p b.c
      ((b.c.scale 2).sub (firstSeed k).c).plus (((m.scale (-1)).times b.c).scale (1/361)) := by
  have p : (secondSeed 0 k).p = (secondSeed 0 1).p.radial k := by
    simp [secondSeed,Jet.radial]
  have c : (firstSeed k).c = (firstSeed 1).c.radial k := by
    simp [firstSeed,Jet.radial]
  dsimp only
  rw [p,← bath2_eq,c,Jet.well_radial]
  unfold bath2 bath3
  simp only [Jet.plus,Jet.sub,Jet.radial,Jet.scale,Jet.times]
  congr 1
  ring

theorem remove_bath (n : ℕ) (hn : 3 ≤ n) (i : CubicSite) (m : i ∈ reach (pair n) 2) :
    (Jet.L (fun j => ((jets n 1 j).c).sub (bath2.radial (ker j))) i =
      Jet.L (fun j => (jets n 1 j).c) i) ∧
    (Jet.L (fun j => ((jets n 2 j).c).sub (bath3.radial (ker j))) i =
      Jet.L (fun j => (jets n 2 j).c) i) :=
  ⟨Jet.remove_radial i (away n hn i m) _ _,Jet.remove_radial i (away n hn i m) _ _⟩

end Drift.Certificate
end LeanNewton.Weak
end
