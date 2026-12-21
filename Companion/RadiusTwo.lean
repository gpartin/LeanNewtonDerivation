import Companion.NativeSum
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

def spread (l : List P) : List P :=
  (l ++ l.flatMap (fun p => List.ofFn (shift p))).dedup

def radiusTwo := spread (spread [outerPoint,origin])

theorem spread_map (n : ℕ) (l : List P) :
    ((spread l).map (loc n)).toFinset = expand (l.map (loc n)).toFinset := by
  ext i
  simp only [spread,List.mem_toFinset,List.mem_map,List.mem_dedup,List.mem_append,
    List.mem_flatMap,List.mem_ofFn,expand,Finset.mem_union,
    Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨p,h,rfl⟩
    rcases h with b | ⟨j,hj,d,rfl⟩
    · exact Or.inl ⟨p,b,rfl⟩
    exact Or.inr ⟨_,⟨j,hj,rfl⟩,d,loc_step n j d⟩
  · rintro (⟨p,h,rfl⟩ | ⟨_,⟨j,hj,rfl⟩,d,rfl⟩)
    · exact ⟨p,Or.inl h,rfl⟩
    exact ⟨_,Or.inr ⟨j,hj,d,rfl⟩,(loc_step n j d).symm⟩

theorem radius_map (n : ℕ) :
    (radiusTwo.map (loc n)).toFinset = reach (pair n) 2 := by
  rw [radiusTwo,spread_map,spread_map]
  simp only [List.map_cons,List.map_nil,loc_far,loc_zero,List.toFinset_cons,List.toFinset_nil]
  rfl

def twoSide := bounds.map coords ++ (bounds.map coords).map rf
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem checked_sites :
    radiusTwo.length = 126 ∧ twoSide.length = 110 ∧ twoSide.Nodup ∧
    radiusTwo.all (fun p => decide (p ∈ twoSide ∨ rf p = p)) = true ∧
    twoSide.all (fun p => decide (p ∈ radiusTwo ∧ rf p ≠ p)) = true := by
  decide +kernel

def atPoint (n : ℕ) (p : P) := ∑ d, directed n 3 (loc n p) d

theorem third_exact (n : ℕ) :
    layerRate n 3 = 2 * (radiusTwo.map (atPoint n)).sum := by
  have h : radiusTwo.Nodup := List.nodup_dedup _
  rw [native_sum,show 3-1 = (2:ℕ) by decide,← radius_map,
    List.sum_toFinset _ (h.map (loc_inj n)),List.map_map]
  rfl

end Drift.Certificate
end LeanNewton.Weak
end
