import Companion.FoldSupport
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

def wt (d : C19Neighbor) : ℤ := if d.val < 6 then 2 else 1
def jump (d : C19Neighbor) : ℤ := c19Coord 1 d - c19Coord 2 d
def fixed (p : P) : Prop := p = origin ∨ p = outerPoint
instance (p : P) : Decidable (fixed p) := by unfold fixed; infer_instance

def hitsZ (p : P) : ℤ :=
  (List.ofFn fun d => if fixed (shift p d) then wt d else 0).sum

theorem weightZ (d : C19Neighbor) : c19Weight d = (wt d : ℝ) := by
  simp [c19Weight,wt,apply_ite Int.cast]

theorem hitZ (n : ℕ) (p : P) : count n (loc n p) = (hitsZ p:ℝ) := by
  rw [hitsZ,List.sum_ofFn,Int.cast_sum]
  unfold count hits
  apply Finset.sum_congr rfl
  intro d _
  have eq : nb (loc n p) d ∈ pair n ↔ fixed (shift p d) := by
    rw [loc_step]
    change loc n (shift p d) ∈ ({far n,home n} : Patch) ↔ _
    rw [← loc_far,← loc_zero]
    simp [fixed,(loc_inj n).eq_iff,or_comm]
  by_cases b : fixed (shift p d) <;> simp [tag,eq,b,weightZ]

def channel (p : P) : ℤ := if fixed p then -1 else hitsZ p
def mw (p : P) (j : ℤ) (d : C19Neighbor) : ℤ :=
  if channel (shift p d) = j then wt d * jump d else 0
def mom (p : P) (j : ℤ) := (List.ofFn (mw p j)).sum
def allowed (p : P) : Prop := ∀ d : C19Neighbor,
    channel (shift p d) ∈ ([-1,0,1,2,4] : List ℤ)
def proj (x : ℂ) (a b c d : ℝ) :=
  a * skew x (inner 1) + b * skew x (outerUnit 1) +
    c * 2 * skew x (outerUnit 2) + d * 4 * skew x (outerUnit 4)

theorem moment_cost (n : ℕ) (p : P) (h : allowed p) (x : ℂ) :
    cost n (loc n p) x =
      proj x (mom p (-1)) (mom p 1) (mom p 2) (mom p 4) := by
  simp only [proj,mom,List.sum_ofFn,Int.cast_sum,Finset.sum_mul,← Finset.sum_add_distrib,cost]
  apply Finset.sum_congr rfl
  intro d _
  have e : rel (loc n p) (nb (loc n p) d) = (jump d:ℝ) := by
    simp [jump,rel,lateral,stepAt]; ring
  rw [e,weightZ,loc_step]
  have mem : loc n (shift p d) ∈ pair n ↔ fixed (shift p d) := by
    change loc n (shift p d) ∈ ({far n,home n} : Patch) ↔ _
    rw [← loc_far,← loc_zero]
    simp [fixed,(loc_inj n).eq_iff,or_comm]
  by_cases m : fixed (shift p d)
  · rw [core_image n (mem.mpr m)]
    simp [mw,channel,m]
  rw [imageAt,ite_eq_right (mt mem.mp m),show hits (pair n) (loc n (shift p d)) =
      (hitsZ (shift p d):ℝ) from hitZ n _]
  have t := h d
  simp [channel,m] at t
  have hn : 0 ≤ (hitsZ (shift p d) : ℝ) := by rw [← hitZ n]; exact (hit_bounds n _).1
  have nz : hitsZ (shift p d) ≠ -1 := by exact_mod_cast (show (hitsZ (shift p d):ℝ) ≠ -1 by linarith)
  rcases t with f|f|f|f|f
  · exact (nz f).elim
  all_goals norm_num [mw,channel,m,f,skew,Complex.mul_im,Complex.mul_re]
  all_goals ring

theorem sector_near (n : ℕ) (p : P) (le : p.2.1 ≤ p.2.2) (nz : p ≠ origin) :
    mask n (loc n p) = 0 ∧ sector n (loc n p) = -count n (loc n p) * G n := by
  have a : loc n p ≠ home n := by rw [← loc_zero]; exact (loc_inj n).ne nz
  have b : loc n p ≠ far n := by
    rw [← loc_far]; apply (loc_inj n).ne; intro t; subst p; norm_num [outerPoint] at le
  have mi : loc n p ∉ pair n := by change loc n p ∉ ({far n,home n} : Patch); simp [a,b]
  have m : mask n (loc n p) = 0 := by simp [mask,tag,mi]
  refine ⟨m,?_⟩
  rw [sector_eq,m, mul_zero,zero_mul,zero_sub,neg_mul]
  congr 1
  unfold nbr count hits
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  by_cases k : nb (loc n p) d ∈ pair n
  · have e : nb (loc n p) d = home n := by
      change nb (loc n p) d ∈ ({far n,home n} : Patch) at k
      simp only [Finset.mem_insert,Finset.mem_singleton] at k
      refine k.resolve_left (fun v => ?_)
      have y : lateral (nb (loc n p) d) = lateral (far n) := congrArg lateral v
      have z : d = 16 := by
        by_contra hd
        have t := (show ∀ d : C19Neighbor, d ≠ 16 → c19Coord 1 d-c19Coord 2 d ≤ 1 by decide) d hd
        simp [lateral,far,outward,mirror,stepAt,loc] at y
        omega
      subst d
      have l : nb (loc n p) 16 = nb (home n) 16 := by
        rw [v]
        funext u; fin_cases u <;> simp [stepAt,far,outward,mirror,lateral,c19Coord] <;> ring
      apply a
      funext u
      have w := congrFun l u
      simp only [stepAt,add_left_inj] at w
      exact w
    rw [e]
    unfold mask G
    ring
  simp [mask,tag,k]

end Drift.Certificate
end LeanNewton.Weak
end
