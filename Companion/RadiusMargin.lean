import Companion.RadiusCache
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

/-- Last endpoint k+2 minus twice the first displacement. The initial
layer has zero current. Include each later current exactly once. -/
def netCol (q : P) : ℕ → C
  | 0 => (coeffR 0 q).neg
  | k+1 => (netCol q k).add (coeffR (k+1) q)

def netTable (qs : List P) : ℕ → Book C
  | 0 =>
    let t := pieces qs 0
    makeBook qs fun q => (calculate t q).neg
  | k+1 =>
    let prev := netTable qs k
    let t := pieces qs (k+1)
    makeBook qs fun q => (prev.get q).add (calculate t q)

def checkCols (R : ℕ) : Bool :=
  let qs := columns R
  let t := netTable qs R
  qs.all fun q => decide (0 ≤ (t.get q).im.l) &&
    decide (q ≠ origin ∨ 0 < (t.get q).im.l)

theorem netTable_eq (qs : List P) (q : P) (k : ℕ) : (netTable qs k).get q = netCol q k := by
  induction k with
  | zero => simp only [netTable,netCol,book_eq,pieces_eq]
  | succ k ih => simp only [netTable,netCol,book_eq,pieces_eq,ih]

theorem first_rate (n : ℕ) : rateSum n 2 = layerRate n 1 := by
  have z (i : CubicSite) (j : Fin 3) : component n 0 i j 0 = 0 := by
    change W (history 0 1) i j = 0
    rw [axialArea (gravityAxial 0 1 i)]
    rfl
  have w : layerRate n 0 = 0 := by simp [layerRate,bondRate,z]
  simp [rateSum,Finset.sum_range_succ,w]

theorem enclose_net {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R) :
    ∃ c : P → ℂ, (∀ q, (netCol q k).ok (c q)) ∧
    (assemble R n c).im = rateSum n (k+2) - 2 * rateSum n 2 := by
  induction k with
  | zero =>
    obtain ⟨c,h,e⟩ := enclose_rate hn 0 hk
    refine ⟨fun q => -c q,fun q => (h q).neg,?_⟩
    have y : assemble R n (fun q => -c q) = -assemble R n c := by
      simp [assemble,Finset.sum_neg_distrib]
    rw [y,Complex.neg_im,e,Nat.zero_add,Nat.zero_add,first_rate]
    ring
  | succ k ih =>
    obtain ⟨c,h,e⟩ := ih (by omega)
    obtain ⟨d,g,f⟩ := enclose_rate hn (k+1) hk
    refine ⟨fun q => c q + d q,fun q => (h q).add (g q),?_⟩
    have y : assemble R n (fun q => c q + d q) = assemble R n c + assemble R n d := by
      simp [assemble,add_mul,Finset.sum_add_distrib]
    have z : rateSum n (k+1+2) = rateSum n (k+2) + layerRate n (k+1+1) := by
      exact Finset.sum_range_succ _ _
    rw [y,Complex.add_im,e,f,z]
    ring

theorem basis_origin (R : ℕ) : origin ∈ basis R := by
  have z : loc 1 origin ∈ reach (pair 1) 0 := by
    rw [loc_zero]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
    ((domain 1 R _).mpr (reachMono (pair 1) (Nat.zero_le R) z)),le_rfl⟩

attribute [local irreducible] netCol coeffR
theorem score_from_check (n R : ℕ) (hn : R < n) (ok : checkCols R = true) :
    2 * rateSum n 2 < rateSum n (R+2) := by
  obtain ⟨c,h,e⟩ := enclose_net hn R le_rfl
  have signed (q : P) (hq : q ∈ basis R) : 0 ≤ (c q).im ∧ (q = origin → 0 < (c q).im) := by
    have mem : q ∈ columns R := by
      obtain ⟨x,y⟩ := Finset.mem_filter.mp hq
      exact List.mem_filter.mpr ⟨List.mem_toFinset.mp x,decide_eq_true y⟩
    unfold checkCols at ok
    have a := List.all_eq_true.mp ok q mem
    rw [Bool.and_eq_true] at a
    have b := of_decide_eq_true a.1
    have d := of_decide_eq_true a.2
    rw [netTable_eq] at b d
    have t := (h q).2.1
    have u : (0:ℝ) < ↑unit := by norm_num [unit]
    refine ⟨nonneg_of_mul_nonneg_left ((show (0:ℝ) ≤ ((netCol q R).im.l:ℝ) by exact_mod_cast b).trans t) u,?_⟩
    intro x
    have g : (0:ℝ) < ((netCol q R).im.l:ℝ) := by
      exact_mod_cast d.resolve_left (not_not.mpr x)
    exact pos_of_mul_pos_left (g.trans_le t) u.le
  have gp (q : P) (hq : q ∈ basis R) : 0 < gap n (loc n q) := by
    apply sub_pos.mpr
    apply greenOrder
    · have hh := exterior n (by omega)
      unfold mid home
      omega
    · have w := in_half hq
      simp [lateral,loc,mid]
      omega
  apply sub_pos.mp
  rw [← e,assemble,Complex.im_sum]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
  exact Finset.sum_pos' (fun q hq => mul_nonneg (signed q hq).1 (gp q hq).le)
    ⟨origin,basis_origin R,mul_pos ((signed _ (basis_origin R)).2 rfl) (gp _ (basis_origin R))⟩

end Drift.Certificate.Cert
end LeanNewton.Weak
end
