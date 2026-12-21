import Companion.FourthTable
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

abbrev P := ℤ × ℤ × ℤ
def loc (n : ℕ) (p : P) : CubicSite :=
  ![home n 0+p.1, home n 1+p.2.1, home n 2+p.2.2]
def origin : P := (0,0,0)
def outerPoint : P := (0,1,-1)
def rf (p : P) : P := (p.1,p.2.2+1,p.2.1-1)
def shift (p : P) (d : C19Neighbor) : P :=
  (p.1+c19Coord 0 d,p.2.1+c19Coord 1 d,p.2.2+c19Coord 2 d)
def coords (e : Entry) : P := (e.x,e.y,e.z)
def slice3 := bounds.filter (fun e => e.lo3 != 0)
def front := slice3.map coords
def both := front ++ front.map rf

theorem loc_inj (n : ℕ) : Function.Injective (loc n) := by
  intro p q e
  have a := congrFun e 0
  have b := congrFun e 1
  have c := congrFun e 2
  simp [loc] at a b c
  exact Prod.ext a (Prod.ext b c)

theorem loc_zero (n : ℕ) : loc n origin = home n := by
  funext i; fin_cases i <;> simp [loc,origin]

theorem loc_flip (n : ℕ) (p : P) : loc n (rf p) = flip n (loc n p) := by
  funext i
  fin_cases i <;> simp [loc,rf,flip,mirror,mid,lateral] <;> omega

theorem loc_far (n : ℕ) : loc n outerPoint = far n := by
  change loc n (rf origin) = flip n (home n)
  rw [loc_flip,loc_zero]

theorem loc_step (n : ℕ) (p : P) (d : C19Neighbor) :
    nb (loc n p) d = loc n (shift p d) := by
  funext i
  rw [stepAt]
  fin_cases i <;> simp [loc,shift,add_assoc]

theorem layer_two (n : ℕ) (hn : 2 ≤ n) :
    layerRate n 2 = ∑ i ∈ region n, term n i := by
  have a := HasDerivAt.fun_sum (u:=region n) fun i _ =>
    HasDerivAt.fun_sum (u:=Finset.univ) fun d _ => oriented n hn i d
  rw [pair_total] at a
  have y : HasDerivAt (fun s => unitFlow n s 0 2) ((∑ i ∈ region n, term n i)/722) 0 := a
  exact (div_left_inj₀ (by norm_num : (722:ℝ) ≠ 0)).mp
    ((layer_derivative n (by omega) 2).unique y)

private theorem cover :
    origin ∈ both ∧ outerPoint ∈ both ∧
    ∀ d : C19Neighbor, (shift origin d ∈ both ∨ rf (shift origin d) = shift origin d) ∧
      (shift outerPoint d ∈ both ∨ rf (shift outerPoint d) = shift outerPoint d) := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d
  fin_cases d <;> decide +kernel

private theorem off (n : ℕ) (i : CubicSite) (m : i ∉ expand (pair n)) :
    term n i = 0 := by
  rw [term,reflected_grad,sector_eq,show mask n i = 0 by simp [mask,tag,smaller m],
    out_count m]
  have z : nbr (fun j => mask n j * gap n j) i = 0 := by
    simp [nbr,mask,tag,around m]
  rw [z,change_split,wing_change]
  simp [cost,skew]

private theorem missing (n : ℕ) (i : CubicSite)
    (m : i ∉ (both.map (loc n)).toFinset) : term n i = 0 := by
  by_cases x : i ∈ expand (pair n)
  · have given (p : P) (e : p ∈ both) : loc n p ≠ i := by
      intro eq
      exact m (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,e,eq⟩))
    have fix : flip n i = i := by
      rcases Finset.mem_union.mp x with t|t
      · change i ∈ ({far n,home n} : Patch) at t
        simp only [Finset.mem_insert,Finset.mem_singleton] at t
        rcases t with t|t
        · exact (given _ cover.2.1 ((loc_far n).trans t.symm)).elim
        · exact (given _ cover.1 ((loc_zero n).trans t.symm)).elim
      obtain ⟨j,hj,y⟩ := Finset.mem_biUnion.mp t
      obtain ⟨d,_,hd⟩ := Finset.mem_image.mp y
      have claim (p : P) (e : loc n p = j)
          (h : shift p d ∈ both ∨ rf (shift p d) = shift p d) : flip n i = i := by
        have a : loc n (shift p d) = i := by rw [← loc_step,e,hd]
        rcases h with r|r
        · exact (given _ r a).elim
        rw [← a,← loc_flip,r]
      change j ∈ ({far n,home n} : Patch) at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with e|e
      · exact claim _ ((loc_far n).trans e.symm) (cover.2.2 d).2
      exact claim _ ((loc_zero n).trans e.symm) (cover.2.2 d).1
    simp [term,oddG,fix,cost,skew]
  exact off n i x

theorem folded (n : ℕ) (hn : 2 ≤ n) :
    layerRate n 2 = (slice3.map (fun e => 2*term n (site n e))).sum := by
  let T := (both.map (loc n)).toFinset
  have a : (∑ i ∈ region n, term n i) = ∑ i ∈ T, term n i := by
    calc
      _ = ∑ i ∈ region n ∪ T, term n i := Finset.sum_subset Finset.subset_union_left
        (fun i _ h => off n i (fun v => h (in_region v)))
      _ = _ := (Finset.sum_subset Finset.subset_union_right (fun i _ h => missing n i h)).symm
  have nodup : both.Nodup := by decide +kernel
  rw [layer_two n hn,a,List.sum_toFinset _ (nodup.map (loc_inj n))]
  simp only [both,front,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    loc_flip,odd_eq,two_mul,List.sum_map_add]
  rfl

theorem short_column (n : ℕ) :
    column n Entry.lo3 bounds = column n Entry.lo3 slice3 := by
  suffices h : ∀ l, column n Entry.lo3 l =
      column n Entry.lo3 (l.filter (fun e => e.lo3 != 0)) from h bounds
  intro l
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases b : e.lo3 = 0 <;> simp [column,b] at ih ⊢ <;> exact ih

end Drift.Certificate
end LeanNewton.Weak
end
