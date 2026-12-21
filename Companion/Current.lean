import Companion.Scale

noncomputable section
namespace LeanNewton.After
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000


theorem pair_flow {i j : CubicSite} (e : Link i j) (s t : ℝ) (k l : CubicSite) :
    flow (third {i,j} s 0) k l = gain * flow (middle {i,j} s t) k l := by
  have p := leading_in {i,j} s i j 15 rfl e.near (by norm_num [c19Weight])
  have q := leading_in {i,j} s j i (c19Reverse 15) (Finset.pair_comm _ _)
    (by rw [← e.near,reverseSite]) (by rw [weightBack]; norm_num [c19Weight])
  have diag (x : Q) (m : CubicSite) : flow x m m = 0 := by
    have h := flowRev x m m
    linarith
  have cross : flow (third {i,j} s 0) i j = gain * flow (middle {i,j} s t) i j := by
    simp [flowArea,p,q,mid_area,Fin.sum_univ_succ,gain]
    ring
  by_cases a : k ∈ ({i,j} : Patch)
  · by_cases b : l ∈ ({i,j} : Patch)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at a b
      rcases a with a|a <;> rcases b with b|b <;> rw [a,b]
      · simp only [diag,mul_zero]
      · exact cross
      · rw [flowRev _ i j,flowRev _ i j,cross,mul_neg]
      · simp only [diag,mul_zero]
    · simp [flowArea,leading_out _ _ b,mid_area,b,Fin.sum_univ_succ]
  · simp [flowArea,leading_out _ _ a,mid_area,a,Fin.sum_univ_succ]

theorem drift_limit {i j : CubicSite} (e : Link i j) (s t : ℝ) (D : Patch) (u : Shape) :
    LightDeflection.Matter.drift D u (third {i,j} s 0) =
      gain * LightDeflection.Matter.drift D u (middle {i,j} s t) := by
  unfold LightDeflection.Matter.drift
  simp only [Finset.mul_sum,pair_flow e s t]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro d _
  ring


private theorem continuous_density {c : ℝ → C3} (h : ∀ k, Continuous (fun t => c t k)) :
    Continuous (fun t => density (c t)) := by
  unfold density
  exact continuous_finsetSum _ (fun k _ => Complex.continuous_normSq.comp (h k))

private theorem continuous_adj {c : ℝ → C3} (h : ∀ k, Continuous (fun t => c t k))
    (z : C3) (k : Fin 3) : Continuous (fun t => adj (c t) z k) := by
  fin_cases k <;> simp [adj] <;> fun_prop

private theorem rows (x y p z : C3) (c l : ℝ → C3) (k : Fin 3)
    (hc : ∀ j, Continuous (fun t => c t j)) (hl : Continuous (fun t => l t k)) :
    Continuous (fun t => pRow t x p (c t) z k) ∧
    Continuous (fun t => cRow t y p (c t) z (l t) k) := by
  have hd := continuous_density hc
  have ha := continuous_adj hc z k
  constructor
  · unfold pRow; fun_prop
  · unfold cRow; fun_prop

theorem continuous_row (A : Patch) (s : ℝ) (i : CubicSite) (k : Fin 3) :
    Continuous (fun t => (third A s t).psi i k) ∧
    Continuous (fun t => (third A s t).chi i k) := by
  have c (j : CubicSite) (l : Fin 3) : Continuous (fun t => (middle A s t).chi j l) := by
    fin_cases l
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.mul continuous_const
  have z (t : ℝ) : W (middle A s t) = W (middle A s 0) := by
    funext j; rw [mid_area,mid_area]
  have l : Continuous (fun t => lap (middle A s t).chi i k) := by
    unfold lap scalarC19Laplacian
    exact continuous_finsetSum _ (fun d _ => continuous_const.mul ((c i k).sub (c (nb i d) k)))
  simp only [third,scaledStep,z]
  exact rows ((history s 1).psi i) ((history s 1).chi i) ((middle A s 0).psi i)
    (lap (W (middle A s 0)) i) (fun t => (middle A s t).chi i)
    (fun t => lap (middle A s t).chi i) k (c i) l

theorem continuous_drift (A : Patch) (s : ℝ) (D : Patch) (u : Shape) :
    Continuous (fun t => LightDeflection.Matter.drift D u (third A s t)) := by
  have a (i k) := (continuous_row A s i k).1
  have b (i k) := (continuous_row A s i k).2
  have f (i : CubicSite) (k : Fin 3) : Continuous (fun t => W (third A s t) i k) := by
    fin_cases k <;> simp [W,wedge] <;> fun_prop
  simp only [LightDeflection.Matter.drift,flowArea]
  fun_prop

end LeanNewton.After
end
