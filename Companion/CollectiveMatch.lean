import Companion.CollectiveNative
noncomputable section
namespace LeanNewton.Collective
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.Weak
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

private theorem lapEq {f g : CubicSite → ℂ} {i : CubicSite} (u : f i = g i)
    (h : ∀ d, f (nb i d) = g (nb i d)) :
    scalarC19Laplacian infiniteGeometry f i = scalarC19Laplacian infiniteGeometry g i := by
  apply Finset.sum_congr rfl
  intro d _
  rw [u,h d]

private theorem massEq {A : Patch} {s : ℝ} {k : ℕ} {i : CubicSite}
    (h : Bath (history s)) (hi : i ≠ 0)
    (d : ‖(history s k).chi i 2‖ = rad s i ∧ ‖(history s k).psi i 2‖^2 = pop s i) :
    let y := state A s 0 k
    mass 0 (y.chi i) + mass 0 (y.psi i) = LightDeflection.Matter.load i s ∧
    mass 0 (y.psi i) + 3*(mass 0 (y.chi i)-361)^5/19^8 = K := by
  obtain ⟨p,c⟩ := longitudinal A h k i
  rw [← clockMatch] at c
  dsimp only
  simp only [mass,p,axialP,c,zero_mul,zero_add,Complex.normSq_eq_norm_sq,d.1,d.2]
  refine ⟨rfl,?_⟩
  rw [pop,population,show FlatClock.L c19SliceKernel i = _ from c19_slice_kernel_fundamental i]
  norm_num [hi,rad,w]

private theorem nextMatch {A : Patch} {s : ℝ} {k : ℕ} {i : CubicSite}
    (h : Bath (history s)) (hi : i ≠ 0)
    (d : ‖(history s (k+1)).chi i 2‖ = rad s i ∧ ‖(history s (k+1)).psi i 2‖^2 = pop s i)
    (rot : tuned i s ^ (k+2) =
      ↑(2*LightDeflection.Matter.turn i s) * tuned i s ^ (k+1) - tuned i s ^ k)
    (u : Matches A s k i) (v : Matches A s (k+1) i)
    (b : ∀ l, Matches A s (k+1) (nb i l)) : Matches A s (k+2) i := by
  let y := state A s 0 (k+1)
  have r : lap (W y) i 1 = forcing E V (k+1) i s := by
    have eq := lapEq (f:=fun j => W y j 1)
      (g:=fun j => sheet (k+1) s j + LightDeflection.Matter.correction E V (k+1) j s)
      (wedgeMatch h v).1 (fun l => (wedgeMatch h (b l)).1)
    refine eq.trans ?_
    unfold forcing sheetLap stencil scalarC19Laplacian
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have t : lap (W y) i 2 = 0 := by
    have eq := lapEq (f:=fun j => W y j 2) (g:=fun _ => 0) (wedgeMatch h v).2
      (fun l => (wedgeMatch h (b l)).2)
    exact eq.trans (by simp [scalarC19Laplacian])
  have j : lap y.chi i 0 = stencil (V (k+1)) i s :=
    lapEq (f:=fun j => y.chi j 0) (g:=fun j => V (k+1) j s) v.2.1 (fun l => (b l).2.1)
  have z : lap y.chi i 1 = 0 := by
    have eq := lapEq (f:=fun j => y.chi j 1) (g:=fun _ => 0) v.2.2.2 (fun l => (b l).2.2.2)
    exact eq.trans (by simp [scalarC19Laplacian])
  obtain ⟨m,c⟩ := massEq (A:=A) h hi d
  obtain ⟨p,q⟩ := longitudinal A h (k+1) i
  obtain ⟨a₀,b₀,c₀,d₀⟩ := u
  obtain ⟨a₁,b₁,c₁,d₁⟩ := v
  dsimp only [y] at r t j z
  unfold Matches
  rw [state,rot,(matched A).matter k i hi s,(matched A).cloud k i hi s]
  simp only [rows,m,c]
  simp [twist,r,t,j,z,a₀,b₀,c₀,d₀,a₁,b₁,c₁,d₁,p,q,
    LightDeflection.Matter.turn,H]
  constructor <;> ring

theorem nativeMatch (A : Patch) (k : ℕ) (i : CubicSite) (hi : safe A k i) :
    ∀ᶠ s : ℝ in 𝓝 0, Matches A s k i := by
  induction k using Nat.twoStepInduction generalizing i with
  | zero =>
    have g := hi.1
    filter_upwards with s
    obtain ⟨u,v,_⟩ := gravityAxial s 0 i
    simp [Matches,state,initial,g,u,v,E,V,extendPair]
  | one =>
    have g := hi.1.1
    filter_upwards with s
    obtain ⟨u,v,_⟩ := gravityAxial s 1 i
    simp [Matches,state,initial,g,u,v,E,V,extendPair]
  | more k x y =>
    have a := safeOff hi
    have allN := eventually_all.mpr (fun l => y _ (hi.2 l))
    filter_upwards [environment,localRotor a k,x i hi.1.1,y i hi.1,allN] with s env rot u v b
    exact nextMatch env.1 a (env.2 _ _) rot u v b

theorem identify {A : Patch} {i j : CubicSite} {k : ℕ} (hi : safe A k i) (hj : safe A k j) :
    (fun s => raw A i j k s 0) =ᶠ[𝓝 0] probeLink E V k i j := by
  filter_upwards [environment,nativeMatch A k i hi,nativeMatch A k j hj] with s env u v
  obtain ⟨b,d⟩ := wedgeMatch env.1 u
  obtain ⟨c,f⟩ := wedgeMatch env.1 v
  simp [raw,bilinear,b,c,d,f,probeLink]

end LeanNewton.Collective
end
