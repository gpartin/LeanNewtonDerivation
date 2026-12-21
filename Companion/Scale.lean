import Companion.Motion

/-! Homogeneous coordinates for a single native step. The auxiliary
parameter t is the reciprocal transverse amplitude, never time. -/
noncomputable section
namespace LeanNewton.After
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000

def rescale (r t : ℝ) (q : Q) : Q :=
  ⟨fun i => c3ScaleReal r (q.psi i), fun i => c3ScaleReal t (q.chi i)⟩

theorem area_scale (q : Q) (r t : ℝ) (i : CubicSite) (k : Fin 3) :
    W (rescale r t q) i k = ↑(r*t) * W q i k := by
  fin_cases k <;> simp [W,wedge,rescale,c3ScaleReal] <;> ring

theorem drift_scale (q : Q) (r t : ℝ) (D : Patch) (u : Shape) :
    LightDeflection.Matter.drift D u (rescale r t q) =
      (r*t)^2 * LightDeflection.Matter.drift D u q := by
  have f (i j) : flow (rescale r t q) i j = (r*t)^2 * flow q i j := by
    rw [flowArea,flowArea,← mul_assoc, mul_comm _ (-(1/361:ℝ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [area_scale,Complex.mul_im,Complex.mul_re]
    ring
  unfold LightDeflection.Matter.drift
  simp only [Finset.mul_sum, f]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem density_scale (t : ℝ) (c : C3) :
    density (c3ScaleReal t c) = t^2*density c := by
  simp [density,c3ScaleReal,Finset.mul_sum,Complex.normSq_ofReal,pow_two]

private theorem adj_scale (t : ℝ) (c z : C3) (k : Fin 3) :
    adj (c3ScaleReal t c) (c3ScaleReal t z) k = (t:ℂ)^2 * adj c z k := by
  fin_cases k <;> simp [adj,c3ScaleReal] <;> ring

private theorem adj_right (t : ℝ) (c z : C3) (k : Fin 3) :
    adj c (c3ScaleReal t z) k = (t:ℂ) * adj c z k := by
  fin_cases k <;> simp [adj,c3ScaleReal] <;> ring

theorem spatial_scale (t : ℝ) (q : Q) (i : CubicSite) :
    lap (W (rescale 1 t q)) i = c3ScaleReal t (lap (W q) i) ∧
    lap (rescale 1 t q).chi i = c3ScaleReal t (lap q.chi i) := by
  constructor <;> funext k
  · simp only [lap,scalarC19Laplacian,area_scale,one_mul,c3ScaleReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  · simp only [lap,scalarC19Laplacian,rescale,c3ScaleReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring

def pRow (t : ℝ) (x p c z : C3) : C3 := fun k =>
  (t:ℂ)^2*(2*p k-x k) + (1/361:ℂ)*
    (-(↑(density c+t^2*density p):ℂ)*p k - (2/361:ℂ)*adj c z k)

def cRow (t : ℝ) (x p c z l : C3) : C3 := fun k =>
  (t:ℂ)^10*(2*c k-(t:ℂ)*x k) + (1/361:ℂ)*
    (-(↑(t^10*density p + 3*(density c - 361*t^2)^5/19^8 : ℝ):ℂ)*c k +
       (t:ℂ)^10*((2/361:ℂ)*adj p z k - 2*l k))

def scaledStep (t : ℝ) (x y : Q) : Q :=
  ⟨fun i => pRow t (x.psi i) (y.psi i) (y.chi i) (lap (W y) i),
   fun i => cRow t (x.chi i) (y.psi i) (y.chi i) (lap (W y) i) (lap y.chi i)⟩

private theorem state_eq {x y : Q} (p : x.psi = y.psi) (c : x.chi = y.chi) : x=y := by
  cases x; cases y; congr

theorem same_step (t : ℝ) (x y : Q) :
    scaledStep t x (rescale 1 t y) =
      rescale (t^2) (t^11) (advance (1/19) x y) := by
  have p : (rescale 1 t y).psi = y.psi := by
    funext i k; simp [rescale,c3ScaleReal]
  have c (i) : (rescale 1 t y).chi i = c3ScaleReal t (y.chi i) := rfl
  apply state_eq <;> funext i k
  · simp only [scaledStep,pRow,p,c,(spatial_scale t y i).1,density_scale,adj_scale]
    simp only [rescale,advance,advanceRow,kickP,c3Add,c3ScaleReal]
    push_cast
    ring
  · simp only [scaledStep,cRow,p,c,(spatial_scale t y i).1,(spatial_scale t y i).2,
      density_scale,adj_right]
    rw [show t^2*density (y.chi i)-361*t^2 = t^2*(density (y.chi i)-361) by ring,
      mul_pow]
    simp only [rescale,advance,advanceRow,kickC,c3Add,c3ScaleReal]
    push_cast
    ring

/-- Layer two with transverse amplitude factored out. -/
def middle (A : Patch) (s t : ℝ) : Q :=
  ⟨fun i => ![0,0,(history s 2).psi i 2 -
    (if i ∈ A then (Real.sqrt (pop s i):ℂ) else 0)],
   fun i => ![if i ∈ A then 1 else 0,0,
     (t:ℂ)*(LeanMetric.alpha^2 * ↑(rad s i + (if i ∈ A then supplement i s else 0)))]⟩

def shot (A : Patch) (a s : ℝ) := launchPair A (fun _ => 0) a s

theorem middle_eq (A : Patch) {s : ℝ} (h : Bath (history s)) {t : ℝ} (ht : t ≠ 0) :
    middle A s t = rescale 1 t (shot A t⁻¹ s 2) := by
  apply state_eq <;> funext i k
  · dsimp only [rescale,shot]
    rw [(followPair A (fun _ => 0) t⁻¹ h i).1]
    simp [middle,c3ScaleReal,offsetP]
  · dsimp only [rescale,shot]
    rw [(followPair A (fun _ => 0) t⁻¹ h i).2]
    fin_cases k <;> by_cases hi : i ∈ A <;> simp [middle,hi,c3ScaleReal,ht]

def third (A : Patch) (s t : ℝ) := scaledStep t (history s 1) (middle A s t)

theorem third_eq (A : Patch) {s : ℝ} (h : Bath (history s)) {t : ℝ} (ht : t ≠ 0) :
    third A s t = rescale (t^2) (t^11) (shot A t⁻¹ s 3) := by
  rw [third,middle_eq A h ht,same_step]
  rfl

def pAt (A : Patch) (s : ℝ) (i : CubicSite) := (middle A s 0).psi i 2
def coeff : ℝ := 3/(361^2*19^8)
def gain : ℝ := coeff^2 * ((409/361)^2 - (2/361)^2)

theorem gain_pos : 0 < gain := by norm_num [gain,coeff]

theorem mid_area (A : Patch) (s t : ℝ) (i : CubicSite) :
    W (middle A s t) i = ![0,if i ∈ A then pAt A s i else 0,0] := by
  funext k
  fin_cases k <;> by_cases h : i ∈ A <;> simp [W,wedge,middle,h,pAt]

theorem leading_out (A : Patch) (s : ℝ) {i : CubicSite} (h : i ∉ A) :
    W (third A s 0) i = 0 := by
  have z : (middle A s 0).chi i = 0 := by
    funext k
    fin_cases k <;> simp [middle,h]
  have y : (third A s 0).chi i = 0 := by
    funext k
    simp [third,scaledStep,cRow,z]
  funext k
  fin_cases k <;> simp [W,y,wedge]

private theorem weighted (x : ℂ) (f : C19Neighbor → ℂ) (d : C19Neighbor)
    (w : c19Weight d = 1) (off : ∀ b, b ≠ d → f b = 0) :
    (∑ b, (c19Weight b:ℂ)*(x-f b)) = 24*x-f d := by
  have ht : ∑ b : C19Neighbor, (c19Weight b:ℂ) = 24 := by
    rw [← Complex.ofReal_sum,LightDeflection.Dynamic.Flyby.Carrier.total]
    norm_num
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,ht]
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d) (fun b _ h => by rw [off b h,mul_zero])]
  simp [w]

private theorem other (i : CubicSite) (b : C19Neighbor) : nb i b ≠ i := by
  intro hb
  have f (k : Fin 3) : c19Coord k b = 0 := by
    have e := congrFun hb k
    rw [stepAt] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  exact (show ∀ d : C19Neighbor, (∀ k, c19Coord k d = 0) → False by decide) b f

theorem single_lap (A : Patch) (s : ℝ) (i j : CubicSite) (d : C19Neighbor)
    (eq : A = {i,j}) (near : nb i d = j) (w : c19Weight d = 1) :
    lap (W (middle A s 0)) i 1 = 24*pAt A s i - pAt A s j := by
  have off (b : C19Neighbor) (ne : b ≠ d) : W (middle A s 0) (nb i b) 1 = 0 := by
    have v : nb i b ≠ j := fun h => ne (uniqueStep i (h.trans near.symm))
    simp [mid_area,eq,other i b,v]
  have h := weighted (W (middle A s 0) i 1) (fun b => W (middle A s 0) (nb i b) 1) d w off
  rw [near] at h
  refine h.trans ?_
  simp [mid_area,eq]

theorem leading_in (A : Patch) (s : ℝ) (i j : CubicSite) (d : C19Neighbor)
    (eq : A = {i,j}) (near : nb i d = j) (w : c19Weight d = 1) :
    W (third A s 0) i = ![0, (coeff:ℂ)*((409/361:ℂ)*pAt A s i -
      (2/361:ℂ)*pAt A s j),0] := by
  have c : (middle A s 0).chi i = ![1,0,0] := by
    funext k; fin_cases k <;> simp [middle,eq]
  have p : (middle A s 0).psi i = ![0,0,pAt A s i] := rfl
  have z : lap (W (middle A s 0)) i 0 = 0 := by
    simp [lap,scalarC19Laplacian,mid_area]
  have l := single_lap A s i j d eq near w
  have alg (x y : C3) (P Q : ℂ) (g l : C3) (h0 : g 0 = 0) (h1 : g 1 = 24*P-Q) :
      wedge (cRow 0 x ![0,0,P] ![1,0,0] g l) (pRow 0 y ![0,0,P] ![1,0,0] g) =
        ![0,(coeff:ℂ)*((409/361:ℂ)*P-(2/361:ℂ)*Q),0] := by
    funext k
    fin_cases k <;> norm_num [cRow,pRow,wedge,adj,density,
      Fin.sum_univ_succ,coeff,h1,h0]
    ring
  change wedge ((third A s 0).chi i) ((third A s 0).psi i) = _
  simp only [third,scaledStep,c,p]
  exact alg _ _ _ _ _ _ z l

end LeanNewton.After
end
