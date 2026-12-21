import Companion.Sign

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

/-- a is the transverse amplitude. z is its square. The two transverse
coordinates are scaled together so that no division by a is necessary. -/
def cut (a : ℝ) (v : C3) : C3 := ![(a:ℂ)*v 0,(a:ℂ)*v 1,v 2]
def areaCut (a : ℝ) (v : C3) : C3 := ![(a:ℂ)*v 0,v 1,v 2]
def shrink (a : ℝ) (q : Q) : Q := ⟨fun i => cut a (q.psi i),fun i => cut a (q.chi i)⟩

theorem cut_area (a : ℝ) (q : Q) (i : CubicSite) :
    W (shrink a q) i = c3ScaleReal a (areaCut a (W q i)) := by
  funext k
  fin_cases k <;> simp [W,wedge,cut,shrink,areaCut,c3ScaleReal] <;> ring

private theorem cut_lap (a : ℝ) (q : Q) (i : CubicSite) :
    lap (W (shrink a q)) i = c3ScaleReal a (areaCut a (lap (W q) i)) ∧
    lap (shrink a q).chi i = cut a (lap q.chi i) := by
  constructor <;> funext k
  · fin_cases k <;> simp [lap,scalarC19Laplacian,cut_area,c3ScaleReal,areaCut,Finset.mul_sum] <;>
      apply Finset.sum_congr rfl <;> intro d _ <;> ring
  · fin_cases k <;> simp [lap,scalarC19Laplacian,shrink,cut,Finset.mul_sum] <;>
      apply Finset.sum_congr rfl <;> intro d _ <;> ring

def mass (z : ℝ) (x : C3) :=
  z * (Complex.normSq (x 0) + Complex.normSq (x 1)) + Complex.normSq (x 2)

def twist (z : ℝ) (x g : C3) : C3 :=
  ![-(z:ℂ)*star (x 1)*g 0-star (x 2)*g 1, (z:ℂ)*star (x 0)*g 0-star (x 2)*g 2,
    (z:ℂ)*(star (x 0)*g 1+star (x 1)*g 2)]

private theorem cut_mass (a : ℝ) (x : C3) : density (cut a x) = mass (a^2) x := by
  simp [density,cut,mass,Fin.sum_univ_succ,Complex.normSq_ofReal]
  ring

private theorem cut_twist (a : ℝ) (x g : C3) :
    adj (cut a x) (c3ScaleReal a (areaCut a g)) = cut a (twist (a^2) x g) := by
  funext k
  fin_cases k <;> simp [adj,cut,c3ScaleReal,areaCut,twist] <;> ring

def rows (z : ℝ) (x y : Q) : Q :=
  ⟨fun i k => 2*y.psi i k-x.psi i k+(1/361:ℂ)*
    (-↑(mass z (y.chi i)+mass z (y.psi i) : ℝ)*y.psi i k -
      (2/361:ℂ)*twist z (y.chi i) (lap (W y) i) k),
   fun i k => 2*y.chi i k-x.chi i k+(1/361:ℂ)*
    (-↑(mass z (y.psi i)+3*(mass z (y.chi i)-361)^5/19^8 : ℝ)*y.chi i k +
      (2/361:ℂ)*twist z (y.psi i) (lap (W y) i) k-2*lap y.chi i k)⟩

/-- Exact conjugacy of the third layer, including the full-vector spring. -/
theorem advance_cut (a : ℝ) (x y : Q) :
    advance (1/19) (shrink a x) (shrink a y) = shrink a (rows (a^2) x y) := by
  have projP (v : Q) (i) : (shrink a v).psi i = cut a (v.psi i) := rfl
  have projC (v : Q) (i) : (shrink a v).chi i = cut a (v.chi i) := rfl
  have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
    cases u; cases v; congr
  apply eq <;> funext i k <;>
    simp only [advance,advanceRow,kickP,kickC,c3Add,c3ScaleReal,projP,projC,
      (cut_lap a y i).1,(cut_lap a y i).2,cut_twist,cut_mass] <;>
    fin_cases k <;> simp [cut,rows] <;> ring

def q (n : ℕ) (a s : ℝ) := R.trial (diagonal n) a s
def reduced (n : ℕ) (s z : ℝ) := rows z (history s 1) (middle (pair n) s 1)

theorem at_two (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    q n a s 2 = shrink a (middle (pair n) s 1) := by
  rw [q,unpushed,shot]
  have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
    cases u; cases v; congr
  apply eq <;> funext i k
  · rw [(followPair _ _ _ h i).1]
    fin_cases k <;> simp [shrink,cut,middle,offsetP]
  · rw [(followPair _ _ _ h i).2]
    fin_cases k <;> by_cases hi : i ∈ pair n <;> simp [shrink,cut,middle,hi]

theorem at_three (n : ℕ) (a : ℝ) {s : ℝ} (h : Bath (history s)) :
    q n a s 3 = shrink a (reduced n s (a^2)) := by
  have old : shrink a (history s 1) = q n a s 1 := by
    have eq {u v : Q} (p : u.psi = v.psi) (c : u.chi = v.chi) : u=v := by
      cases u; cases v; congr
    change _ = history s 1
    apply eq <;> funext i k <;> obtain ⟨u,v,p,w⟩ := h.axis 1 i <;>
      fin_cases k <;> simp [shrink,cut,u,v,p,w]
  rw [reduced,← advance_cut,old,← at_two n a h]
  rfl

end LeanNewton.Weak
end
