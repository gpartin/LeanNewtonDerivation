import Electron.Launch
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory
def flip (o i : CubicSite) := o + o - i

theorem flipTwice (o i : CubicSite) : flip o (flip o i) = i := by
  unfold flip; abel

theorem evenPacket (m : ℕ) (i : CubicSite) : packet m (-i) = packet m i := by
  have f : basis (-i) = basis i := by
    funext k
    have p : LeanDirac.latticePhase k (-i) = -LeanDirac.latticePhase k i := by
      simp [LeanDirac.latticePhase,Finset.sum_neg_distrib]
    simp only [basis,LeanDirac.cubicLatticeCharacter,p]
    rw [mul_comm Complex.I, mul_comm Complex.I,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im]
  simp only [packet,term,f]

def symmetric (o : CubicSite) (x : Q) := ∀ i, x.psi (flip o i) = x.psi i ∧ x.chi (flip o i) = x.chi i

theorem evenLap (o : CubicSite) {f : CubicSite → C3} (e : ∀ i, f (flip o i) = f i) (i : CubicSite) :
    lap f (flip o i) = lap f i := by
  funext k
  unfold lap scalarC19Laplacian
  apply Fintype.sum_equiv revPerm
  intro d
  have b : nb (flip o i) d = flip o (nb i (c19Reverse d)) := by
    funext j
    change o j + o j - i j + c19Coord j d = o j + o j - (i j + c19Coord j (c19Reverse d))
    rw [c19_reverse_coord]
    ring
  rw [show revPerm d = c19Reverse d from rfl,weightBack,← show nb = infiniteGeometry.neighbor from rfl,
    b]
  simp only [e]

theorem controlSymmetric (o : CubicSite) (a : ℝ) (m : ℕ) : symmetric o (trial o a 0 m) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    intro i
    have e : flip o i - o = -(i-o) := by unfold flip; abel
    simp only [trial,evolve,older,e,evenPacket]
    simp [LightDeflection.Matter.before,LightDeflection.Matter.load,rad,radius,pop,population]
  | one =>
    intro i
    have e : flip o i - o = -(i-o) := by unfold flip; abel
    simp only [trial,evolve,newer,now,e]
    simp [delta,sub_eq_zero,eq_comm,rad,radius,pop,population]
  | more m x y =>
    have e (i) : W (trial o a 0 (m+1)) (flip o i) = W (trial o a 0 (m+1)) i := by
      rw [W,W,(y i).1,(y i).2]
    intro i
    rw [forced (released o a 0).1 m]
    simp only [advance,evenLap o e,evenLap o (fun j => (y j).2),
      (x i).1,(x i).2,(y i).1,(y i).2,and_self]

theorem controlWeight (o : CubicSite) (a : ℝ) (m : ℕ) (i : CubicSite) :
    weight o a 0 m (flip o i) = weight o a 0 m i := by
  have e (b : ℝ) (n : ℕ) := (controlSymmetric o b n i).1
  simp only [weight,excess,charge,LeanGauge.Matter.charge,asState,e]

theorem noDrift {D : Patch} {o : CubicSite} (hs : ∀ i ∈ D, flip o i ∈ D)
    (a : ℝ) (m : ℕ) (j : Fin 3) : center D o a 0 m j = 0 := by
  let f (i : CubicSite) := ((i j:ℝ) - o j) * weight o a 0 m i
  have eq : ∑ i ∈ D, f i = ∑ i ∈ D, -f i := by
    refine Finset.sum_bij (fun i _ => flip o i) hs ?_ ?_ ?_
    · exact fun i _ k _ h => (Function.LeftInverse.injective (g:=flip o) (flipTwice o)) h
    · exact fun i hi => ⟨flip o i,hs i hi,flipTwice o i⟩
    · intro i _
      simp only [f,controlWeight]
      simp only [flip,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
      ring
  rw [Finset.sum_neg_distrib] at eq
  change (∑ i ∈ D, f i) / total a = 0
  rw [show ∑ i ∈ D, f i = 0 by linarith only [eq],zero_div]

end LeanNewton.Electron.Wave
end
