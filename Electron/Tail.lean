import Electron.Launch
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- In the free packet the two frames either side of focus are conjugates. -/
theorem pair (i : CubicSite) : packet 2 i = star (packet 0 i) := by
  have t (k : K3) : term 2 i k = star (term 0 i k) := by
    simp only [term,pow_zero,mul_one,pow_two,← mul_assoc (star (step k)),unit,one_mul,
      star_mul,star_star]
    simp [mul_comm]
  simp only [packet,t,Complex.star_def,integral_conj,map_div₀,Complex.conj_ofReal]

theorem realTail {i o : CubicSite} (h : i ∉ expand {o}) :
    (packet 0 (i-o)).re = 0 := by
  have off : i ≠ o := by simpa using smaller h
  have p : packet 1 (i-o) = 0 := by simp [focus,delta,sub_eq_zero,off]
  have f (d) : packet 1 (nb (i-o) d) = 0 := by
    have n : nb i d ≠ o := by simpa using around h d
    have t : nb (i-o) d = nb i d - o := by
      funext j
      change i j - o j + c19Coord j d = i j + c19Coord j d - o j
      ring
    simp [t,focus,delta,sub_eq_zero,n]
  have e := centeredPacket 0 (i-o)
  have z : scalarC19Laplacian infiniteGeometry (packet 1) (i-o) = 0 := by
    simp only [scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,
      p,f,sub_zero,mul_zero,Finset.sum_const_zero]
  rw [pair,p,z,mul_zero,sub_zero,zero_sub] at e
  have r := congrArg Complex.re e
  simp only [Complex.star_def,Complex.conj_re,Complex.neg_re] at r
  linarith

theorem farField {i o : CubicSite} (h : i ∉ expand {o}) (a s : ℝ) :
    (trial o a s 2).psi i 0 = -((a:ℂ)*packet 0 (i-o)) ∧
    (trial o a s 2).psi i 1 = 0 ∧
    (trial o a s 2).chi i = (probe (fun _ => 1) prior 0 s 2).chi i := by
  have p : delta (i-o) = 0 := by simp [delta,sub_eq_zero,show i ≠ o by simpa using smaller h]
  have w (l) (e : l ∉ ({o} : Patch)) : W (newer o a s) l = 0 := by
    have b : l ≠ o := by simpa using e
    funext k
    fin_cases k <;> simp [W,wedge,newer,now,delta,sub_eq_zero,b]
  have z : lap (W (newer o a s)) i = 0 := by
    funext k
    simp [lap,scalarC19Laplacian,← show nb = infiniteGeometry.neighbor from rfl,
      w _ (smaller h),fun d => w _ (around h d)]
  have z' : lap (W (now (fun _ => 1) 0 s)) i = 0 := by
    funext k
    fin_cases k <;> simp [lap,scalarC19Laplacian,W,wedge,now]
  dsimp only [trial,probe,evolve,advance,kickP,kickC]
  rw [z,z']
  simp [newer,older,LightDeflection.Matter.before,advanceRow,now,p,c3Add,c3ScaleReal,adj]

theorem farArea {i o : CubicSite} (hi : i ∉ expand {o}) (e : i ≠ 0) (a s : ℝ)
    (p : 0 ≤ pop s i) :
    W (trial o a s 2) i =
      ![0,common 0 * ↑(rad s i) * ((a:ℂ)*packet 0 (i-o)),0] := by
  obtain ⟨b,c,d⟩ := farField hi a s
  have r := (LightDeflection.Matter.released prior 0 s e
    (v:=fun _ => 1) ⟨rfl,fun _ => rfl⟩ p).1
  funext k
  fin_cases k <;> simp [W,wedge,b,c,d,r]

end LeanNewton.Electron.Wave
end
