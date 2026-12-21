import Companion.Shell

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 500000

private theorem stencil (A : Patch) (f : CubicSite → C3) (k : Fin 3) (x y : ℂ)
    (hf : ∀ j, f j k = x + (tag A j:ℂ)*y) (i : CubicSite) :
    lap f i k = ↑(24*tag A i - hits A i : ℝ)*y := by
  have r : 24*tag A i - hits A i = ∑ d, c19Weight d * (tag A i-tag A (nb i d)) := by
    simp only [hits,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Flyby.Carrier.total]
  rw [r,Complex.ofReal_sum,Finset.sum_mul]
  unfold lap scalarC19Laplacian
  apply Finset.sum_congr rfl
  intro d _
  change (c19Weight d:ℂ)*(f i k-f (nb i d) k) = _
  rw [hf,hf]
  push_cast
  ring

private theorem row_image (x y : Q) (i : CubicSite) (p c f l : ℂ) (u d : ℝ)
    (hx : axial x i)
    (hp : y.psi i = ![0,0,p]) (hc : y.chi i = ![(u:ℂ),0,c])
    (hw : lap (W y) i = ![0,f,0]) (hl : lap y.chi i = ![(d:ℂ),0,l]) :
    W (rows 0 x y) i =
      ![0,cell (1/361) (3/19^8) (x.psi i 2) (x.chi i 2) p c u d f l,0] := by
  obtain ⟨v,w,r,s⟩ := hx
  funext k
  fin_cases k <;> simp [W,rows,hp,hc,hw,hl,v,w,r,s,twist,mass,wedge,cell]
  ring

private theorem axial_psi (i : CubicSite) (k : ℕ) :
    (history 0 k).psi i 2 = carrier^k * (Real.sqrt bath:ℂ) := by
  rw [(bathMatter i k).self_of_nhds,popZero,tuned,turnZero,pitchZero]
  rfl

theorem zero_image (n : ℕ) (i : CubicSite) :
    W (reduced n 0 0) i = ![0,imageAt n i,0] := by
  let A := pair n
  let y := middle A 0 1
  let α := LeanMetric.alpha
  let B := carrier
  let b : ℂ := ↑(Real.sqrt bath)
  have c (j) : y.chi j = ![(tag A j:ℂ),0,α^2*↑(χref+tag A j*offset : ℝ)] := by
    by_cases hj : j ∈ A <;>
      simp [y,middle,tag,hj,α,rad,radius,supplement,dose,popZero,pitchZero,offset]
  have p (j) : y.psi j = ![0,0,(B^2-(tag A j:ℂ))*b] := by
    by_cases hj : j ∈ A <;>
      simp [y,middle,tag,hj,B,b,axial_psi,popZero,sub_mul]
  have w (j) : W y j = ![0,(tag A j:ℂ)*((B^2-1)*b),0] := by
    rw [W,p,c]
    funext k
    fin_cases k <;> by_cases hj : j ∈ A <;> simp [wedge,tag,hj]
  let d := 24*tag A i - hits A i
  have hw : lap (W y) i = ![0,(d:ℂ)*((B^2-1)*b),0] := by
    funext k
    fin_cases k
    · simp [lap,scalarC19Laplacian,w]
    · exact stencil A (W y) 1 0 ((B^2-1)*b) (by intro j; simp [w]) i
    · simp [lap,scalarC19Laplacian,w]
  have hl : lap y.chi i = ![(d:ℂ),0,(d:ℂ)*α^2*(offset:ℂ)] := by
    funext k
    fin_cases k
    · change lap y.chi i 0 = (d:ℂ)
      simpa only [mul_one,d] using stencil A y.chi 0 0 1 (by intro j; simp [c]) i
    · simp [lap,scalarC19Laplacian,c]
    · have r := stencil A y.chi 2 (α^2*(χref:ℂ)) (α^2*(offset:ℂ))
        (by intro j; simp [c]; ring) i
      change lap y.chi i 2 = (d:ℂ)*α^2*(offset:ℂ)
      simpa only [mul_assoc,d] using r
  change W (rows 0 (history 0 1) y) i = _
  rw [row_image _ _ _ _ _ _ _ _ _ (environment.self_of_nhds.1.axis 1 i)
    (p i) (c i) hw hl,axial_psi,clockMatch,axialC,pow_one,pow_one,← projected]
  simp only [wave,d,α,B,b,A,rad,radius,zero_mul,sub_zero]

end LeanNewton.Weak
end
