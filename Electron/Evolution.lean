import Electron.Modes
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open LeanDirac MeasureTheory Set

/-- The Fourier multiplier is that of the C19 spatial difference
in the governing equation, including the directed-bond factor two. -/
theorem eigen (i : CubicSite) (k : K3) :
    2 * scalarC19Laplacian infiniteGeometry (fun j => (basis j k : ℂ)) i =
      (c19TransportSymbol k : ℂ) * ↑(basis i k) := by
  have h : 2 * scalarC19Laplacian infiniteGeometry (cubicLatticeCharacter k) i =
      (c19TransportSymbol k : ℂ) * cubicLatticeCharacter k i := by
    rw [← c19_complex_difference_is_transport_symbol, mul_assoc]
    unfold scalarC19Laplacian
    rw [Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    change (LeanDirac.c19Weight d : ℂ) * (cubicLatticeCharacter k i -
      cubicLatticeCharacter k (infiniteC19Neighbor i d)) = _
    rw [cubic_character_neighbor]
    ring
  have r := congrArg Complex.re h
  simp only [scalarC19Laplacian,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_sum,Complex.sub_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at r
  apply Complex.ext
  · simpa [basis,scalarC19Laplacian,Complex.mul_re] using r
  · simp [scalarC19Laplacian,Complex.mul_im]

theorem row (i : CubicSite) (m : ℕ) (k : K3) :
    term (m+2) i k = term (m+1) i k - term m i k -
      (2/361:ℂ)*scalarC19Laplacian infiniteGeometry (fun j => term (m+1) j k) i := by
  have e : scalarC19Laplacian infiniteGeometry (fun j => term (m+1) j k) i =
      scalarC19Laplacian infiniteGeometry (fun j => (basis j k : ℂ)) i *
      (star (step k)*step k^(m+1)) := by
    unfold scalarC19Laplacian term
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [e]
  have r := (centeredMode (band k)).2.2
  rw [modeSquare] at r
  push_cast at r
  simp only [term,pow_add,pow_one]
  rw [r]
  linear_combination (star (step k)*step k^m*step k / 361) * eigen i k

private theorem meanLap (m : ℕ) (i : CubicSite) :
    Integrable (fun k => scalarC19Laplacian infiniteGeometry (fun j => term m j k) i) μ ∧
    (∫ k, scalarC19Laplacian infiniteGeometry (fun j => term m j k) i ∂μ) / ↑vol =
      scalarC19Laplacian infiniteGeometry (packet m) i := by
  have h (d : V37Substrate.C19Neighbor) :
      Integrable (fun k => (V37Substrate.c19Weight d : ℂ) *
        (term m i k - term m (nb i d) k)) μ :=
    integrable (continuous_const.mul ((ct m i).sub (ct m _)))
  unfold scalarC19Laplacian
  constructor
  · exact integrable_finsetSum _ (fun d _ => h d)
  rw [integral_finsetSum _ (fun d _ => h d),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [integral_const_mul,integral_sub (integrable (ct m i)) (integrable (ct m _))]
  unfold packet
  ring

theorem centeredPacket (m : ℕ) (i : CubicSite) :
    packet (m+2) i = packet (m+1) i - packet m i -
      (2/361:ℂ) * scalarC19Laplacian infiniteGeometry (packet (m+1)) i := by
  obtain ⟨int,eq⟩ := meanLap (m+1) i
  rw [← eq]
  unfold packet
  simp_rw [row i m]
  have a := integrable (ct (m+1) i)
  have b := integrable (ct m i)
  rw [integral_sub (show Integrable (fun k => term (m+1) i k - term m i k) μ from a.sub b) (int.const_mul (2/361:ℂ)),integral_sub a b,integral_const_mul]
  ring

end LeanNewton.Electron.Wave
end
