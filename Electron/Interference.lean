import Electron.Center
noncomputable section
namespace LeanNewton.Electron.Wave
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 350000
open MeasureTheory

/-- Areas even and odd under reflection through the packet focus. -/
def evenW (o : CubicSite) (q : Q) (i : CubicSite) (k : Fin 3) :=
  (W q i k + W q (flip o i) k) / 2

def oddW (o : CubicSite) (q : Q) (i : CubicSite) (k : Fin 3) :=
  (W q i k - W q (flip o i) k) / 2

/-- Mixed terms alone. No parity restriction is imposed on either field. -/
def mixedFlow (o : CubicSite) (q : Q) (i l : CubicSite) :=
  -(1/361:ℝ) * ∑ k, (star (evenW o q i k) * oddW o q l k +
    star (oddW o q i k) * evenW o q l k).im

private theorem splitProduct (x y u v : ℂ) :
    (star ((x+y)/2) * ((u-v)/2) + star ((x-y)/2) * ((u+v)/2)).im =
      ((star x*u).im - (star y*v).im) / 2 := by
  rw [show star ((x+y)/2) * ((u-v)/2) + star ((x-y)/2) * ((u+v)/2) =
    (star x*u - star y*v)/2 by
      simp only [Complex.star_def,map_div₀,map_add,map_sub,map_ofNat]
      ring]
  simp

theorem splitFlow (o : CubicSite) (q : Q) (i l : CubicSite) :
    mixedFlow o q i l = (flow q i l - flow q (flip o i) (flip o l)) / 2 := by
  simp only [mixedFlow,evenW,oddW,splitProduct,flowArea,← Finset.sum_div,
    Finset.sum_sub_distrib]
  ring

theorem reverseMixed (o : CubicSite) (q : Q) (i l : CubicSite) :
    mixedFlow o q l i = -mixedFlow o q i l := by
  rw [splitFlow,splitFlow,flowRev q i,flowRev q (flip o i)]
  ring

theorem mirrorStep (o i : CubicSite) (d : C19Neighbor) :
    flip o (nb i d) = nb (flip o i) (c19Reverse d) := by
  funext j
  change o j + o j - (i j + c19Coord j d) =
    o j + o j - i j + c19Coord j (c19Reverse d)
  rw [c19_reverse_coord]
  ring

def imbalance (o : CubicSite) (q : Q) (i : CubicSite) :=
  ∑ d, 2*c19Weight d * mixedFlow o q i (nb i d)

def rawSum (q : Q) (i : CubicSite) :=
  ∑ d, 2*c19Weight d * flow q i (nb i d)

theorem reflectSum (o : CubicSite) (q : Q) (i : CubicSite) :
    imbalance o q i = (rawSum q i - rawSum q (flip o i)) / 2 := by
  have e : rawSum q (flip o i) =
      ∑ d, 2*c19Weight d * flow q (flip o i) (flip o (nb i d)) := by
    symm
    apply Fintype.sum_equiv revPerm
    intro d
    rw [show revPerm d = c19Reverse d from rfl,weightBack,mirrorStep]
  rw [e,rawSum,← Finset.sum_sub_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  rw [splitFlow]
  ring

def pairedKick (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :=
  19 * ((i j:ℝ) - o j) * (imbalance o (trial o a s (m+2)) i -
    imbalance o (trial o a s (m+1)) i)

theorem reduceSite (o : CubicSite) (a s : ℝ) (m : ℕ) (j : Fin 3) (i : CubicSite) :
    pairedKick o a s m j i = (kick o a s m j i + kick o a s m j (flip o i))/2 := by
  have e : ((flip o i j:ℝ) - o j) = -((i j:ℝ) - o j) := by
    simp only [flip,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add]
    ring
  simp only [pairedKick,reflectSum,kick,rate,e,rawSum]
  ring

end LeanNewton.Electron.Wave
end
