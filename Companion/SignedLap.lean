import Companion.OddLinear
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def zJ := baseJ (lit 0)
def zz := baseJet 0
def accum (f : C19Neighbor → J) := (List.ofFn f).foldr J.plus zJ
def collect (f : C19Neighbor → Jet) : Jet := ⟨∑ d,(f d).val, ∑ d,(f d).slope⟩

theorem accum_ok {n : ℕ} {f : C19Neighbor → J} {a b : C19Neighbor → Jet}
    (h : ∀ d, (f d).ok n (a d) (b d)) :
    (accum f).ok n (collect a) (collect b) := by
  have t (l : List C19Neighbor) :
      ((l.map f).foldr J.plus zJ).ok n
        ⟨(l.map (fun d => (a d).val)).sum,(l.map (fun d => (a d).slope)).sum⟩
        ⟨(l.map (fun d => (b d).val)).sum,(l.map (fun d => (b d).slope)).sum⟩ := by
    induction l with
    | nil => exact base_ok zero_ok
    | cons d l ih => exact (h d).plus ih
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn,id_eq,accum,collect] using t (List.ofFn id)

def lapJ (f : P → J) (p : P) := accum fun d =>
  ((f p).sub (f (shift p d))).scale (lit (wt d))

def lapTerm (f : CubicSite → Jet) (i : CubicSite) (d : C19Neighbor) :=
  ((f i).sub (f (nb i d))).scale ↑(c19Weight d)

theorem lap_ok {n : ℕ} {f : P → J} {a : CubicSite → Jet} (p : P)
    (h : ∀ q, (f q).ok n (a (loc n q)) (a (flip n (loc n q)))) :
    (lapJ f p).ok n (Jet.L a (loc n p)) (Jet.L a (flip n (loc n p))) := by
  let i := loc n p
  have e : Jet.L a (flip n i) = collect (fun d => lapTerm a (flip n i) (flipDir d)) := by
    unfold Jet.L collect
    apply congrArg₂ Jet.mk <;> exact (Equiv.sum_comp flipDir _).symm
  rw [e]
  apply accum_ok (a:=lapTerm a i)
  intro d
  have z : (lit (wt d)).ok (c19Weight d) := by rw [weightZ]; exact_mod_cast lit_ok (wt d)
  have r : nb (flip n i) (flipDir d) = flip n (nb i d) := (mirroredNeighbor _ _ _).symm
  unfold lapTerm
  rw [r,keepWeight]
  unfold i
  rw [loc_step]
  exact ((h p).sub (h (shift p d))).scale z

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
