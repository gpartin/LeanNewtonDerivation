import Companion.Price
import Companion.AreaRate
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 280000
attribute [local irreducible] dc changeAt wingA outerUnit inner

def term (n : ℕ) (i : CubicSite) := cost n i (oddG n i)

theorem image_flip (n : ℕ) (i : CubicSite) : imageAt n (flip n i) = imageAt n i := by
  have u : hits (pair n) (flip n i) = hits (pair n) i := count_flip n i
  rw [imageAt,u,imageAt]
  simp only [flip,pair,home,pairMirror]

theorem cost_flip (n : ℕ) (i : CubicSite) (x : ℂ) :
    cost n (flip n i) x = -cost n i x := by
  have e (j) : rel (flip n i) (flip n j) = -rel i j := by
    simp [rel,flip,lateral,mirror]; ring
  rw [cost,cost,← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  have w : nb (flip n i) (flipDir d) = flip n (nb i d) := (mirroredNeighbor _ _ _).symm
  rw [w,keepWeight,e,image_flip]
  ring

theorem odd_eq (n : ℕ) (i : CubicSite) : term n (flip n i) = term n i := by
  have y : oddG n (flip n i) = (-1:ℝ)*oddG n i := by simp [oddG,back,neg_sub]
  rw [term,y,cost_scale,cost_flip,term]; ring

end LeanNewton.Weak
end
