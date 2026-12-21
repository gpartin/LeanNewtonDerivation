import Companion.SignedBasis
import Companion.SignedAdvance
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def aI : C := ⟨arI,aiI⟩
def cI : C := ⟨brI,biI⟩
def eI : C := ⟨erI,eiI⟩
def tagI (p : P) : ℤ := if fixed p then 1 else 0
def start (p : P) : Pack :=
  ⟨atom (cI.mul (realC bI)) ((eI.mul (realC bI)).add (cI.mul (realC dbI))) p,
   atom (aI.mul (realC radI)) aI.neg p,zJ,zJ⟩
def marked (p : P) : Pack :=
  let m := lit (tagI p)
  let b := (cI.mul cI).add m.neg
  let a := aI.mul aI
  ⟨atom (b.mul (realC bI))
    (((((lit 2).mul cI).mul eI).mul (realC bI)).add (b.mul (realC dbI))) p,
   atom (a.mul ((realC radI).add (m.mul (realC offI))))
    (a.mul ((lit (-1)).add (m.mul (realC ddI)))) p,
   baseJ m,zJ⟩

theorem a_ok : aI.ok A0 := ⟨arI_ok,aiI_ok⟩
theorem c_ok : cI.ok B0 := ⟨brI_ok,biI_ok⟩
theorem e_ok : eI.ok slopeB := ⟨erI_ok,eiI_ok⟩

theorem identify (n : ℕ) (p : P) : loc n p ∈ pair n ↔ fixed p := by
  change loc n p ∈ ({far n,home n} : Patch) ↔ _
  rw [← loc_far,← loc_zero]
  simp [fixed,(loc_inj n).eq_iff,or_comm]

theorem start_ok (n : ℕ) (hn : 3 ≤ n) (p : P) (m : p ∈ radiusTwo) :
    (start p).ok n (jets n 0 (loc n p)) (jets n 0 (flip n (loc n p))) := by
  rw [first_seed n _ (away n hn _ ((near_mem n p).mp m)),
    first_seed n _ (away n hn _ (mirrored_mem n p m))]
  exact ⟨atoms n p m (c_ok.mul (real_ok bI_ok))
    ((e_ok.mul (real_ok bI_ok)).add (c_ok.mul (real_ok dbI_ok))),
    atoms n p m (a_ok.mul (real_ok radI_ok)) a_ok.neg,base_ok zero_ok,base_ok zero_ok⟩

theorem marked_ok (n : ℕ) (hn : 3 ≤ n) (p : P) (m : p ∈ radiusTwo) :
    (marked p).ok n (jets n 1 (loc n p)) (jets n 1 (flip n (loc n p))) := by
  rw [second_seed n _ (away n hn _ ((near_mem n p).mp m)),
    second_seed n _ (away n hn _ (mirrored_mem n p m)),mask_flip]
  let u := mask n (loc n p)
  have t : (lit (tagI p)).ok (u:ℂ) := by
    by_cases b : fixed p <;> simp [u,mask,tag,identify,tagI,b] <;>
      first | exact zero_ok | simpa using lit_ok 1
  have a : (aI.mul aI).ok (A0^2) := by rw [sq]; exact a_ok.mul a_ok
  have b : ((cI.mul cI).add (lit (tagI p)).neg).ok (B0^2-u) := by
    rw [sq,sub_eq_add_neg]; exact (c_ok.mul c_ok).add t.neg
  have y : (lit 2).ok 2 := by simpa using lit_ok 2
  have z : (lit (-1)).ok (-1) := by simpa using lit_ok (-1)
  refine ⟨atoms n p m (b.mul (real_ok bI_ok))
    ((((y.mul c_ok).mul e_ok).mul (real_ok bI_ok)).add (b.mul (real_ok dbI_ok))),
    atoms n p m ?_ ?_,base_ok t,base_ok zero_ok⟩
  · unfold mc0
    rw [Complex.ofReal_add,Complex.ofReal_mul]
    exact a.mul ((real_ok radI_ok).add (t.mul (real_ok offI_ok)))
  · unfold mc1
    push_cast
    exact a.mul (z.add (t.mul (real_ok ddI_ok)))

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
