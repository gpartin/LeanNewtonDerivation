import Companion.SignedSeeds
import Companion.SignedClock
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def shell : ℕ → List P
  | 0 => [outerPoint,origin]
  | k+1 => spread (shell k)

theorem domain (n k : ℕ) (p : P) : p ∈ shell k ↔ loc n p ∈ reach (pair n) k := by
  have e : ((shell k).map (loc n)).toFinset = reach (pair n) k := by
    induction k with
    | zero =>
      simp only [shell,List.map_cons,List.map_nil,loc_far,loc_zero,List.toFinset_cons,List.toFinset_nil]
      rfl
    | succ k ih => rw [shell,spread_map,ih,reach]
  rw [← e,List.mem_toFinset,List.mem_map]
  simp [(loc_inj n).eq_iff]

theorem mirror_domain (n k : ℕ) (p : P) :
    p ∈ shell k ↔ flip n (loc n p) ∈ reach (pair n) k := by
  rw [domain]
  cases k with
  | zero =>
    change _ ∈ pair n ↔ flip n _ ∈ pair n
    simp only [flip,pair,home,pairMirror]
  | succ k =>
    have h : LightDeflection.Dynamic.reflected (mid (home n)) (reach (pair n) (k+1)) =
        reach (pair n) (k+1) := supportMirror (home n) k
    conv => rhs; rw [← h]
    rw [LightDeflection.Dynamic.reflected,Finset.mem_image]
    exact ⟨fun e => ⟨_,e,rfl⟩,fun ⟨j,m,v⟩ => (Function.Involutive.injective
      (twice (mid (home n))) v) ▸ m⟩

theorem off_uv (n : ℕ) (hn : 0 < n) (k : ℕ) (i : CubicSite) (h : i ∉ reach (pair n) k) :
    (jets n (k+1) i).u = zz ∧ (jets n (k+1) i).area = zz := by
  have e := jets_track n hn (k+1) i
  have w := e.2.2.1.eq
  have a : (fun s => (responseState n s 0 (k+1)).chi i 0) = fun _ => 0 :=
    funext fun s => (transverse_zero n s (k+1) i 0 (.inl rfl) (.inr h)).1
  rw [a] at w
  have v : Jet.atZero (component n (k+1) i 1) = _ := (Quad.area_tracks e).eq
  rw [dead_outside n (k+1) i h] at v
  rw [← w,← v]
  simp [Jet.atZero,zz,baseJet]

def restrictJ (k : ℕ) (f : P → J) (p : P) := if p ∈ shell k then f p else zJ

theorem clipped {n k : ℕ} {f : P → J} {a : CubicSite → Jet}
    (inside : ∀ p ∈ shell k, (f p).ok n (a (loc n p)) (a (flip n (loc n p))))
    (outside : ∀ i ∉ reach (pair n) k, a i = zz) (p : P) :
    (restrictJ k f p).ok n (a (loc n p)) (a (flip n (loc n p))) := by
  by_cases m : p ∈ shell k
  · rw [restrictJ,ite_eq_left m]
    exact inside p m
  rw [restrictJ,ite_eq_right m,outside _ (mt (domain n k p).mpr m),
    outside _ (mt (mirror_domain n k p).mpr m)]
  exact base_ok zero_ok

def clockI (a : C) (p : P) := atom (a.mul (realC radI)) a.neg p

theorem clock_ok {a : C} {k : ℕ} (t : a.ok (A0^k)) (n : ℕ) (p : P) (h : p ∈ radiusTwo) :
    (clockI a p).ok n ((clockJ k).radial (ker (loc n p)))
      ((clockJ k).radial (ker (flip n (loc n p)))) :=
  atoms n p h (t.mul (real_ok radI_ok)) t.neg

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
