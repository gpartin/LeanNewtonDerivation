import Companion.SignedDomain
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def step (k : ℕ) (a : C) (x y : P → Pack) (p : P) :=
  advance (x p) (y p)
    (lapJ (restrictJ k (fun j => (y j).area)) p)
    (lapJ (restrictJ k (fun j => (y j).c.sub (clockI a j))) p)
    (lapJ (restrictJ k (fun j => (y j).u)) p)

def Inside (n k : ℕ) (f : P → Pack) :=
  ∀ p ∈ radiusTwo, (f p).ok n (jets n k (loc n p)) (jets n k (flip n (loc n p)))

theorem step_ok {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ 1) {x y : P → Pack}
    (hx : Inside n k x) (hy : Inside n (k+1) y)
    {a : C} (t : a.ok (A0^(k+2)))
    (off : ∀ i ∉ reach (pair n) k, extra n (k+1) (clockJ (k+2)) i = zz) :
    Inside n (k+2) (step k a x y) := by
  have r (j : P) (m : j ∈ shell k) : j ∈ radiusTwo :=
    (near_mem n j).mpr (reachMono (pair n) (by omega : k ≤ 2) ((domain n k j).mp m))
  intro p h
  rw [jets]
  refine advance_ok (hx p h) (hy p h) ?_ ?_ ?_
  · exact lap_ok p (clipped (k:=k) (a:=fun j => (jets n (k+1) j).area)
      (fun j m => (hy j (r j m)).area) (fun i m => (off_uv n (by omega) k i m).2))
  · have u := lap_ok p (clipped (k:=k) (n:=n) (a:=extra n (k+1) (clockJ (k+2)))
      (f:=fun j => (y j).c.sub (clockI a j))
      (fun j m => (hy j (r j m)).c.sub (clock_ok t n j (r j m))) off)
    unfold extra at u
    rw [Jet.remove_radial _ (away n hn _ ((near_mem n p).mp h)),
        Jet.remove_radial _ (away n hn _ (mirrored_mem n p h))] at u
    exact u
  · exact lap_ok p (clipped (k:=k) (a:=fun j => (jets n (k+1) j).u)
      (fun j m => (hy j (r j m)).u) (fun i m => (off_uv n (by omega) k i m).1))

def first := step 0 (aI.mul aI) start marked
def second := step 1 ((aI.mul aI).mul aI) marked first
def result := restrictJ 2 (fun p => (second p).area)

theorem fields (n : ℕ) (hn : 3 ≤ n) (p : P) :
    (result p).ok n (jets n 3 (loc n p)).area (jets n 3 (flip n (loc n p))).area := by
  have u : Inside n 2 first := by
    refine step_ok (k:=0) hn (by decide) (start_ok n hn) (marked_ok n hn) ?_ ?_
    · rw [sq]; exact a_ok.mul a_ok
    have eq : clockJ 2 = bath2 := by simp [clockJ,bath2,secondSeed,mc0,mc1]
    rw [eq]
    exact extra2_off n
  have v : Inside n 3 second := by
    refine step_ok (k:=1) hn (by decide) (marked_ok n hn) u ?_ ?_
    · rw [pow_succ,sq]; exact (a_ok.mul a_ok).mul a_ok
    intro i m
    change ((jets n 2 i).c.sub ((clockJ 3).radial (ker i))) = zz
    rw [exact_bath n (by omega) i m]
    simp [Jet.sub,zz,baseJet]
  exact clipped (k:=2) (a:=fun j => (jets n 3 j).area) (f:=fun j => (second j).area)
    (fun j m => (v j m).area) (fun i m => (off_uv n (by omega) 2 i m).2) p

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
