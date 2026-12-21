import Companion.RadiusSeeds

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert
def InsideR (R n k : ℕ) (f : P → Pack) :=
  ∀ p ∈ shell R, (f p).valid R n (jets n k (loc n p)) (jets n k (flip n (loc n p)))

theorem valid_step {R n k : ℕ} (hn : R < n) (hk : k ≤ R) {x y : P → Pack}
    (hx : InsideR R n k x) (hy : InsideR R n (k+1) y)
    {a : C} (t : a.ok (A0^(k+2)))
    (off : ∀ i ∉ reach (pair n) k, extra n (k+1) (clockJ (k+2)) i = zz) :
    InsideR R n (k+2) (step k a x y) := by
  have r (j : P) (m : j ∈ shell k) : j ∈ shell R :=
    (domain n R j).mpr (reachMono (pair n) (by omega : k ≤ R) ((domain n k j).mp m))
  intro p h
  rw [jets]
  refine valid_advance (hx p h) (hy p h) ?_ ?_ ?_
  · exact valid_lap p (valid_clip (k:=k) (a:=fun j => (jets n (k+1) j).area)
      (fun j m => (hy j (r j m)).area) (fun i m => (off_uv n (by omega) k i m).2))
  · have u := valid_lap p (valid_clip (k:=k) (n:=n) (a:=extra n (k+1) (clockJ (k+2)))
      (f:=fun j => (y j).c.sub (clockI a j))
      (fun j m => (hy j (r j m)).c.sub (valid_clock t n j (r j m))) off)
    unfold extra at u
    rw [Jet.remove_radial _ (misses_source n R hn _ ((domain n R p).mp h)),
        Jet.remove_radial _ (misses_source n R hn _ ((mirror_domain n R p).mp h))] at u
    exact u
  · exact valid_lap p (valid_clip (k:=k) (a:=fun j => (jets n (k+1) j).u)
      (fun j m => (hy j (r j m)).u) (fun i m => (off_uv n (by omega) k i m).1))


def powerI : ℕ → C
  | 0 => lit 1
  | 1 => aI
  | k+2 => (powerI (k+1)).mul aI

theorem power_encloses (k : ℕ) : (powerI k).ok (A0^k) := by
  induction k with
  | zero => simpa [powerI] using lit_ok 1
  | succ k ih =>
    cases k with
    | zero => simpa [powerI] using a_ok
    | succ k => rw [powerI,pow_succ]; exact ih.mul a_ok

/-- Uncached semantics. The layer index is the jet index, one below
the endpoint. Only the clipped residuals travel across the shell. -/
def layers : ℕ → P → Pack
  | 0 => start
  | 1 => marked
  | k+2 => step k (powerI (k+2)) (layers k) (layers (k+1))

theorem valid_layers {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R+1) :
    InsideR R n k (layers k) := by
  induction k using Nat.twoStepInduction with
  | zero => exact valid_start n hn
  | one => exact valid_marked n hn
  | more k hx hy =>
    rw [layers]
    exact valid_step hn (by omega) (hx (by omega)) (hy (by omega))
      (power_encloses _) (bath_outside n (by omega) k)

def fieldR (k : ℕ) := restrictJ k (fun p => (layers (k+1) p).area)

theorem valid_fields {n R : ℕ} (hn : R < n) (k : ℕ) (hk : k ≤ R) (p : P) :
    (fieldR k p).valid R n (jets n (k+1) (loc n p)).area
      (jets n (k+1) (flip n (loc n p))).area := by
  have v := valid_layers hn (k+1) (by omega)
  apply valid_clip (a:=fun j => (jets n (k+1) j).area)
  · intro j m
    exact (v j ((domain n R j).mpr (reachMono (pair n) hk ((domain n k j).mp m)))).area
  exact fun i m => (off_uv n (by omega) k i m).2

end Drift.Certificate.Cert
end LeanNewton.Weak
end
