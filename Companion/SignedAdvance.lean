import Companion.SignedLap
import Companion.SignedWell
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

structure Pack where
  p : J
  c : J
  u : J
  v : J

def Pack.area (x : Pack) := (x.u.times x.p).sub (x.c.times x.v)
structure Pack.ok (a : Pack) (n : ℕ) (x y : Quad) : Prop where
  p : a.p.ok n x.p y.p
  c : a.c.ok n x.c y.c
  u : a.u.ok n x.u y.u
  v : a.v.ok n x.v y.v

def advance (x y : Pack) (w l d : J) : Pack :=
  let m := J.well y.p y.c
  let b := J.den y.p y.c
  let t := realC timI
  let step (a prev force : J) := ((a.scale (lit 2)).sub prev).plus (force.scale t)
  let twistP := (y.c.bar.times w).scale ((lit 2).mul t)
  let twistC := (y.p.bar.times w).scale ((lit 2).mul t)
  let drag (r a : J) := (r.scale (lit (-1))).times a
  ⟨step y.p x.p (drag b y.p),
   step y.c x.c ((drag m y.c).sub (l.scale (lit 2))),
   step y.u x.u (((drag m y.u).sub twistC).sub (d.scale (lit 2))),
   step y.v x.v ((drag b y.v).plus twistP)⟩

variable {n : ℕ}
theorem Pack.ok.area {a : Pack} {x y : Quad} (p : a.ok n x y) :
    a.area.ok n x.area y.area := (p.u.times p.p).sub (p.c.times p.v)

theorem advance_ok {a b : Pack} {w l d : J} {x y : CubicSite → Quad} {i j : CubicSite}
    (h : a.ok n (x i) (x j)) (k : b.ok n (y i) (y j))
    (W : w.ok n (Jet.L (fun r => (y r).area) i) (Jet.L (fun r => (y r).area) j))
    (L : l.ok n (Jet.L (fun r => (y r).c) i) (Jet.L (fun r => (y r).c) j))
    (D : d.ok n (Jet.L (fun r => (y r).u) i) (Jet.L (fun r => (y r).u) j)) :
    (advance a b w l d).ok n (advanceJet x y i) (advanceJet x y j) := by
  have two : (lit 2).ok 2 := by simpa using lit_ok 2
  have minus : (lit (-1)).ok (-1) := by simpa using lit_ok (-1)
  have t : (realC timI).ok (1/361) := by simpa using real_ok timI_ok
  have r : ((lit 2).mul (realC timI)).ok (2/361) := by
    convert two.mul t using 1
    norm_num
  have m := (k.p.well k.c).scale minus
  have u := (k.p.den k.c).scale minus
  exact ⟨((k.p.scale two).sub h.p).plus ((u.times k.p).scale t),
    ((k.c.scale two).sub h.c).plus (((m.times k.c).sub (L.scale two)).scale t),
    ((k.u.scale two).sub h.u).plus ((((m.times k.u).sub ((k.p.bar.times W).scale r)).sub
      (D.scale two)).scale t),
    ((k.v.scale two).sub h.v).plus (((u.times k.v).plus ((k.c.bar.times W).scale r)).scale t)⟩

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
