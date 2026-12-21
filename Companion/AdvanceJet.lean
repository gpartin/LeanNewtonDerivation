import Companion.SourceJet
import Companion.RadiusTwo
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1200000
namespace Drift.Certificate

structure Quad where
  p : Jet
  c : Jet
  u : Jet
  v : Jet

def Quad.area (a : Quad) := (a.u.times a.p).sub (a.c.times a.v)
def Quad.tracks (a : Quad) (x : ℝ → Q) (i : CubicSite) :=
  a.p.tracks (fun s => (x s).psi i 2) ∧ a.c.tracks (fun s => (x s).chi i 2) ∧
  a.u.tracks (fun s => (x s).chi i 0) ∧ a.v.tracks (fun s => (x s).psi i 0)

theorem Quad.area_tracks {a : Quad} {x : ℝ → Q} {i : CubicSite} (h : a.tracks x i) :
    a.area.tracks (fun s => W (x s) i 1) :=
  (h.2.2.1.times h.1).sub (h.2.1.times h.2.2.2)

def advanceJet (x y : CubicSite → Quad) (i : CubicSite) : Quad :=
  let w := Jet.L (fun j => (y j).area) i
  let m := Jet.well (y i).p (y i).c
  let b := Jet.densityPair (y i).p (y i).c
  let t : ℂ := 1/361
  let step (a prev force : Jet) := ((a.scale 2).sub prev).plus (force.scale t)
  let spring (a : CubicSite → Jet) := (Jet.L a i).scale 2
  let twistP := ((y i).c.bar.times w).scale (2/361)
  let twistC := ((y i).p.bar.times w).scale (2/361)
  let drag (r a : Jet) := (r.scale (-1)).times a
  ⟨step (y i).p (x i).p (drag b (y i).p),
   step (y i).c (x i).c ((drag m (y i).c).sub (spring fun j => (y j).c)),
   step (y i).u (x i).u (((drag m (y i).u).sub twistC).sub (spring fun j => (y j).u)),
   step (y i).v (x i).v ((drag b (y i).v).plus twistP)⟩

theorem advance_tracks {x y : CubicSite → Quad} {X Y : ℝ → Q}
    (hx : ∀ j, (x j).tracks X j) (hy : ∀ j, (y j).tracks Y j) (i : CubicSite) :
    (advanceJet x y i).tracks (fun s => rows 0 (X s) (Y s)) i := by
  obtain ⟨ap,ac,au,av⟩ := hx i
  obtain ⟨p,c,u,v⟩ := hy i
  have w := Jet.lap_tracks (fun j => (y j).area) (fun s => W (Y s)) 1
    (fun j => Quad.area_tracks (hy j)) i
  have sc := Jet.lap_tracks (fun j => (y j).c) (fun s => (Y s).chi) 2 (fun j => (hy j).2.1) i
  have su := Jet.lap_tracks (fun j => (y j).u) (fun s => (Y s).chi) 0 (fun j => (hy j).2.2.1) i
  have m := (Jet.well_tracks p c).scale (-1)
  have b := (Jet.density_tracks p c).scale (-1)
  have hp := ((p.scale 2).sub ap).plus ((b.times p).scale (1/361))
  have hc := ((c.scale 2).sub ac).plus (((m.times c).sub (sc.scale 2)).scale (1/361))
  have hu := ((u.scale 2).sub au).plus ((((m.times u).sub
    ((p.bar.times w).scale (2/361))).sub (su.scale 2)).scale (1/361))
  have hv := ((v.scale 2).sub av).plus (((b.times v).plus
    ((c.bar.times w).scale (2/361))).scale (1/361))
  refine ⟨?_,?_,?_,?_⟩
  · convert hp using 1
    · rfl
    funext s
    simp [rows,twist,mass]
  · convert hc using 1
    · rfl
    funext s
    simp [rows,twist,mass]
  · convert hu using 1
    · rfl
    funext s
    simp [rows,twist,mass]
    ring
  · convert hv using 1
    · rfl
    funext s
    simp [rows,twist,mass]

end Drift.Certificate
end LeanNewton.Weak
end
