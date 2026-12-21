import Companion.FarKernel
noncomputable section
namespace LeanNewton.Far
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LeanNewton.Weak LeanNewton.Weak.Drift LeanNewton.Weak.Drift.Certificate
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 700000

open LightDeflection.PairReflection

/-- Mirror values agree off the source. Their source derivatives can differ,
with a well-defined far-field coefficient. -/
def Stable (a b : ℕ → Jet) : Prop :=
  (∃ x, ∀ᶠ n in atTop, (a n).val = x ∧ (b n).val = x) ∧
  ∃ l : ℂ, Tendsto (fun n : ℕ => (n:ℂ)^2*((a n).slope-(b n).slope)) atTop (𝓝 l)

namespace Stable
variable {a b c d : ℕ → Jet}
theorem plus (h : Stable a b) (k : Stable c d) :
    Stable (fun n => (a n).plus (c n)) (fun n => (b n).plus (d n)) := by
  obtain ⟨⟨x,u⟩,X,t⟩ := h
  obtain ⟨⟨y,v⟩,Y,r⟩ := k
  refine ⟨⟨x+y,?_⟩,_,(t.add r).congr' ?_⟩
  · filter_upwards [u,v] with n i j
    simp only [Jet.plus,i.1,i.2,j.1,j.2,and_self]
  filter_upwards with n
  simp only [Jet.plus]
  ring

theorem sub (h : Stable a b) (k : Stable c d) :
    Stable (fun n => (a n).sub (c n)) (fun n => (b n).sub (d n)) := by
  obtain ⟨⟨x,u⟩,X,t⟩ := h
  obtain ⟨⟨y,v⟩,Y,r⟩ := k
  refine ⟨⟨x-y,?_⟩,_,(t.sub r).congr' ?_⟩
  · filter_upwards [u,v] with n i j
    simp only [Jet.sub,i.1,i.2,j.1,j.2,and_self]
  filter_upwards with n
  simp only [Jet.sub]
  ring

theorem times (h : Stable a b) (k : Stable c d) :
    Stable (fun n => (a n).times (c n)) (fun n => (b n).times (d n)) := by
  obtain ⟨⟨x,u⟩,X,t⟩ := h
  obtain ⟨⟨y,v⟩,Y,r⟩ := k
  refine ⟨⟨x*y,?_⟩,_,((t.mul_const y).add (r.const_mul x)).congr' ?_⟩
  · filter_upwards [u,v] with n i j
    simp only [Jet.times,i.1,i.2,j.1,j.2,and_self]
  filter_upwards [u,v] with n i j
  simp only [Jet.times,i.1,i.2,j.1,j.2]
  ring

theorem scale (h : Stable a b) (z : ℂ) :
    Stable (fun n => (a n).scale z) (fun n => (b n).scale z) := by
  obtain ⟨⟨x,u⟩,X,t⟩ := h
  refine ⟨⟨z*x,?_⟩,_,(t.const_mul z).congr fun n => ?_⟩
  · filter_upwards [u] with n i
    simp [Jet.scale,i.1,i.2]
  simp only [Jet.scale]; ring

theorem bar (h : Stable a b) : Stable (fun n => (a n).bar) (fun n => (b n).bar) := by
  obtain ⟨⟨x,u⟩,X,t⟩ := h
  refine ⟨⟨star x,?_⟩,_,t.star.congr fun n => ?_⟩
  · filter_upwards [u] with n i
    simp [Jet.bar,i.1,i.2]
  simp [Jet.bar,mul_comm]

private theorem normRate (x : Jet) : (x.bar.times x).slope = ↑(ns x.val x.slope) := by
  apply Complex.ext <;> simp [Jet.times,Jet.bar,ns] <;> ring

theorem density (h : Stable a b) (k : Stable c d) :
    Stable (fun n => Jet.densityPair (a n) (c n)) (fun n => Jet.densityPair (b n) (d n)) := by
  obtain ⟨_,X,t⟩ := (k.bar.times k).plus (h.bar.times h)
  obtain ⟨x,u⟩ := h.1
  obtain ⟨y,v⟩ := k.1
  refine ⟨⟨↑(Complex.normSq y + Complex.normSq x),?_⟩,X,?_⟩
  · filter_upwards [u,v] with n i j
    simp [Jet.densityPair,i.1,i.2,j.1,j.2]
  simpa only [Jet.plus,normRate,Jet.densityPair,Complex.ofReal_add] using t

theorem well (h : Stable a b) (k : Stable c d) :
    Stable (fun n => Jet.well (a n) (c n)) (fun n => Jet.well (b n) (d n)) := by
  obtain ⟨_,X,t⟩ := h.bar.times h
  obtain ⟨_,Y,r⟩ := k.bar.times k
  obtain ⟨x,u⟩ := h.1
  obtain ⟨y,v⟩ := k.1
  refine ⟨⟨↑(Complex.normSq x + 3*(Complex.normSq y-361)^5/19^8:ℝ),?_⟩,_,
    (t.add (r.const_mul (↑(15*(Complex.normSq y-361)^4/19^8:ℝ):ℂ))).congr' ?_⟩
  · filter_upwards [u,v] with n i j
    simp [Jet.well,i.1,i.2,j.1,j.2]
  filter_upwards [v] with n j
  simp only [normRate,Jet.well,j.1,j.2]
  push_cast; ring

end Stable

private theorem collectStable (a b : ℕ → C19Neighbor → Jet)
    (h : ∀ d, Stable (fun n => a n d) (fun n => b n d)) :
    Stable (fun n => Cert.collect (a n)) (fun n => Cert.collect (b n)) := by
  have t (l : List C19Neighbor) :
      Stable (fun n => ⟨(l.map fun d => (a n d).val).sum,(l.map fun d => (a n d).slope).sum⟩)
        (fun n => ⟨(l.map fun d => (b n d).val).sum,(l.map fun d => (b n d).slope).sum⟩) := by
    induction l with
    | nil => exact ⟨⟨0,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩,0,by simp⟩
    | cons d l ih => exact (h d).plus ih
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn,id_eq,Cert.collect] using t (List.ofFn id)

private theorem lapStable (f : ℕ → CubicSite → Jet)
    (h : ∀ p, Stable (fun n => f n (loc n p)) (fun n => f n (Weak.flip n (loc n p)))) (p : P) :
    Stable (fun n => Jet.L (f n) (loc n p)) (fun n => Jet.L (f n) (Weak.flip n (loc n p))) := by
  have e (n : ℕ) : Jet.L (f n) (Weak.flip n (loc n p)) =
      Cert.collect (fun d => Cert.lapTerm (f n) (Weak.flip n (loc n p)) (flipDir d)) := by
    unfold Jet.L Cert.collect
    apply congrArg₂ Jet.mk <;> exact (Equiv.sum_comp flipDir _).symm
  simp_rw [e]
  apply collectStable (fun n => Cert.lapTerm (f n) (loc n p))
  intro d
  have r (n : ℕ) : nb (Weak.flip n (loc n p)) (flipDir d) = Weak.flip n (nb (loc n p) d) :=
    (mirroredNeighbor _ _ _).symm
  simp only [Cert.lapTerm,r,keepWeight,loc_step]
  exact ((h p).sub (h (shift p d))).scale _

structure Both (x y : ℕ → Quad) : Prop where
  p : Stable (fun n => (x n).p) (fun n => (y n).p)
  c : Stable (fun n => (x n).c) (fun n => (y n).c)
  u : Stable (fun n => (x n).u) (fun n => (y n).u)
  v : Stable (fun n => (x n).v) (fun n => (y n).v)

theorem Both.area {x y : ℕ → Quad} (h : Both x y) :
    Stable (fun n => (x n).area) (fun n => (y n).area) :=
  (h.u.times h.p).sub (h.c.times h.v)

private theorem away (p : P) : ∀ᶠ n in atTop, loc n p ≠ 0 := by
  filter_upwards [eventually_gt_atTop p.2.1.natAbs] with n hn
  intro e
  have t := congrFun e 1
  simp [loc,home,diagonal] at t
  omega

private theorem atom (p : P) (a b : ℂ) :
    Stable (fun n => ⟨a,(ker (loc n p):ℂ)*b⟩)
      (fun n => ⟨a,(ker (Weak.flip n (loc n p)):ℂ)*b⟩) := by
  obtain ⟨u,h⟩ := shiftedGap p
  refine ⟨⟨a,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩,_,
    (((Complex.continuous_ofReal.tendsto u).comp h).mul_const b).congr fun n => ?_⟩
  simp only [Function.comp_def,Weak.gap,greenDiff,Weak.flip,Weak.ker]
  push_cast; ring

private theorem fixedJet (x : ℂ) :
    Stable (fun _ => ⟨x,0⟩) (fun _ => ⟨x,0⟩) :=
  ⟨⟨x,Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩,0,by simp⟩

private theorem replaceBoth {x y a b : ℕ → Quad}
    (h : Both a b) (eq : ∀ᶠ n in atTop, x n = a n ∧ y n = b n) : Both x y := by
  have g (f : Quad → Jet) (hf : Stable (fun n => f (a n)) (fun n => f (b n))) :
      Stable (fun n => f (x n)) (fun n => f (y n)) := by
    obtain ⟨⟨v,hv⟩,l,t⟩ := hf
    refine ⟨⟨v,?_⟩,l,t.congr' ?_⟩
    · filter_upwards [eq,hv] with n e k
      rw [e.1,e.2]; exact k
    filter_upwards [eq] with n e
    rw [e.1,e.2]
  exact ⟨g Quad.p h.p,g Quad.c h.c,g Quad.u h.u,g Quad.v h.v⟩

theorem mirrorJets (k : ℕ) (p : P) :
    Both (fun n => jets n k (loc n p)) (fun n => jets n k (Weak.flip n (loc n p))) := by
  induction k using Nat.twoStepInduction generalizing p with
  | zero =>
    apply replaceBoth (a:=fun n => firstSeed (ker (loc n p)))
      (b:=fun n => firstSeed (ker (Weak.flip n (loc n p))))
      ⟨atom p _ _,atom p _ _,fixedJet 0,fixedJet 0⟩
    filter_upwards [away p,away (rf p)] with n i j
    rw [loc_flip] at j
    exact ⟨first_seed n _ i,first_seed n _ j⟩
  | one =>
    let u := Weak.mask 0 (loc 0 p)
    apply replaceBoth (a:=fun n => secondSeed u (ker (loc n p)))
      (b:=fun n => secondSeed u (ker (Weak.flip n (loc n p))))
      ⟨atom p _ _,atom p _ _,fixedJet _,fixedJet 0⟩
    filter_upwards [away p,away (rf p)] with n i j
    rw [loc_flip] at j
    rw [second_seed n _ i,second_seed n _ j,mask_flip]
    simp [u,Weak.mask,tag,Cert.identify]
  | more k h r =>
    have W := lapStable (fun n i => (jets n (k+1) i).area) (fun q => (r q).area) p
    have L := lapStable (fun n i => (jets n (k+1) i).c) (fun q => (r q).c) p
    have D := lapStable (fun n i => (jets n (k+1) i).u) (fun q => (r q).u) p
    have x := h p
    have y := r p
    have m := (y.p.well y.c).scale (-1)
    have u := (y.p.density y.c).scale (-1)
    exact ⟨((y.p.scale 2).sub x.p).plus ((u.times y.p).scale (1/361)),
      ((y.c.scale 2).sub x.c).plus (((m.times y.c).sub (L.scale 2)).scale (1/361)),
      ((y.u.scale 2).sub x.u).plus ((((m.times y.u).sub ((y.p.bar.times W).scale (2/361))).sub
        (D.scale 2)).scale (1/361)),
      ((y.v.scale 2).sub x.v).plus (((u.times y.v).plus ((y.c.bar.times W).scale (2/361))).scale (1/361))⟩

end LeanNewton.Far
end
