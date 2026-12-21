import Companion.SignedCache

/- A jet at one Green coordinate. Retain both endpoints of every
interval. Equal projected jets can share one arithmetic proof. -/
namespace LeanNewton.Weak.Drift.Certificate.Cert
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace Finite

structure V where
  x : C
  y : C
def see (q : P) (a : J) : V := ⟨a.v,a.s q⟩
def V.lift (v : V) : J := ⟨v.x,fun _ => v.y⟩
structure B where
  w : V
  l : V
  d : V

def sample (q : P) (a b c : J) : B := ⟨see q a,see q b,see q c⟩
def empty := sample origin zJ zJ zJ
def B.combine (a b : B) (k : ℤ) (r : B) :=
  let t (x y z : V) := see origin (((x.lift.sub y.lift).scale (lit k)).plus z.lift)
  B.mk (t a.w b.w r.w) (t a.l b.l r.l) (t a.d b.d r.d)

def sum (a : B) (l : List (ℤ × B)) :=
  l.foldr (fun t r => a.combine t.2 t.1 r) empty

theorem sum_eq (q p : P) (w l d : P → J) :
    sample q (lapJ w p) (lapJ l p) (lapJ d p) =
    sum (sample q (w p) (l p) (d p)) ((List.ofFn id : List C19Neighbor).map
      fun i => (wt i, sample q (w (shift p i)) (l (shift p i)) (d (shift p i)))) := by
  let f (v : P → J) (i : C19Neighbor) := ((v p).sub (v (shift p i))).scale (lit (wt i))
  let g (v : P → J) (is : List C19Neighbor) := (is.map (f v)).foldr J.plus zJ
  have h (is : List C19Neighbor) :
      sample q (g w is) (g l is) (g d is) =
      sum (sample q (w p) (l p) (d p)) (is.map
        fun i => (wt i, sample q (w (shift p i)) (l (shift p i)) (d (shift p i)))) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      unfold sum at ih ⊢
      rw [List.map_cons,List.foldr_cons,← ih]
      rfl
  simpa only [g,List.map_ofFn,Function.comp_def,id_eq,lapJ,accum,f] using h (List.ofFn id)

def raw (k : ℕ) (a : C) (y : P → Pack) (q p : P) :=
  sample q (restrictJ k (fun j => (y j).area) p)
    (restrictJ k (fun j => (y j).c.sub (clockI a j)) p)
    (restrictJ k (fun j => (y j).u) p)
def lapB (b : P → B) (p : P) :=
  sum (b p) ((List.ofFn id : List C19Neighbor).map fun i => (wt i,b (shift p i)))
def act (x y : Pack) (b : B) := advance x y b.w.lift b.l.lift b.d.lift
def raw0 := raw 0 (aI.mul aI) marked
def raw1 := raw 1 ((aI.mul aI).mul aI) first

structure M where
  p : V
  c : V
  u : V
  v : V
def M.lift (x : M) : Pack := ⟨x.p.lift,x.c.lift,x.u.lift,x.v.lift⟩
def snap (q : P) (x : Pack) : M := ⟨see q x.p,see q x.c,see q x.u,see q x.v⟩

def tick (x y : M) (b : B) := snap origin (act x.lift y.lift b)
theorem project (q : P) (x y : Pack) (w l d : J) :
    snap q (advance x y w l d) =
      tick (snap q x) (snap q y) (sample q w l d) := by
  simp only [snap,tick,act,sample,M.lift,V.lift,see,advance,J.well,J.den,J.sq,
    J.fifth,J.bar,J.sub,J.plus,J.scale,J.times,baseJ]

theorem tick_eq (k : ℕ) (a : C) (x y : P → Pack) (q p : P) :
    snap q (step k a x y p) = tick (snap q (x p)) (snap q (y p))
      (lapB (raw k a y q) p) := by
  unfold lapB raw
  rw [← sum_eq q p (restrictJ k (fun j => (y j).area))
    (restrictJ k (fun j => (y j).c.sub (clockI a j))) (restrictJ k (fun j => (y j).u))]
  exact project q (x p) (y p) _ _ _

def stage (q p : P) := snap q (first p)
def axial (q p : P) := see q (clockI ((aI.mul aI).mul aI) p)
def band (x : M) (c : V) := sample origin x.lift.area (x.lift.c.sub c.lift) x.lift.u
def finish (x : M) := see origin x.lift.area

theorem first_eq (q p : P) :
    stage q p = tick (snap q (start p)) (snap q (marked p)) (lapB (raw0 q) p) :=
  tick_eq 0 (aI.mul aI) start marked q p

theorem middle_proj (q : P) (x : Pack) (c : J) :
    sample q x.area (x.c.sub c) x.u = band (snap q x) (see q c) := by
  simp only [snap,sample,band,M.lift,V.lift,see,Pack.area,J.sub,J.times]

theorem middle_eq (q p : P) (h : p ∈ shell 1) :
    raw1 q p = band (stage q p) (axial q p) := by
  unfold raw1 raw restrictJ
  simp only [ite_eq_left h]
  exact middle_proj q (first p) _

theorem outside_eq (q p : P) (h : p ∉ shell 1) :
    raw1 q p = empty := by
  unfold raw1 raw restrictJ
  simp only [ite_eq_right h]
  rfl

def final (q p : P) := see q (result p)
theorem finish_proj (q : P) (a : Pack) : see q a.area = finish (snap q a) := by
  simp only [snap,see,finish,Pack.area,M.lift,V.lift,J.sub,J.times]

theorem final_eq (q p : P) (h : p ∈ radiusTwo) :
    final q p = finish (tick (snap q (marked p)) (stage q p) (lapB (raw1 q) p)) := by
  have u : p ∈ shell 2 := h
  unfold final result restrictJ
  rw [ite_eq_left u]
  exact (finish_proj q (second p)).trans
    (congrArg finish (tick_eq 1 ((aI.mul aI).mul aI) marked first q p))
end Finite

end LeanNewton.Weak.Drift.Certificate.Cert
