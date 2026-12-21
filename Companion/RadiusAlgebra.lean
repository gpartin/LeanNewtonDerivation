import Companion.ClockLoss

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

/-- A variable set of independent reflected inputs, rather than the
radius-two enumeration in OddLinear. All numerical operations on J and
Pack are shared with the checked radius-two calculation. -/
def basis (R : ℕ) := (shell R).toFinset.filter fun p => p.2.1 ≤ p.2.2
def assemble (R n : ℕ) (f : P → ℂ) := ∑ p ∈ basis R, f p * (gap n (loc n p):ℂ)

def J.valid (u : J) (R n : ℕ) (a b : Jet) :=
  a.val = b.val ∧ u.v.ok a.val ∧
  ∃ f : P → ℂ, (∀ p, (u.s p).ok (f p)) ∧ assemble R n f = a.slope - b.slope

variable {R : ℕ}
variable {u v : J} {n : ℕ} {a b x y : Jet}

theorem valid_base {k : C} {z : ℂ} (h : k.ok z) :
    (baseJ k).valid R n (baseJet z) (baseJet z) :=
  ⟨rfl,h,fun _ => 0,fun _ => zero_ok,by simp [assemble,baseJet]⟩

theorem J.valid.plus (p : u.valid R n a b) (q : v.valid R n x y) :
    (u.plus v).valid R n (a.plus x) (b.plus y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· + ·) e r,h.add t,fun i => f i + g i,fun i => (F i).add (G i),?_⟩
  simp only [assemble,add_mul,Finset.sum_add_distrib,Jet.plus] at m l ⊢
  rw [m,l]; ring

theorem J.valid.sub (p : u.valid R n a b) (q : v.valid R n x y) :
    (u.sub v).valid R n (a.sub x) (b.sub y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· - ·) e r,h.add t.neg,fun i => f i - g i,fun i => (F i).add (G i).neg,?_⟩
  simp only [assemble,sub_mul,Finset.sum_sub_distrib,Jet.sub] at m l ⊢
  rw [m,l]; ring

theorem J.valid.scale {k : C} {z : ℂ} (h : k.ok z) (p : u.valid R n a b) :
    (u.scale k).valid R n (a.scale z) (b.scale z) := by
  obtain ⟨e,t,f,F,m⟩ := p
  refine ⟨congrArg (z * ·) e,h.mul t,fun i => z * f i,fun i => h.mul (F i),?_⟩
  simp only [assemble,mul_assoc,← Finset.mul_sum,Jet.scale] at m ⊢
  rw [m,mul_sub]

theorem J.valid.bar (p : u.valid R n a b) : u.bar.valid R n a.bar b.bar := by
  obtain ⟨e,t,f,F,m⟩ := p
  refine ⟨congrArg star e,t.conj,fun i => star (f i),fun i => (F i).conj,?_⟩
  simpa [assemble,Jet.bar] using congrArg star m

theorem J.valid.times (p : u.valid R n a b) (q : v.valid R n x y) :
    (u.times v).valid R n (a.times x) (b.times y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· * ·) e r,h.mul t,fun i => f i * x.val + a.val * g i,
    fun i => ((F i).mul t).add (h.mul (G i)),?_⟩
  calc
    _ = assemble R n f * x.val + a.val * assemble R n g := by
      simp only [assemble,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    _ = _ := by rw [m,l]; simp only [Jet.times,e,r]; ring

theorem J.valid.sq (p : u.valid R n a b) : u.sq.valid R n (normJ a) (normJ b) := by
  have e (z : Jet) : normJ z = z.bar.times z := by
    unfold normJ Jet.times Jet.bar
    apply congrArg₂ Jet.mk <;> apply Complex.ext <;>
      simp [ns,Complex.normSq_apply,Complex.mul_im,Complex.mul_re] <;> ring
  rw [e,e]
  exact p.bar.times p

theorem J.valid.fifth (p : u.valid R n a b) : u.fifth.valid R n (powJ a) (powJ b) := by
  have e (z : Jet) : powJ z = ((z.times z).times (z.times z)).times z := by
    simp only [powJ,Jet.times]
    congr 1 <;> ring
  rw [e,e]
  exact ((p.times p).times (p.times p)).times p

theorem J.valid.den (p : u.valid R n a b) (q : v.valid R n x y) :
    (u.den v).valid R n (Jet.densityPair a x) (Jet.densityPair b y) := by
  simpa only [J.den,normJ,Jet.plus,Jet.densityPair,Complex.ofReal_add] using q.sq.plus p.sq

theorem J.valid.well (p : u.valid R n a b) (q : v.valid R n x y) :
    (u.well v).valid R n (Jet.well a x) (Jet.well b y) := by
  have h : (lit 361).ok 361 := by simpa using lit_ok 361
  have e (j k : Jet) : Jet.well j k =
      (normJ j).plus ((powJ ((normJ k).sub (baseJet 361))).scale ↑(3/19^8:ℝ)) := by
    simp only [Jet.well,Jet.plus,normJ,Jet.scale,powJ,baseJet,Jet.sub,sub_zero]
    push_cast
    congr 1 <;> ring
  rw [e,e]
  exact p.sq.plus ((q.sq.sub (valid_base h)).fifth.scale (real_ok wellI_ok))

theorem valid_accum {n : ℕ} {f : C19Neighbor → J} {a b : C19Neighbor → Jet}
    (h : ∀ d, (f d).valid R n (a d) (b d)) :
    (accum f).valid R n (collect a) (collect b) := by
  have t (l : List C19Neighbor) :
      ((l.map f).foldr J.plus zJ).valid R n
        ⟨(l.map (fun d => (a d).val)).sum,(l.map (fun d => (a d).slope)).sum⟩
        ⟨(l.map (fun d => (b d).val)).sum,(l.map (fun d => (b d).slope)).sum⟩ := by
    induction l with
    | nil => exact valid_base zero_ok
    | cons d l ih => exact (h d).plus ih
  simpa only [List.map_ofFn,Function.comp_def,List.sum_ofFn,id_eq,accum,collect] using t (List.ofFn id)

theorem valid_lap {n : ℕ} {f : P → J} {a : CubicSite → Jet} (p : P)
    (h : ∀ q, (f q).valid R n (a (loc n q)) (a (flip n (loc n q)))) :
    (lapJ f p).valid R n (Jet.L a (loc n p)) (Jet.L a (flip n (loc n p))) := by
  let i := loc n p
  have e : Jet.L a (flip n i) = collect (fun d => lapTerm a (flip n i) (flipDir d)) := by
    unfold Jet.L collect
    apply congrArg₂ Jet.mk <;> exact (Equiv.sum_comp flipDir _).symm
  rw [e]
  apply valid_accum (a:=lapTerm a i)
  intro d
  have z : (lit (wt d)).ok (c19Weight d) := by rw [weightZ]; exact_mod_cast lit_ok (wt d)
  have r : nb (flip n i) (flipDir d) = flip n (nb i d) := (mirroredNeighbor _ _ _).symm
  unfold lapTerm
  rw [r,keepWeight]
  unfold i
  rw [loc_step]
  exact ((h p).sub (h (shift p d))).scale z

structure Pack.valid (a : Pack) (R n : ℕ) (x y : Quad) : Prop where
  p : a.p.valid R n x.p y.p
  c : a.c.valid R n x.c y.c
  u : a.u.valid R n x.u y.u
  v : a.v.valid R n x.v y.v

theorem Pack.valid.area {a : Pack} {x y : Quad} (p : a.valid R n x y) :
    a.area.valid R n x.area y.area := (p.u.times p.p).sub (p.c.times p.v)

theorem valid_advance {a b : Pack} {w l d : J} {x y : CubicSite → Quad} {i j : CubicSite}
    (h : a.valid R n (x i) (x j)) (k : b.valid R n (y i) (y j))
    (W : w.valid R n (Jet.L (fun r => (y r).area) i) (Jet.L (fun r => (y r).area) j))
    (L : l.valid R n (Jet.L (fun r => (y r).c) i) (Jet.L (fun r => (y r).c) j))
    (D : d.valid R n (Jet.L (fun r => (y r).u) i) (Jet.L (fun r => (y r).u) j)) :
    (advance a b w l d).valid R n (advanceJet x y i) (advanceJet x y j) := by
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

end Drift.Certificate.Cert
end LeanNewton.Weak
end
