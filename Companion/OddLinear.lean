import Companion.SignedIntervals
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1600000
namespace Drift.Certificate
namespace Cert

def reps : Finset P := (bounds.map coords).toFinset
def combine (n : ℕ) (f : P → ℂ) := ∑ p ∈ reps, f p * (gap n (loc n p):ℂ)
structure J where
  v : C
  s : P → C

def J.ok (u : J) (n : ℕ) (a b : Jet) :=
  a.val = b.val ∧ u.v.ok a.val ∧
  ∃ f : P → ℂ, (∀ p, (u.s p).ok (f p)) ∧ combine n f = a.slope - b.slope

def J.plus (a b : J) : J := ⟨a.v.add b.v,fun p => (a.s p).add (b.s p)⟩
def J.sub (a b : J) : J := ⟨a.v.add b.v.neg,fun p => (a.s p).add (b.s p).neg⟩
def J.times (a b : J) : J :=
  ⟨a.v.mul b.v,fun p => ((a.s p).mul b.v).add (a.v.mul (b.s p))⟩
def J.bar (a : J) : J := ⟨a.v.conj,fun p => (a.s p).conj⟩
def J.scale (k : C) (a : J) : J := ⟨k.mul a.v,fun p => k.mul (a.s p)⟩
def baseJ (k : C) : J := ⟨k,fun _ => lit 0⟩
def baseJet (x : ℂ) : Jet := ⟨x,0⟩

variable {u v : J} {n : ℕ} {a b x y : Jet}

theorem base_ok {k : C} {z : ℂ} (h : k.ok z) :
    (baseJ k).ok n (baseJet z) (baseJet z) :=
  ⟨rfl,h,fun _ => 0,fun _ => zero_ok,by simp [combine,baseJet]⟩

theorem J.ok.plus (p : u.ok n a b) (q : v.ok n x y) :
    (u.plus v).ok n (a.plus x) (b.plus y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· + ·) e r,h.add t,fun i => f i + g i,fun i => (F i).add (G i),?_⟩
  simp only [combine,add_mul,Finset.sum_add_distrib,Jet.plus] at m l ⊢
  rw [m,l]; ring

theorem J.ok.sub (p : u.ok n a b) (q : v.ok n x y) :
    (u.sub v).ok n (a.sub x) (b.sub y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· - ·) e r,h.add t.neg,fun i => f i - g i,fun i => (F i).add (G i).neg,?_⟩
  simp only [combine,sub_mul,Finset.sum_sub_distrib,Jet.sub] at m l ⊢
  rw [m,l]; ring

theorem J.ok.scale {k : C} {z : ℂ} (h : k.ok z) (p : u.ok n a b) :
    (u.scale k).ok n (a.scale z) (b.scale z) := by
  obtain ⟨e,t,f,F,m⟩ := p
  refine ⟨congrArg (z * ·) e,h.mul t,fun i => z * f i,fun i => h.mul (F i),?_⟩
  simp only [combine,mul_assoc,← Finset.mul_sum,Jet.scale] at m ⊢
  rw [m,mul_sub]

theorem J.ok.bar (p : u.ok n a b) : u.bar.ok n a.bar b.bar := by
  obtain ⟨e,t,f,F,m⟩ := p
  refine ⟨congrArg star e,t.conj,fun i => star (f i),fun i => (F i).conj,?_⟩
  simpa [combine,Jet.bar] using congrArg star m

theorem J.ok.times (p : u.ok n a b) (q : v.ok n x y) :
    (u.times v).ok n (a.times x) (b.times y) := by
  obtain ⟨e,h,f,F,m⟩ := p
  obtain ⟨r,t,g,G,l⟩ := q
  refine ⟨congrArg₂ (· * ·) e r,h.mul t,fun i => f i * x.val + a.val * g i,
    fun i => ((F i).mul t).add (h.mul (G i)),?_⟩
  calc
    _ = combine n f * x.val + a.val * combine n g := by
      simp only [combine,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros; ring
    _ = _ := by rw [m,l]; simp only [Jet.times,e,r]; ring

end Cert

end Drift.Certificate
end LeanNewton.Weak
end
