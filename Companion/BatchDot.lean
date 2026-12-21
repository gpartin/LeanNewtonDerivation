import Companion.BatchDriver
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

theorem fromBand (k : ℕ) (p : P) (s : Key) (b : B) (q : P)
    (h : onBand k p s b) (e : subKey (.one q) s = true) :
    see q (fieldR k p) = b.w := congrArg B.w (h q (below e rfl))

def flow (k : ℕ) (p : P) (l : List C19Neighbor) :=
  tally (l.map fun i => (lit (wt i * jump i)).mul (fieldR k (shift p i)).v)
theorem flow_cons (k : ℕ) (p : P) (i : C19Neighbor) (is : List C19Neighbor)
    (s : Key) (b : B) (a c : C)
    (h : onBand k (shift p i) s b) (e : subKey (.one dummy) s = true)
    (g : flow k p is = a) (y : ((lit (wt i * jump i)).mul b.w.x).add a = c) :
    flow k p (i::is) = c := by
  have v : (fieldR k (shift p i)).v = b.w.x := congrArg V.x (fromBand _ _ _ _ _ h e)
  rw [← y,← g,← v]
  rfl
theorem flow_done (k : ℕ) (p : P) (a : C) (h : flow k p (List.ofFn id) = a) :
    pushR k p = a := by
  simpa only [flow,pushR,List.map_ofFn,Function.comp_def,id_eq] using h

def contraction (k : ℕ) (q : P) (ps : List P) :=
  tally (ps.map fun p => ((fieldR k p).s q).conj.mul (pushR k p))
theorem dot_step (k : ℕ) (q p : P) (ps : List P) (s : Key) (b : B) (w a c : C)
    (h : onBand k p s b) (e : subKey (.one q) s = true)
    (u : pushR k p = w) (g : contraction k q ps = a)
    (y : (b.w.y.conj.mul w).add a = c) : contraction k q (p::ps) = c := by
  have v : (fieldR k p).s q = b.w.y := congrArg V.y (fromBand _ _ _ _ _ h e)
  rw [← y,← g,← v,← u]
  rfl

theorem dot_skip (k : ℕ) (q p : P) (ps : List P) (m : ℕ) (b : B) (a : C)
    (h : onBand k p (.away m) b) (e : subKey (.one q) (.away m) = true)
    (z : b.w.y = lit 0) (g : contraction k q ps = a) :
    contraction k q (p::ps) = a := by
  have v : (fieldR k p).s q = lit 0 := (congrArg V.y (fromBand _ _ _ _ _ h e)).trans z
  change (((fieldR k p).s q).conj.mul (pushR k p)).add (contraction k q ps) = a
  rw [v,g]
  generalize pushR k p = w
  rcases w with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simp [lit,realC,num,C.add,C.conj,C.mul,R.mul,R.neg,R.add]

theorem dot_end (k : ℕ) (q : P) (ps : List P) (a : C)
    (d : shell k = ps) (h : contraction k q ps = a) : coeffR k q = a := by
  unfold coeffR
  rw [d]
  exact h
theorem net_begin (q : P) (a c : C) (h : coeffR 0 q = a) (t : a.neg = c) :
    netCol q 0 = c := by rw [netCol,h,t]
theorem net_add (k : ℕ) (q : P) (a b c : C) (h : netCol q k = a)
    (g : coeffR (k+1) q = b) (t : a.add b = c) :
    netCol q (k+1) = c := by rw [netCol,h,g,t]

def passes (k : ℕ) (q : P) := 0 ≤ (netCol q k).im.l ∧ (q ≠ origin ∨ 0 < (netCol q k).im.l)
def covers (k : ℕ) (qs : List P) := ∀ q ∈ qs, passes k q
theorem row_done (k : ℕ) (q : P) (a : C) (e : netCol q k = a)
    (u : decide (0 ≤ a.im.l ∧ (q ≠ origin ∨ 0 < a.im.l)) = true) :
    passes k q := by unfold passes; rw [e]; exact of_decide_eq_true u
theorem no_rows (k : ℕ) : covers k [] := by simp [covers]
theorem next_row (k : ℕ) (q : P) (qs : List P) (u : passes k q)
    (v : covers k qs) : covers k (q::qs) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · exact u
  · exact v p h
theorem join_rows (k : ℕ) (a b : List P) (h : covers k a) (g : covers k b) :
    covers k (a ++ b) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h p) (g p)
theorem finish_rows (k : ℕ) (ps : List P) (d : shell k = ps)
    (ok : covers k (ps.filter fun p => decide (p.2.1 ≤ p.2.2))) : checkCols k = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have e := ok q (by simpa only [columns,d] using hq)
  simp only [Bool.and_eq_true,decide_eq_true_eq,netTable_eq]
  exact e
