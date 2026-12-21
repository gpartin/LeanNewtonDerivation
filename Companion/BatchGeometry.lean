import Companion.FifthReplay
open Lean Meta Elab Tactic
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

/-- A bounded index is used only for speeding up finite set membership. -/
def slot (p : P) := (p.1+7).toNat*256 + (p.2.1+7).toNat*16 + (p.2.2+7).toNat
def fits (p : P) : Bool := decide (-7 ≤ p.1 ∧ p.1 ≤ 8 ∧ -7 ≤ p.2.1 ∧ p.2.1 ≤ 8 ∧
    -7 ≤ p.2.2 ∧ p.2.2 ≤ 8)
theorem inject {p q : P} (hp : fits p = true) (hq : fits q = true)
    (h : slot p = slot q) : p = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  simp only [fits,decide_eq_true_eq,slot] at hp hq h
  have : x = a := by omega
  have : y = b := by omega
  have : z = c := by omega
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

def bit (p : P) : ℕ := 1 <<< slot p
theorem bit_eq (p q : P) : (bit p).testBit (slot q) = decide (slot p = slot q) := by
  simp only [bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]

def packSites (ps : List P) : ℕ × List P :=
  ps.foldr (fun p t =>
    (t.1 ||| bit p, if t.1.testBit (slot p) then t.2 else p::t.2)) (0,[])
theorem sites_bit (ps : List P) (q : P) :
    (packSites ps).1.testBit (slot q) = true ↔ ∃ p ∈ ps, slot p = slot q := by
  induction ps with
  | nil => simp [packSites]
  | cons p ps ih =>
    change (((packSites ps).1 ||| bit p : ℕ).testBit (slot q) = true) ↔ _
    rw [Nat.testBit_or,bit_eq,Bool.or_eq_true,ih]
    simp [or_comm]

theorem packed (ps : List P) (h : ps.all fits = true) :
    (packSites ps).2 = ps.dedup := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have mem : (packSites ps).1.testBit (slot p) = true ↔ p ∈ ps := by
      rw [sites_bit]
      exact ⟨fun ⟨q,m,e⟩ => inject (List.all_eq_true.mp h.2 q m) h.1 e ▸ m,
        fun m => ⟨p,m,rfl⟩⟩
    change (if (packSites ps).1.testBit (slot p) then (packSites ps).2
            else p :: (packSites ps).2) = _
    simp only [List.dedup_cons,ih h.2,mem]

def expandList (ps : List P) := ps ++ ps.flatMap (fun p => List.ofFn (shift p))

theorem shell_step (k : ℕ) (ps qs : List P) (e : shell k = ps)
    (h : (expandList ps).all fits = true) (v : (packSites (expandList ps)).2 = qs) :
    shell (k+1) = qs := by
  rw [shell,e,← v,packed _ h]
  rfl

elab "pts " n:num : term => return toExpr (shell n.getNat)

def inShell (k m : ℕ) := ∀ p : P, fits p = true → (m.testBit (slot p) = true ↔ p ∈ shell k)
theorem table_pf (k : ℕ) (ps : List P) (m : ℕ) (e : shell k = ps)
    (h : ps.all fits = true) (v : (packSites ps).1 = m) : inShell k m := by
  intro p hp
  rw [e,← v,sites_bit]
  exact ⟨fun ⟨q,a,b⟩ => inject (List.all_eq_true.mp h q a) hp b ▸ a,fun a => ⟨p,a,rfl⟩⟩
elab "grid " n:num : term => return mkRawNatLit (packSites (shell n.getNat)).1
