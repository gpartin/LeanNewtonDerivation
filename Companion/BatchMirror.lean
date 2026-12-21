import Companion.BatchChunks

/- The two reflections fix each launch point, the measured diagonal and the
mirror pairing. We permute additions only, never rounded products. -/
namespace LeanNewton.Weak.Drift.Certificate.Cert.Finite
open LeanEinstein LeanEinstein.Stage2 Stage1Native
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def mirror (b : Bool) (p : P) : P :=
  if b then (-p.1,p.2) else (p.1,-p.2.2,-p.2.1)

def turn (b : Bool) (d : C19Neighbor) : C19Neighbor :=
  if b then ![1,0,2,3,4,5,8,9,6,7,12,13,10,11,14,15,16,17] d
  else ![0,1,5,4,3,2,11,10,13,12,7,6,9,8,17,15,16,14] d

theorem mirror_twice (b : Bool) : Function.Involutive (mirror b) := by
  intro p
  cases b <;> simp [mirror]

theorem turn_twice (b : Bool) : Function.Involutive (turn b) := by
  intro d
  revert d b
  decide

theorem turn_wt (b : Bool) (d : C19Neighbor) :
    wt (turn b d) = wt d ∧ jump (turn b d) = jump d := by
  revert d b
  decide

theorem mirror_shift (b : Bool) (p : P) (d : C19Neighbor) :
    shift (mirror b p) (turn b d) = mirror b (shift p d) := by
  have h : (c19Coord 0 (turn b d), c19Coord 1 (turn b d), c19Coord 2 (turn b d)) =
      mirror b (c19Coord 0 d,c19Coord 1 d,c19Coord 2 d) := by
    revert d b
    decide
  cases b <;> simp only [mirror, Bool.false_eq_true, ite_false, ite_true,
    Prod.mk.injEq] at h <;> simp [mirror,shift,h.1,h.2.1,h.2.2,add_comm]

theorem mirror_rf (b : Bool) (p : P) : rf (mirror b p) = mirror b (rf p) := by
  cases b <;> simp [mirror,rf]
  omega

theorem mirror_origin (b : Bool) : mirror b origin = origin := by cases b <;> rfl
theorem mirror_outer (b : Bool) : mirror b outerPoint = outerPoint := by cases b <;> rfl

theorem mirror_mem (b : Bool) (k : ℕ) (p : P) :
    mirror b p ∈ shell k ↔ p ∈ shell k := by
  suffices h : ∀ q ∈ shell k, mirror b q ∈ shell k from
    ⟨fun e => (mirror_twice b p) ▸ h _ e,h p⟩
  clear p
  induction k with
  | zero =>
    intro q h
    simp [shell] at h
    rcases h with rfl|rfl <;> simp [shell,mirror_origin,mirror_outer]
  | succ k ih =>
    intro q h
    simp only [shell,spread,List.mem_dedup,List.mem_append,List.mem_flatMap,
      List.mem_ofFn] at h ⊢
    rcases h with h|⟨p,u,d,rfl⟩
    · exact Or.inl (ih q h)
    · exact Or.inr ⟨_,ih p u,turn b d,mirror_shift b p d⟩

theorem mirror_list (b : Bool) (k : ℕ) :
    ((shell k).map (mirror b)).Perm (shell k) := by
  have h : (shell k).Nodup := by
    cases k with
    | zero => decide
    | succ => exact List.nodup_dedup _
  refine (List.perm_ext_iff_of_nodup (h.map (mirror_twice b).injective) h).mpr ?_
  intro p
  rw [List.mem_map]
  exact ⟨by rintro ⟨q,m,rfl⟩; exact (mirror_mem b k q).mpr m,
    fun m => ⟨_,(mirror_mem b k p).mpr m,mirror_twice b p⟩⟩

theorem turned {α : Type} (b : Bool) (f g : C19Neighbor → α)
    (h : ∀ i, f (turn b i) = g i) : (List.ofFn f).Perm (List.ofFn g) := by
  have u : (List.ofFn (turn b)).Perm (List.ofFn (id : C19Neighbor → C19Neighbor)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (turn_twice b).injective)
      (List.nodup_ofFn.mpr Function.injective_id)).mpr ?_
    intro i
    rw [List.mem_ofFn,List.mem_ofFn]
    exact ⟨fun _ => ⟨i,rfl⟩,fun _ => ⟨_,turn_twice b i⟩⟩
  have a := u.symm.map f
  rw [List.map_ofFn,List.map_ofFn,show f ∘ turn b = g from funext h] at a
  exact a

theorem c_swap (x y z : C) : y.add (x.add z) = x.add (y.add z) := by
  simp only [C.add,R.add,add_left_comm]

theorem tally_perm {xs ys : List C} (h : xs.Perm ys) : tally xs = tally ys :=
  h.foldr_eq' (f := C.add) (fun x _ y _ => c_swap x y) _

theorem sum_perm (a : B) {xs ys : List (ℤ × B)} (h : xs.Perm ys) : sum a xs = sum a ys := by
  apply h.foldr_eq' (f := fun t r => a.combine t.2 t.1 r)
  intro x _ y _ z
  simp only [B.combine,see,J.plus,V.lift,c_swap]

theorem tag_mirror (b : Bool) (p : P) : tagI (mirror b p) = tagI p := by
  have h : fixed (mirror b p) ↔ fixed p := by
    unfold fixed
    nth_rw 1 [← mirror_origin b,← mirror_outer b]
    rw [(mirror_twice b).injective.eq_iff,(mirror_twice b).injective.eq_iff]
  simp only [tagI,h]

theorem band_mirror (b : Bool) (q p : P) (k : ℕ)
    (h : snap (mirror b q) (layers (k+1) (mirror b p)) = snap q (layers (k+1) p)) :
    surface k (mirror b q) (mirror b p) = surface k q p := by
  unfold surface raw restrictJ
  simp only [mirror_mem]
  split
  · rw [middle_proj,middle_proj,h]
    simp only [see,clockI,atom,mirror_rf,(mirror_twice b).injective.eq_iff]
  · rfl

theorem snap_mirror (b : Bool) (q : P) (k : ℕ) (p : P) :
    snap (mirror b q) (layers k (mirror b p)) = snap q (layers k p) := by
  induction k using Nat.twoStepInduction generalizing p with
  | zero => simp only [layers,start,snap,see,atom,mirror_rf,(mirror_twice b).injective.eq_iff,zJ,baseJ]
  | one => simp only [layers,marked,tag_mirror,snap,see,atom,mirror_rf,(mirror_twice b).injective.eq_iff,zJ,baseJ]
  | more k ih jh =>
    rw [layers,tick_eq,tick_eq,ih,jh]
    suffices a : lapB (surface k (mirror b q)) (mirror b p) = lapB (surface k q) p by
      exact congrArg (tick _ _) a
    unfold lapB
    rw [band_mirror b q p k (jh p),List.map_ofFn,List.map_ofFn]
    apply sum_perm
    apply turned b
    intro i
    simp only [Function.comp_apply,id_eq,(turn_wt b i).1,mirror_shift,
      band_mirror b q _ k (jh _)]

theorem field_mirror (b : Bool) (k : ℕ) (p q : P) :
    see (mirror b q) (fieldR k (mirror b p)) = see q (fieldR k p) :=
  congrArg B.w (band_mirror b q p k (snap_mirror b q (k+1) p))

theorem push_mirror (b : Bool) (k : ℕ) (p : P) :
    pushR k (mirror b p) = pushR k p := by
  apply tally_perm
  apply turned b
  intro i
  have e : (fieldR k (mirror b (shift p i))).v = (fieldR k (shift p i)).v :=
    congrArg V.x (field_mirror b k (shift p i) origin)
  rw [(turn_wt b i).1,(turn_wt b i).2,mirror_shift,e]

theorem coeff_mirror (b : Bool) (k : ℕ) (q : P) :
    coeffR k (mirror b q) = coeffR k q := by
  let f (s p : P) := ((fieldR k p).s s).conj.mul (pushR k p)
  have e : f (mirror b q) ∘ mirror b = f q := by
    funext p
    have eq : (fieldR k (mirror b p)).s (mirror b q) = (fieldR k p).s q :=
      congrArg V.y (field_mirror b k p q)
    simp only [Function.comp_apply,f,eq,push_mirror]
  have a := (mirror_list b k).symm.map (f (mirror b q))
  rw [List.map_map,e] at a
  exact tally_perm a

theorem pass_mirror (k : ℕ) (q : P) (b : Bool) (h : passes k q) :
    passes k (mirror b q) := by
  have eq : netCol (mirror b q) k = netCol q k := by
    clear h
    induction k with
    | zero => rw [netCol,netCol,coeff_mirror]
    | succ k ih => rw [netCol,netCol,ih,coeff_mirror]
  have z : mirror b q = origin ↔ q = origin := by
    nth_rw 1 [← mirror_origin b]
    exact (mirror_twice b).injective.eq_iff
  simpa only [passes,eq,ne_eq,z] using h

end LeanNewton.Weak.Drift.Certificate.Cert.Finite
