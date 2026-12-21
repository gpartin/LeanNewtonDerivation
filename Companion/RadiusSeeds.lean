import Companion.RadiusExterior

noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000
namespace Drift.Certificate.Cert

variable {R : ℕ}

theorem in_half {p : P} (m : p ∈ basis R) : p.2.1 ≤ p.2.2 := (Finset.mem_filter.mp m).2

theorem cover_half (p : P) (m : p ∈ shell R) :
    p ∈ basis R ∨ rf p ∈ basis R ∨ rf p = p := by
  by_cases t : p.2.1 ≤ p.2.2
  · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,t⟩)
  by_cases u : (rf p).2.1 ≤ (rf p).2.2
  · have e := (mirror_domain 0 R p).mp m
    rw [← loc_flip,← domain] at e
    exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr e,u⟩))
  right; right
  rcases p with ⟨x,y,z⟩
  simp [rf] at t u ⊢
  omega

theorem valid_atom (n : ℕ) (p : P) (m : p ∈ shell R) {a b : C} {x y : ℂ}
    (h : a.ok x) (t : b.ok y) :
    (atom a b p).valid R n ⟨x,(ker (loc n p):ℂ)*y⟩ ⟨x,(ker (flip n (loc n p)):ℂ)*y⟩ := by
  let f (i : P) := if i = p then y else if i = rf p then -y else 0
  refine ⟨rfl,h,f,fun i => ?_,?_⟩
  · unfold f
    by_cases k : i = p
    · simpa only [atom,ite_eq_left k] using t
    by_cases r : i = rf p
    · simpa only [atom,ite_eq_right k,ite_eq_left r] using t.neg
    simpa only [atom,ite_eq_right k,ite_eq_right r] using zero_ok
  have g : assemble R n f = y * ↑(gap n (loc n p)) := by
    rcases cover_half p m with b|b|b
    · unfold assemble
      rw [Finset.sum_eq_single_of_mem p b]
      · simp [f]
      intro i hi ne
      have z : i ≠ rf p := by
        rintro rfl
        have u := in_half hi
        have v := in_half b
        simp only [rf] at u
        omega
      simp [f,ne,z]
    · have z : p ∉ basis R := by
        intro c
        have u := in_half b
        have v := in_half c
        simp only [rf] at u
        omega
      unfold assemble
      rw [Finset.sum_eq_single_of_mem _ b]
      · have ne : rf p ≠ p := by intro e; exact z (e ▸ b)
        simp [f,ne,loc_flip,gap_flip]
      intro i hi ne
      have zz : i ≠ p := fun k => z (k ▸ hi)
      simp [f,ne,zz]
    have z : p ∉ basis R := by
      intro c
      have u := in_half c
      have eq := congrArg (fun q : P => q.2.1) b
      simp [rf] at eq
      omega
    have e : flip n (loc n p) = loc n p := (loc_flip n p).symm.trans (congrArg (loc n) b)
    have r := gap_flip n (loc n p)
    rw [e] at r
    rw [show gap n (loc n p) = 0 by linarith]
    simp only [Complex.ofReal_zero,mul_zero,assemble]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : i ≠ p := fun k => z (k ▸ hi)
    simp [f,b,ne]
  rw [g]
  change y * ↑(ker (loc n p)-ker (flip n (loc n p)) : ℝ) = _
  rw [Complex.ofReal_sub]
  ring

theorem valid_start (n : ℕ) (hn : R < n) (p : P) (m : p ∈ shell R) :
    (start p).valid R n (jets n 0 (loc n p)) (jets n 0 (flip n (loc n p))) := by
  rw [first_seed n _ (misses_source n R hn _ ((domain n R p).mp m)),
    first_seed n _ (misses_source n R hn _ ((mirror_domain n R p).mp m))]
  exact ⟨valid_atom n p m (c_ok.mul (real_ok bI_ok))
    ((e_ok.mul (real_ok bI_ok)).add (c_ok.mul (real_ok dbI_ok))),
    valid_atom n p m (a_ok.mul (real_ok radI_ok)) a_ok.neg,valid_base zero_ok,valid_base zero_ok⟩

theorem valid_marked (n : ℕ) (hn : R < n) (p : P) (m : p ∈ shell R) :
    (marked p).valid R n (jets n 1 (loc n p)) (jets n 1 (flip n (loc n p))) := by
  rw [second_seed n _ (misses_source n R hn _ ((domain n R p).mp m)),
    second_seed n _ (misses_source n R hn _ ((mirror_domain n R p).mp m)),mask_flip]
  let u := mask n (loc n p)
  have t : (lit (tagI p)).ok (u:ℂ) := by
    by_cases b : fixed p <;> simp [u,mask,tag,identify,tagI,b] <;>
      first | exact zero_ok | simpa using lit_ok 1
  have a : (aI.mul aI).ok (A0^2) := by rw [sq]; exact a_ok.mul a_ok
  have b : ((cI.mul cI).add (lit (tagI p)).neg).ok (B0^2-u) := by
    rw [sq,sub_eq_add_neg]; exact (c_ok.mul c_ok).add t.neg
  have y : (lit 2).ok 2 := by simpa using lit_ok 2
  have z : (lit (-1)).ok (-1) := by simpa using lit_ok (-1)
  refine ⟨valid_atom n p m (b.mul (real_ok bI_ok))
    ((((y.mul c_ok).mul e_ok).mul (real_ok bI_ok)).add (b.mul (real_ok dbI_ok))),
    valid_atom n p m ?_ ?_,valid_base t,valid_base zero_ok⟩
  · unfold mc0
    rw [Complex.ofReal_add,Complex.ofReal_mul]
    exact a.mul ((real_ok radI_ok).add (t.mul (real_ok offI_ok)))
  · unfold mc1
    push_cast
    exact a.mul (z.add (t.mul (real_ok ddI_ok)))

theorem valid_clip {n k : ℕ} {f : P → J} {a : CubicSite → Jet}
    (inside : ∀ p ∈ shell k, (f p).valid R n (a (loc n p)) (a (flip n (loc n p))))
    (outside : ∀ i ∉ reach (pair n) k, a i = zz) (p : P) :
    (restrictJ k f p).valid R n (a (loc n p)) (a (flip n (loc n p))) := by
  by_cases m : p ∈ shell k
  · rw [restrictJ,ite_eq_left m]
    exact inside p m
  rw [restrictJ,ite_eq_right m,outside _ (mt (domain n k p).mpr m),
    outside _ (mt (mirror_domain n k p).mpr m)]
  exact valid_base zero_ok

theorem valid_clock {a : C} {k : ℕ} (t : a.ok (A0^k)) (n : ℕ) (p : P) (h : p ∈ shell R) :
    (clockI a p).valid R n ((clockJ k).radial (ker (loc n p)))
      ((clockJ k).radial (ker (flip n (loc n p)))) :=
  valid_atom n p h (t.mul (real_ok radI_ok)) t.neg

end Drift.Certificate.Cert
end LeanNewton.Weak
end
