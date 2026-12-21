import Companion.Symmetry
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 1800000

abbrev home (n : ℕ) := diagonal n
abbrev far (n : ℕ) := outward (home n)
def flip (n : ℕ) := mirror (mid (home n))
def gap (n : ℕ) := greenDiff (mid (home n))
def G (n : ℕ) := gap n (home n)
def rel (i j : CubicSite) : ℝ := (lateral j:ℝ) - lateral i
def nbr (f : CubicSite → ℝ) (i : CubicSite) := ∑ d, c19Weight d*f (nb i d)
def mask (n : ℕ) := tag (pair n)
def count (n : ℕ) := hits (pair n)
def rawL (f : CubicSite → ℝ) (i : CubicSite) := 24*f i-nbr f i
def side (n : ℕ) (i : CubicSite) := rawL (fun j => mask n j * c19SliceKernel j) i
def sector (n : ℕ) (i : CubicSite) := side n i - side n (flip n i)
abbrev region (n : ℕ) := reach (pair n) 3

theorem back (n : ℕ) (i : CubicSite) : flip n (flip n i) = i := twice _ _
theorem gap_flip (n : ℕ) (i : CubicSite) : gap n (flip n i) = -gap n i := by
  change c19SliceKernel (flip n i)-c19SliceKernel (flip n (flip n i)) =
    -(c19SliceKernel i-c19SliceKernel (flip n i))
  rw [back]; ring
theorem gap_pos (n : ℕ) (hn : 0 < n) : 0 < G n :=
  sub_pos.mpr (greenOrder (b:=mid (home n)) (by have := exterior n hn; unfold mid home; omega)
    _ (by unfold mid; omega))
theorem mask_flip (n : ℕ) (i : CubicSite) : mask n (flip n i) = mask n i := by
  simp [mask,tag,pair,flip,pairMirror,home]
theorem nbr_flip (n : ℕ) (f : CubicSite → ℝ) (i : CubicSite) :
    nbr f (flip n i) = nbr (fun j => f (flip n j)) i := by
  unfold nbr
  symm
  apply Fintype.sum_equiv flipDir
  intro d
  simp [flip,keepWeight,mirroredNeighbor]
theorem count_flip (n : ℕ) (i : CubicSite) : count n (flip n i) = count n i := by
  change nbr (mask n) (flip n i) = nbr (mask n) i
  simp only [nbr_flip,mask_flip]
theorem sector_eq (n : ℕ) (i : CubicSite) :
    sector n i = 24*mask n i*gap n i-nbr (fun j => mask n j*gap n j) i := by
  unfold sector side rawL
  rw [nbr_flip]
  simp only [mask_flip]
  simp only [nbr,gap,greenDiff,flip,mul_sub,Finset.sum_sub_distrib]
  ring
theorem mask_home (n : ℕ) : mask n (home n) = 1 := by simp [mask,tag,pair,LightDeflection.Release.pairSet,home]
theorem only_far (n : ℕ) (f : CubicSite → ℝ) :
    nbr (fun i => mask n i*f i) (home n) = f (far n) := by
  have link : nb (home n) 16 = far n := by
    have t := (radialLink (home n)).1.near
    rw [← show c19Reverse 15 = 16 by decide,← t,reverseSite]
  unfold nbr
  rw [Finset.sum_eq_single_of_mem 16 (Finset.mem_univ _)]
  · simp only [link,show mask n (far n) = 1 from (mask_flip n (home n)).trans (mask_home n)]
    norm_num [c19Weight]
  intro d _ hd
  have notself : nb (home n) d ≠ home n := by
    intro e
    have c (k) : c19Coord k d = 0 := by
      have u := congrFun e k
      rw [stepAt] at u; omega
    exact (show ∀ d : C19Neighbor, ¬ (c19Coord 0 d = 0 ∧ c19Coord 1 d = 0 ∧
      c19Coord 2 d = 0) by decide) d ⟨c 0,c 1,c 2⟩
  have h : nb (home n) d ∉ pair n := by
    change nb (home n) d ∉ {far n,home n}
    simp [← link,notself,show nb (home n) d ≠ nb (home n) 16 from fun e => hd (uniqueStep _ e)]
  simp [mask,tag,h]

theorem count_home (n : ℕ) : count n (home n) = 1 := by
  change nbr (mask n) (home n) = 1
  simpa only [mul_one] using only_far n (fun _ => 1)
theorem sector_home (n : ℕ) : sector n (home n) = 25*G n := by
  rw [sector_eq,mask_home,only_far,show far n = flip n (home n) from rfl,gap_flip,G]; ring

theorem raw_identity (f : CubicSite → ℝ) (i : CubicSite) :
    rawL f i = 6 * radialLaplacian infiniteGeometry f i := by
  unfold radialLaplacian
  rw [Finset.mul_sum]
  have e (d) : 6*(normalizedWeight d*(f i - f (infiniteGeometry.neighbor i d))) =
      c19Weight d*f i-c19Weight d*f (nb i d) := by
    change 6*(c19Weight d/6*(f i-f (nb i d))) = _
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.sum_mul,Flyby.Carrier.total,rawL,nbr]

theorem budget (n : ℕ) (hn : 0 < n) :
    nbr (fun i => |gap n i|) (home n) = 26*G n := by
  let j := home n
  have x : 0 < lateral j := exterior n hn
  have b : 0 < mid j := by unfold mid; omega
  have h := greenEquation b j (by unfold mid; omega)
  rw [ite_eq_right (nearer x).2.1] at h
  change radialLaplacian infiniteGeometry (gap n) j = 0 at h
  have g : rawL (gap n) j = 0 := by rw [raw_identity,h,mul_zero]
  have eq (d : C19Neighbor) :
      c19Weight d*|gap n (nb j d)| = c19Weight d*gap n (nb j d) +
        if d = 16 then 2*G n else 0 := by
    by_cases t : d = 16
    · subst d
      have p := (radialLink j).1.near
      have q : nb j 16 = flip n j := by
        change nb j 16 = outward j
        conv => lhs; rw [← show c19Reverse 15 = 16 by decide,← p,reverseSite]
      have jp : 0 < gap n j := gap_pos n hn
      rw [q,gap_flip,abs_neg,abs_of_pos jp,ite_eq_left rfl]
      rw [show c19Weight 16 = 1 by norm_num [c19Weight]]
      change (1:ℝ)*G n = 1*(-G n)+2*G n
      ring
    have l : lateral (nb j d) ≤ mid j := by
      have v := (show ∀ d : C19Neighbor, d ≠ 16 → c19Coord 1 d-c19Coord 2 d ≤ 1 by decide) d t
      simp only [mid,lateral,stepAt]; omega
    have u : 0 ≤ gap n (nb j d) := by
      rcases l.eq_or_lt with e|k
      · have m : mirror (mid j) (nb j d) = nb j d := by
          unfold lateral at e
          funext w; fin_cases w <;> simp [mirror] <;> omega
        change 0 ≤ greenDiff (mid j) (nb j d)
        rw [greenDiff,m,sub_self]
      exact (sub_pos.mpr (greenOrder b _ k)).le
    rw [abs_of_nonneg u,ite_eq_right t,add_zero]
  change (∑ d, c19Weight d * |gap n (nb j d)|) = _
  simp only [eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change nbr (gap n) j + 2*G n = _
  unfold rawL at g
  change 24*G n - nbr (gap n) j = 0 at g
  linarith

end LeanNewton.Weak
end
