import Companion.PacketGradient
import Companion.PacketMotion
noncomputable section
namespace LeanNewton.Packet
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 650000

open LeanNewton.Weak

def alignedPart (F : CubicSite → C3) (i j : CubicSite) :=
  ∑ k, dot (F i k) (F j k)

private theorem oneEnd {i j : CubicSite} (d : C19Neighbor) (near : nb i d = j)
    (w : c19Weight d = 1) (s : ℝ) (F : CubicSite → C3)
    (off : ∀ l, l ≠ i → l ≠ j → F l = 0) :
    (∑ e, ∑ k, dir i e * drive s F i (nb i e) k) =
      (inwardChart j - inwardChart i) * gap i j s * alignedPart F i j := by
  rw [Finset.sum_eq_single d]
  · rw [dir,near,w,mul_one,alignedPart,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    unfold drive gap
    ring
  · intro e _ ne
    by_cases b : nb i e = i
    · simp [b,drive]
    have no : nb i e ≠ j := fun h => ne (uniqueStep i (h.trans near.symm))
    simp [drive,off _ b no,dot]
  · simp

theorem pair_signal {i j : CubicSite} (e : Link i j)
    (unit : inwardChart j - inwardChart i = 1) (s : ℝ)
    {D : Patch} (cover : ({i,j} : Patch) ⊆ D) (F : CubicSite → C3)
    (off : ∀ l, l ∉ ({i,j} : Patch) → F l = 0) :
    total D (drive s F) = 2 * gap i j s * alignedPart F i j := by
  have back : nb j (c19Reverse 15) = i := by rw [← e.near,reverseSite]
  have w : c19Weight 15 = 1 := by norm_num [c19Weight]
  have eq : alignedPart F j i = alignedPart F i j := by
    refine Finset.sum_congr rfl ?_
    intro k _
    simp [dot,Complex.mul_re]
    ring
  unfold total
  rw [← Finset.sum_subset cover (by intro l _ hl; simp [drive,off _ hl,dot]),
    Finset.sum_pair e.ne,
    oneEnd 15 e.near w s F (fun l a b => off l (by simp [a,b])),
    oneEnd _ back ((weightBack _).trans w) s F (fun l a b => off l (by simp [a,b])),
    eq,unit,show inwardChart i - inwardChart j = -1 by linarith only [unit]]
  unfold gap
  ring

private theorem at_launch (A : Patch) (x : Shape) (i : CubicSite)
    (hi : i ∈ A) (ni : i ≠ 0) (hx : x i = 0) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a : ℝ, W (launchPair A x a s 2) i =
      ![0,(a:ℂ)*(LightDeflection.Matter.strength 1 i s:ℂ)*tuned i s*Complex.I,0] := by
  filter_upwards [environment,onPair A x 1 i hi ni] with s h e
  intro a
  have scaleW : W (launchPair A x a s 2) i = c3ScaleReal a (W (launchPair A x 1 s 2) i) := by
    obtain ⟨p,c⟩ := followPair A x a h.1 i
    obtain ⟨p1,c1⟩ := followPair A x 1 h.1 i
    funext k
    fin_cases k <;> simp [W,wedge,p,c,p1,c1,c3ScaleReal,hi]
  rw [scaleW,e,hx]
  funext k
  fin_cases k <;> simp [c3ScaleReal,mul_assoc]

private theorem good_strength (i : CubicSite) (hi : i ≠ 0) :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < LightDeflection.Matter.strength 1 i s := by
  have a : 0 < pop 0 i := by rw [popZero]; exact background_interior.1
  have b : 0 < pitch i 0 := by rw [pitchZero]; exact positiveS
  filter_upwards [(loadContinuous i hi).1.continuousAt.eventually (lt_mem_nhds a),
    (pitchSlope i hi).continuousAt.eventually (lt_mem_nhds b)] with s p t
  exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr p)) t

def profile (i j : CubicSite) (s : ℝ) :=
  LightDeflection.Matter.strength 1 i s * LightDeflection.Matter.strength 1 j s * (beat i j s).re

theorem overlap_formula (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a : ℝ,
      alignedPart (W (q n a s 2)) (outward (diagonal n)) (diagonal n) =
        a^2 * profile (outward (diagonal n)) (diagonal n) s ∧
      0 < profile (outward (diagonal n)) (diagonal n) s := by
  let i := outward (diagonal n)
  let j := diagonal n
  obtain ⟨hi,hj,_⟩ := nearer (exterior n hn)
  have cont : ContinuousAt (fun s => (beat i j s).re) 0 := by
    simpa only [pow_one] using (beatRate i j hi hj 1).1.continuousAt
  have pos : 0 < (beat i j 0).re := by rw [beatZero]; norm_num
  have hx (l) : driveAt j 0 l = 0 := by simp [driveAt]
  filter_upwards [at_launch {i,j} _ i (by simp) hi (hx i),
    at_launch {i,j} _ j (by simp) hj (hx j), good_strength i hi,good_strength j hj,
    cont.eventually (lt_mem_nhds pos)] with s f g p r b
  intro a
  refine ⟨?_,mul_pos (mul_pos p r) b⟩
  change alignedPart (W (launchPair {i,j} (driveAt j 0) a s 2)) i j = a^2 * profile i j s
  have eq : alignedPart (W (launchPair {i,j} (driveAt j 0) a s 2)) i j =
      a^2 * LightDeflection.Matter.strength 1 i s * LightDeflection.Matter.strength 1 j s *
        (beat i j s).re := by
    unfold alignedPart
    rw [f,g]
    simp [dot,beat,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq,profile]
  ring

theorem launch_zero (n : ℕ) (a s : ℝ) (h : Bath (history s)) :
    signal n a s 0 = 0 := by
  have z (i) : W (q n a s 1) i = 0 := axialArea (h.axis 1 i)
  simp [signal,total,drive,z,dot]

attribute [local irreducible] alignedPart gap W

def unitSignal (n : ℕ) (s : ℝ) :=
  h2 * (2 * gap (outward (diagonal n)) (diagonal n) s *
    profile (outward (diagonal n)) (diagonal n) s)

theorem factor_signal (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ a : ℝ, signal n a s 1 = a^2 * unitSignal n s := by
  filter_upwards [overlap_formula n hn,environment] with s p env
  intro a
  obtain ⟨link,unit⟩ := radialLink (diagonal n)
  have sub : pair n ⊆ region n 1 := reachMono (pair n) (Nat.zero_le 3)
  have eq := pair_signal link unit s sub (W (q n a s 2))
    (noOuter (pair n) (driveAt (diagonal n) 0) a env.1)
  unfold signal unitSignal
  rw [eq,(p a).1]
  ring

theorem return_drive (n : ℕ) (hn : 0 < n) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a : ℝ, 0 < a → 0 < signal n a s 1 := by
  filter_upwards [gap_inward _ (exterior n hn), (overlap_formula n hn).filter_mono nhdsWithin_le_nhds,
    (factor_signal n hn).filter_mono nhdsWithin_le_nhds] with s b p eq
  intro a ha
  rw [eq]
  have hb := mul_pos (by norm_num : (0:ℝ) < 2) b
  have z := mul_pos hb (p a).2
  exact mul_pos (sq_pos_of_pos ha) (mul_pos (by norm_num [h2] : 0 < h2) z)

/-- An actual arbitrarily weak probe. Even an inward inverse-square
source term with positive overlap does not guarantee inward acceleration.
The clock and all exterior sites are included. -/
theorem reversal_dominance (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧
      signal n a s 0 = 0 ∧
      0 < signal n a s 1 ∧ signal n a s 1 < correction n a s 1 ∧
      After.speed n a s 2 < 0 ∧ 0 < After.speed n a s 1 := by
  have p : 0 < n := by omega
  filter_upwards [After.prepared n p,Weak.reversal n hn ε he,return_drive n p]
    with s env rev pos
  filter_upwards [rev,self_mem_nhdsWithin] with a r ha
  obtain ⟨h,_,_,u,_⟩ := env
  obtain ⟨neg,drop,free,_,t,v,up,_,nn,_,_,_,leak,_⟩ := r
  refine ⟨free,nn,leak,launch_zero n a s h,pos a ha,?_,neg,up⟩
  have k := step n h u a 1 t v
  have l : 0 < scale n a s 1 :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) sine_pos) (by norm_num)) u) v
  exact (div_lt_div_iff_of_pos_right l).mp (sub_neg.mp (k ▸ (sub_neg.mpr drop :
    After.speed n a s (1+1) - After.speed n a s 1 < 0)))

end LeanNewton.Packet
end
