import Companion.Fourth
noncomputable section
namespace LeanNewton.Weak
open LeanEinstein LeanEinstein.Stage2 Stage1Native Stage1Native.SharedAction Filter Topology
open LightDeflection.Dynamic LightDeflection.Matter LeanNewton.Motion LeanNewton.After
open LightDeflection.PairReflection
open scoped LeanEinstein.Stage2
set_option maxHeartbeats 480000
namespace Drift

namespace Certificate

/-- Integer endpoints at scale 10^20, emitted by fourth_coefficients.py.
The kernel checks the inequalities between columns. The enclosure of
the differentiated native expression is a separate obligation. -/
structure Entry where
  x : ℤ
  y : ℤ
  z : ℤ
  lo2 : ℤ
  hi2 : ℤ
  lo3 : ℤ
  hi3 : ℤ
  lo4 : ℤ
  hi4 : ℤ

def bounds : List Entry := [
    ⟨0,0,0,2462369228903539777192,2462411233529835715902,(-3719859178534999316142),(-3704024995190142944242),8244765590743409224156,8343875793156412676718⟩,
    ⟨(-2),(-2),0,0,0,0,0,1134399087296400,1134593441070246⟩,
    ⟨(-2),(-1),(-1),0,0,0,0,3342775539083326,3343426653955672⟩,
    ⟨(-2),(-1),0,0,0,0,0,9174000443713634,9175578421656844⟩,
    ⟨(-2),(-1),1,0,0,0,0,4567838972336732,4568621155415228⟩,
    ⟨(-2),0,0,0,0,0,0,22429211640478506,22433575006515136⟩,
    ⟨(-2),0,1,0,0,0,0,9174000443713634,9175578421656844⟩,
    ⟨(-2),0,2,0,0,0,0,1134399087296400,1134593441070246⟩,
    ⟨(-2),1,1,0,0,0,0,3342775539083326,3343426653955672⟩,
    ⟨(-1),(-2),(-1),0,0,0,0,2412925322646554,2413338254384326⟩,
    ⟨(-1),(-2),0,0,0,0,0,17695998460815980,17699043056763900⟩,
    ⟨(-1),(-2),1,0,0,0,0,6798680914354688,6799845363501634⟩,
    ⟨(-1),(-1),(-1),0,0,0,0,69349290853230350,69362885253896028⟩,
    ⟨(-1),(-1),0,0,0,(-1327492943653900616),(-1327063274456193398),27797846798769125905,27804044890442505755⟩,
    ⟨(-1),(-1),1,0,0,0,0,154299441171643822,154326091049767070⟩,
    ⟨(-1),(-1),2,0,0,0,0,6798680914354688,6799845363501634⟩,
    ⟨(-1),0,0,0,0,2298877347005796108,2298971384215069692,19457685439120154612,19460083319968244334⟩,
    ⟨(-1),0,1,0,0,(-1327492943653900616),(-1327063274456193398),27797846798769125905,27804044890442505755⟩,
    ⟨(-1),0,2,0,0,0,0,17695998460815980,17699043056763900⟩,
    ⟨(-1),1,1,0,0,0,0,69349290853230350,69362885253896028⟩,
    ⟨(-1),1,2,0,0,0,0,2412925322646554,2413338254384326⟩,
    ⟨0,(-2),(-2),0,0,0,0,53028335704140,53037287738700⟩,
    ⟨0,(-2),(-1),0,0,0,0,9220002888343324,9221587137986336⟩,
    ⟨0,(-2),0,0,0,0,0,68965117007493826,68977016037012384⟩,
    ⟨0,(-2),1,0,0,0,0,26323934076153842,26328465071939830⟩,
    ⟨0,(-2),2,0,0,0,0,2246048518432040,2246433460800876⟩,
    ⟨0,(-1),(-1),0,0,767277934295172510,767309649848047264,6595857862332581679,6596715907177433661⟩,
    ⟨0,(-1),0,0,0,(-6137897215639445308),(-6136198196798319210),103735847865898111033,103760077390779586153⟩,
    ⟨0,(-1),1,0,0,(-3038034391901910756),(-3037186157917240226),52138782305759115496,52150955448548761228⟩,
    ⟨0,(-1),2,0,0,0,0,26323934076153842,26328465071939830⟩,
    ⟨0,0,1,0,0,(-6137897215639445308),(-6136198196798319210),103735847865898111033,103760077390779586153⟩,
    ⟨0,0,2,0,0,0,0,68965117007493826,68977016037012384⟩,
    ⟨0,1,1,0,0,767277934295172510,767309649848047264,6595857862332581679,6596715907177433661⟩,
    ⟨0,1,2,0,0,0,0,9220002888343324,9221587137986336⟩,
    ⟨0,2,2,0,0,0,0,53028335704140,53037287738700⟩,
    ⟨1,(-2),(-1),0,0,0,0,2412925322646554,2413338254384326⟩,
    ⟨1,(-2),0,0,0,0,0,17695998460815980,17699043056763900⟩,
    ⟨1,(-2),1,0,0,0,0,6798680914354688,6799845363501634⟩,
    ⟨1,(-1),(-1),0,0,0,0,69349290853230350,69362885253896028⟩,
    ⟨1,(-1),0,0,0,(-1327492943653900616),(-1327063274456193398),27797846798769125905,27804044890442505755⟩,
    ⟨1,(-1),1,0,0,0,0,154299441171643822,154326091049767070⟩,
    ⟨1,(-1),2,0,0,0,0,6798680914354688,6799845363501634⟩,
    ⟨1,0,0,0,0,2298877347005796108,2298971384215069692,19457685439120154612,19460083319968244334⟩,
    ⟨1,0,1,0,0,(-1327492943653900616),(-1327063274456193398),27797846798769125905,27804044890442505755⟩,
    ⟨1,0,2,0,0,0,0,17695998460815980,17699043056763900⟩,
    ⟨1,1,1,0,0,0,0,69349290853230350,69362885253896028⟩,
    ⟨1,1,2,0,0,0,0,2412925322646554,2413338254384326⟩,
    ⟨2,(-2),0,0,0,0,0,1134399087296400,1134593441070246⟩,
    ⟨2,(-1),(-1),0,0,0,0,3342775539083326,3343426653955672⟩,
    ⟨2,(-1),0,0,0,0,0,9174000443713634,9175578421656844⟩,
    ⟨2,(-1),1,0,0,0,0,4567838972336732,4568621155415228⟩,
    ⟨2,0,0,0,0,0,0,22429211640478506,22433575006515136⟩,
    ⟨2,0,1,0,0,0,0,9174000443713634,9175578421656844⟩,
    ⟨2,0,2,0,0,0,0,1134399087296400,1134593441070246⟩,
    ⟨2,1,1,0,0,0,0,3342775539083326,3343426653955672⟩
  ]

def valid (e : Entry) : Bool :=
  decide (e.y ≤ e.z ∧ e.lo2 ≤ e.hi2 ∧ e.lo3 ≤ e.hi3 ∧ e.lo4 ≤ e.hi4 ∧
    0 ≤ e.hi2 ∧ e.hi2 < e.lo3 + e.lo4)

theorem checked : bounds.length = 55 ∧ bounds.all valid = true := by decide +kernel

def site (n : ℕ) (e : Entry) : CubicSite :=
  ![home n 0 + e.x, home n 1 + e.y, home n 2 + e.z]

def column (n : ℕ) (f : Entry → ℤ) (xs : List Entry) :=
  (xs.map (fun e => (f e : ℝ) * gap n (site n e))).sum

private theorem row_pos (n : ℕ) (hn : 0 < n) (e : Entry) (v : valid e = true) :
    (e.hi2 : ℝ) * gap n (site n e) <
    (e.lo3 : ℝ) * gap n (site n e) + (e.lo4 : ℝ) * gap n (site n e) := by
  simp only [valid,decide_eq_true_eq] at v
  have g : 0 < gap n (site n e) := by
    apply sub_pos.mpr
    apply greenOrder
    · have a := exterior n hn
      unfold mid home
      omega
    · have a := v.1
      simp [lateral,site,mid]
      omega
  rw [← add_mul]
  apply mul_lt_mul_of_pos_right _ g
  exact_mod_cast v.2.2.2.2.2

/-- Exact comparison of the two signed spatial bounds for every distance.
No value or far-field approximation of the Green kernel is supplied. -/
theorem columns (n : ℕ) (hn : 0 < n) :
    column n Entry.hi2 bounds <
      column n Entry.lo3 bounds + column n Entry.lo4 bounds := by
  have aux (xs : List Entry) (h : xs.all valid = true) (ne : xs ≠ []) :
      column n Entry.hi2 xs < column n Entry.lo3 xs + column n Entry.lo4 xs := by
    induction xs with
    | nil => contradiction
    | cons e xs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at h
      have z := row_pos n hn e h.1
      by_cases k : xs = []
      · subst xs
        simpa only [column,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using z
      have a := ih h.2 k
      simp only [column,List.map_cons,List.sum_cons] at a ⊢
      linarith only [a,z]
  exact aux bounds checked.2 (by intro e; have t := checked.1; rw [e] at t; contradiction)

/-- The first current has already been bounded directly from the
two-site release. No coefficient estimate from Python is needed for it. -/
theorem initial_bound (n : ℕ) (hn : 0 < n) :
    rateSum n 2 ≤ 24.65 * G n := by
  have eq : base n =ᶠ[𝓝 0] (fun s => weakSum n s 2 0) := by
    filter_upwards [environment] with s env
    have w (i) : W (history s 1) i = 0 := axialArea (env.1.axis 1 i)
    have z : unitFlow n s 0 0 = 0 := by
      simp [unitFlow,responseState,w,bilinear]
    have m := (restrict_drift (middle_peak n s)
      (reachMono (pair n) (show 0 ≤ 3 by decide))).trans
      (restrict_drift (middle_peak n s)
        (reachMono (pair n) (show 0 ≤ 2 by decide))).symm
    simp only [weakSum,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,z]
    change base n s = unitFlow n s 0 1
    have a : base n s = LightDeflection.Matter.drift (reach (pair n) 2) inwardChart
        (middle (pair n) s 0) := by
      simpa only [base,flux,LightDeflection.Matter.drift,flowArea,mid_area] using m
    rw [a]
    unfold unitFlow LightDeflection.Matter.drift
    dsimp only [responseState]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rw [flowArea,mid_area,mid_area,mid_area,mid_area]
    by_cases hi : i ∈ pair n <;> by_cases hj : nb i d ∈ pair n <;>
      simp [bilinear,Fin.sum_univ_succ,hi,hj,Complex.mul_im]
  have t := first_bound n hn
  rw [eq.deriv_eq, (sum_derivative n hn 2).deriv] at t
  linarith

private theorem tails (n : ℕ) (hn : 0 < n) (xs : List Entry) (h : xs.all valid = true) :
    0 ≤ column n Entry.lo3 xs + column n Entry.lo4 xs := by
  induction xs with
  | nil => simp [column]
  | cons e xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have z := row_pos n hn e h.1
    have v := h.1
    simp only [valid,decide_eq_true_eq] at v
    have g : 0 < gap n (site n e) := by
      apply sub_pos.mpr
      apply greenOrder
      · have a := exterior n hn
        unfold mid home
        omega
      · have a := v.1
        simp [lateral,site,mid]
        omega
    have l : 0 ≤ (e.hi2 : ℝ) := by exact_mod_cast v.2.2.2.2.1
    have t := ih h.2
    simp only [column,List.map_cons,List.sum_cons] at t ⊢
    linarith only [z,t,mul_nonneg l g.le]

theorem later_floor (n : ℕ) (hn : 0 < n) :
    10^20 * (24.65 * G n) <
      column n Entry.lo3 bounds + column n Entry.lo4 bounds := by
  let core : Entry := ⟨0,0,0,2462369228903539777192,2462411233529835715902,(-3719859178534999316142),(-3704024995190142944242),8244765590743409224156,8343875793156412676718⟩
  have e : bounds = core :: bounds.tail := rfl
  have c : site n core = home n := by
    funext k
    fin_cases k <;> simp [site,core]
  have a := checked.2
  rw [e,List.all_cons,Bool.and_eq_true] at a
  have t := tails n hn _ a.2
  have b : 10^20 * (24.65 * G n) <
      (core.lo3 : ℝ) * G n + (core.lo4 : ℝ) * G n := by
    dsimp only [core]
    norm_num
    linarith only [gap_pos n hn]
  rw [e]
  unfold G
  simp only [column,List.map_cons,List.sum_cons,c] at t ⊢
  unfold G at b
  linarith only [b,t]

/-- These two enclosures are checked independently outside Lean so far.
They concern different intervals and include every affected bond. -/
structure Encloses (n : ℕ) : Prop where
  second : column n Entry.lo3 bounds ≤ 10^20 * layerRate n 2
  third : column n Entry.lo4 bounds ≤ 10^20 * layerRate n 3

theorem score_of_bounds (n : ℕ) (hn : 0 < n) (e : Encloses n) : positiveScore n := by
  have w := (later_floor n hn).trans_le (add_le_add e.second e.third)
  have eq : rateSum n 4 = rateSum n 2 + layerRate n 2 + layerRate n 3 := by
    unfold rateSum
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
  unfold positiveScore
  rw [eq]
  linarith only [w, initial_bound n hn]

theorem reading (n : ℕ) (hn : 3 ≤ n) (e : Encloses n) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ a : ℝ in 𝓝[>] 0,
      Stage1.FreelyEvolves (1/19) (q n a s) ∧ nonnegative n a s ∧
      leakage n s a < ε * After.load n s ∧
      track n a s 0 < track n a s 2 ∧ track n a s 3 < track n a s 0 ∧
      2 * (track n a s 2 - track n a s 0) < track n a s 4 - track n a s 0 :=
  fourth_inward n (by omega) (score_of_bounds n (by omega) e) ε he

end Certificate

end Drift
end LeanNewton.Weak
end
