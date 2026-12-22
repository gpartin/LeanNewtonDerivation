import LeanNewtonDerivation.ActionBound

noncomputable section
namespace LeanNewton

def scalarNormBudget (X D A h : ℝ) (n : ℕ) : ℝ :=
  X + (n : ℝ) * (D + (n : ℝ) * h^2 * A)

def scalarTemporalGood (a b c d : ℕ → ℂ)
    (X D A h : ℝ) (n : ℕ) : Prop :=
  ‖a n‖ ≤ scalarNormBudget X D A h n ∧
  ‖b n‖ ≤ scalarNormBudget X D A h n ∧
  ‖c n‖ ≤ scalarNormBudget X D A h n ∧
  ‖d n‖ ≤ scalarNormBudget X D A h n ∧
  ‖a (n + 1)‖ ≤ scalarNormBudget X D A h (n + 1) ∧
  ‖b (n + 1)‖ ≤ scalarNormBudget X D A h (n + 1) ∧
  ‖c (n + 1)‖ ≤ scalarNormBudget X D A h (n + 1) ∧
  ‖d (n + 1)‖ ≤ scalarNormBudget X D A h (n + 1) ∧
  ‖a (n + 1) - a n‖ ≤ D + (n : ℝ) * h^2 * A ∧
  ‖b (n + 1) - b n‖ ≤ D + (n : ℝ) * h^2 * A ∧
  ‖c (n + 1) - c n‖ ≤ D + (n : ℝ) * h^2 * A ∧
  ‖d (n + 1) - d n‖ ≤ D + (n : ℝ) * h^2 * A

set_option maxHeartbeats 6000000 in
theorem two_site_scalar_temporal_norm_bound
    (N : ℕ) (h X D M A : ℝ)
    (hh : 0 ≤ h) (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hApsi : twoSiteScalarPsiAccelerationBound M ≤ A)
    (hAchi : twoSiteScalarChiAccelerationBound M ≤ A)
    (a b c d : ℕ → ℂ)
    (hrecA : ∀ n, a (n + 2) = 2 * a (n + 1) - a n +
      (h : ℂ)^2 * twoSiteScalarAccA (a (n + 1)) (b (n + 1))
        (c (n + 1)) (d (n + 1)))
    (hrecB : ∀ n, b (n + 2) = 2 * b (n + 1) - b n +
      (h : ℂ)^2 * twoSiteScalarAccB (a (n + 1)) (b (n + 1))
        (c (n + 1)) (d (n + 1)))
    (hrecC : ∀ n, c (n + 2) = 2 * c (n + 1) - c n +
      (h : ℂ)^2 * twoSiteScalarAccC (a (n + 1)) (b (n + 1))
        (c (n + 1)) (d (n + 1)))
    (hrecD : ∀ n, d (n + 2) = 2 * d (n + 1) - d n +
      (h : ℂ)^2 * twoSiteScalarAccD (a (n + 1)) (b (n + 1))
        (c (n + 1)) (d (n + 1)))
    (ha0 : ‖a 0‖ ≤ X) (hb0 : ‖b 0‖ ≤ X)
    (hc0 : ‖c 0‖ ≤ X) (hd0 : ‖d 0‖ ≤ X)
    (hda0 : ‖a 1 - a 0‖ ≤ D) (hdb0 : ‖b 1 - b 0‖ ≤ D)
    (hdc0 : ‖c 1 - c 0‖ ≤ D) (hdd0 : ‖d 1 - d 0‖ ≤ D)
    (hbudget : ∀ n ≤ N + 1, scalarNormBudget X D A h n ≤ M) :
    ∀ n ≤ N + 1,
      ‖a n‖ ≤ scalarNormBudget X D A h n ∧
      ‖b n‖ ≤ scalarNormBudget X D A h n ∧
      ‖c n‖ ≤ scalarNormBudget X D A h n ∧
      ‖d n‖ ≤ scalarNormBudget X D A h n := by
  have hpow : 0 ≤ h^2 := sq_nonneg h
  have hscaled {f : ℂ} (hf : ‖f‖ ≤ A) :
      ‖(h : ℂ)^2 * f‖ ≤ h^2 * A := by
    calc
      ‖(h : ℂ)^2 * f‖ = ‖(h : ℂ)^2‖ * ‖f‖ := norm_mul _ _
      _ = h^2 * ‖f‖ := by
        have hhNorm : ‖(h : ℂ)‖ = h := RCLike.norm_of_nonneg hh
        rw [norm_pow, hhNorm]
      _ ≤ h^2 * A := mul_le_mul_of_nonneg_left hf hpow
  have hnext_delta {x y f : ℂ} {E : ℝ}
      (hxy : ‖y - x‖ ≤ E) (hf : ‖f‖ ≤ A) :
      ‖(2 * y - x + (h : ℂ)^2 * f) - y‖ ≤ E + h^2 * A := by
    have heq : (2 * y - x + (h : ℂ)^2 * f) - y =
        (y - x) + (h : ℂ)^2 * f := by ring
    rw [heq]
    calc
      ‖(y - x) + (h : ℂ)^2 * f‖ ≤
          ‖y - x‖ + ‖(h : ℂ)^2 * f‖ := norm_add_le _ _
      _ ≤ E + h^2 * A := add_le_add hxy (hscaled hf)
  have hnorm1 (x0 x1 : ℂ) (hx0 : ‖x0‖ ≤ X)
      (hdelta : ‖x1 - x0‖ ≤ D) :
      ‖x1‖ ≤ scalarNormBudget X D A h 1 := by
    have hsum : ‖x1‖ ≤ ‖x1 - x0‖ + ‖x0‖ := by
      calc
        ‖x1‖ = ‖(x1 - x0) + x0‖ := by congr 1 <;> ring
        _ ≤ ‖x1 - x0‖ + ‖x0‖ := norm_add_le _ _
    dsimp [scalarNormBudget]
    norm_num
    nlinarith [hsum, hx0, hdelta, hpow, hA]
  have hgrowth (n : ℕ) :
      D + (n + 1 : ℝ) * h^2 * A +
          (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) ≤
        X + (n + 2 : ℝ) * (D + (n + 2 : ℝ) * h^2 * A) := by
    have hq : 0 ≤ h^2 * A := mul_nonneg hpow hA
    have hn2 : 0 ≤ (n : ℝ) + 2 := by positivity
    have hi : D + (n + 1 : ℝ) * (h^2 * A) ≤
        D + (n + 2 : ℝ) * (h^2 * A) := by
      nlinarith
    calc
      D + (n + 1 : ℝ) * h^2 * A +
          (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) =
          X + (n + 2 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by ring
      _ ≤ X + (n + 2 : ℝ) * (D + (n + 2 : ℝ) * h^2 * A) := by
        simpa [mul_assoc, add_comm, add_left_comm, add_assoc] using
          (add_le_add_left (mul_le_mul_of_nonneg_left hi hn2) X)
  have hgood : ∀ n ≤ N, scalarTemporalGood a b c d X D A h n := by
    intro n
    induction n with
    | zero =>
        intro _
        have ha1 := hnorm1 (a 0) (a 1) ha0 hda0
        have hb1 := hnorm1 (b 0) (b 1) hb0 hdb0
        have hc1 := hnorm1 (c 0) (c 1) hc0 hdc0
        have hd1 := hnorm1 (d 0) (d 1) hd0 hdd0
        exact ⟨by simpa [scalarNormBudget] using ha0,
          by simpa [scalarNormBudget] using hb0,
          by simpa [scalarNormBudget] using hc0,
          by simpa [scalarNormBudget] using hd0,
          ha1, hb1, hc1, hd1,
          (by simpa [scalarNormBudget] using hda0),
          (by simpa [scalarNormBudget] using hdb0),
          (by simpa [scalarNormBudget] using hdc0),
          (by simpa [scalarNormBudget] using hdd0)⟩
    | succ n ih =>
        intro hsn
        have hn : n ≤ N := Nat.le_of_succ_le hsn
        have hp := ih hn
        rcases hp with ⟨ha_n, hb_n, hc_n, hd_n,
          ha_n1, hb_n1, hc_n1, hd_n1,
          hda_n, hdb_n, hdc_n, hdd_n⟩
        have hMbudget : scalarNormBudget X D A h (n + 1) ≤ M :=
          hbudget (n + 1) (by omega)
        have hforce := two_site_scalar_action_acceleration_bound M hM
          (a (n + 1)) (b (n + 1)) (c (n + 1)) (d (n + 1))
          (ha_n1.trans hMbudget) (hb_n1.trans hMbudget)
          (hc_n1.trans hMbudget) (hd_n1.trans hMbudget)
        have hfa : ‖twoSiteScalarAccA (a (n + 1)) (b (n + 1))
            (c (n + 1)) (d (n + 1))‖ ≤ A := hforce.1.trans hApsi
        have hfb : ‖twoSiteScalarAccB (a (n + 1)) (b (n + 1))
            (c (n + 1)) (d (n + 1))‖ ≤ A := hforce.2.1.trans hApsi
        have hfc : ‖twoSiteScalarAccC (a (n + 1)) (b (n + 1))
            (c (n + 1)) (d (n + 1))‖ ≤ A := hforce.2.2.1.trans hAchi
        have hfd : ‖twoSiteScalarAccD (a (n + 1)) (b (n + 1))
            (c (n + 1)) (d (n + 1))‖ ≤ A := hforce.2.2.2.trans hAchi
        have hda_next : ‖a (n + 2) - a (n + 1)‖ ≤
            D + (n + 1 : ℝ) * h^2 * A := by
          rw [hrecA n]
          convert hnext_delta hda_n hfa using 1 <;> ring
        have hdb_next : ‖b (n + 2) - b (n + 1)‖ ≤
            D + (n + 1 : ℝ) * h^2 * A := by
          rw [hrecB n]
          convert hnext_delta hdb_n hfb using 1 <;> ring
        have hdc_next : ‖c (n + 2) - c (n + 1)‖ ≤
            D + (n + 1 : ℝ) * h^2 * A := by
          rw [hrecC n]
          convert hnext_delta hdc_n hfc using 1 <;> ring
        have hdd_next : ‖d (n + 2) - d (n + 1)‖ ≤
            D + (n + 1 : ℝ) * h^2 * A := by
          rw [hrecD n]
          convert hnext_delta hdd_n hfd using 1 <;> ring
        have ha_n1' : ‖a (n + 1)‖ ≤
            X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by
          simpa [scalarNormBudget] using ha_n1
        have hb_n1' : ‖b (n + 1)‖ ≤
            X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by
          simpa [scalarNormBudget] using hb_n1
        have hc_n1' : ‖c (n + 1)‖ ≤
            X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by
          simpa [scalarNormBudget] using hc_n1
        have hd_n1' : ‖d (n + 1)‖ ≤
            X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A) := by
          simpa [scalarNormBudget] using hd_n1
        have hq : 0 ≤ h^2 * A := mul_nonneg hpow hA
        have hn2 : 0 ≤ (n : ℝ) + 2 := by positivity
        have ha_next : ‖a (n + 2)‖ ≤ scalarNormBudget X D A h (n + 2) := by
          have hsum : ‖a (n + 2)‖ ≤
              ‖a (n + 2) - a (n + 1)‖ + ‖a (n + 1)‖ := by
            calc
              ‖a (n + 2)‖ = ‖(a (n + 2) - a (n + 1)) + a (n + 1)‖ := by
                congr 1 <;> ring
              _ ≤ _ := norm_add_le _ _
          calc
            ‖a (n + 2)‖ ≤
                ‖a (n + 2) - a (n + 1)‖ + ‖a (n + 1)‖ := hsum
            _ ≤ (D + (n + 1 : ℝ) * h^2 * A) +
                (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) :=
              add_le_add hda_next ha_n1'
            _ ≤ scalarNormBudget X D A h (n + 2) := by
              simpa [scalarNormBudget, Nat.cast_add, Nat.cast_one] using hgrowth n
        have hb_next : ‖b (n + 2)‖ ≤ scalarNormBudget X D A h (n + 2) := by
          have hsum : ‖b (n + 2)‖ ≤
              ‖b (n + 2) - b (n + 1)‖ + ‖b (n + 1)‖ := by
            calc
              ‖b (n + 2)‖ = ‖(b (n + 2) - b (n + 1)) + b (n + 1)‖ := by
                congr 1 <;> ring
              _ ≤ _ := norm_add_le _ _
          calc
            ‖b (n + 2)‖ ≤
                ‖b (n + 2) - b (n + 1)‖ + ‖b (n + 1)‖ := hsum
            _ ≤ (D + (n + 1 : ℝ) * h^2 * A) +
                (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) :=
              add_le_add hdb_next hb_n1'
            _ ≤ scalarNormBudget X D A h (n + 2) := by
              simpa [scalarNormBudget, Nat.cast_add, Nat.cast_one] using hgrowth n
        have hc_next : ‖c (n + 2)‖ ≤ scalarNormBudget X D A h (n + 2) := by
          have hsum : ‖c (n + 2)‖ ≤
              ‖c (n + 2) - c (n + 1)‖ + ‖c (n + 1)‖ := by
            calc
              ‖c (n + 2)‖ = ‖(c (n + 2) - c (n + 1)) + c (n + 1)‖ := by
                congr 1 <;> ring
              _ ≤ _ := norm_add_le _ _
          calc
            ‖c (n + 2)‖ ≤
                ‖c (n + 2) - c (n + 1)‖ + ‖c (n + 1)‖ := hsum
            _ ≤ (D + (n + 1 : ℝ) * h^2 * A) +
                (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) :=
              add_le_add hdc_next hc_n1'
            _ ≤ scalarNormBudget X D A h (n + 2) := by
              simpa [scalarNormBudget, Nat.cast_add, Nat.cast_one] using hgrowth n
        have hd_next : ‖d (n + 2)‖ ≤ scalarNormBudget X D A h (n + 2) := by
          have hsum : ‖d (n + 2)‖ ≤
              ‖d (n + 2) - d (n + 1)‖ + ‖d (n + 1)‖ := by
            calc
              ‖d (n + 2)‖ = ‖(d (n + 2) - d (n + 1)) + d (n + 1)‖ := by
                congr 1 <;> ring
              _ ≤ _ := norm_add_le _ _
          calc
            ‖d (n + 2)‖ ≤
                ‖d (n + 2) - d (n + 1)‖ + ‖d (n + 1)‖ := hsum
            _ ≤ (D + (n + 1 : ℝ) * h^2 * A) +
                (X + (n + 1 : ℝ) * (D + (n + 1 : ℝ) * h^2 * A)) :=
              add_le_add hdd_next hd_n1'
            _ ≤ scalarNormBudget X D A h (n + 2) := by
              simpa [scalarNormBudget, Nat.cast_add, Nat.cast_one] using hgrowth n
        exact ⟨ha_n1, hb_n1, hc_n1, hd_n1,
          ha_next, hb_next, hc_next, hd_next,
          (by simpa [Nat.add_assoc] using hda_next),
          (by simpa [Nat.add_assoc] using hdb_next),
          (by simpa [Nat.add_assoc] using hdc_next),
          (by simpa [Nat.add_assoc] using hdd_next)⟩
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact ⟨by simpa [scalarNormBudget] using ha0,
      by simpa [scalarNormBudget] using hb0,
      by simpa [scalarNormBudget] using hc0,
      by simpa [scalarNormBudget] using hd0⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    have hk : k ≤ N := by omega
    have hp := hgood k hk
    rcases hp with ⟨ha_k, hb_k, hc_k, hd_k,
      ha_k1, hb_k1, hc_k1, hd_k1, hda_k, hdb_k, hdc_k, hdd_k⟩
    exact ⟨ha_k1, hb_k1, hc_k1, hd_k1⟩

end LeanNewton
end
