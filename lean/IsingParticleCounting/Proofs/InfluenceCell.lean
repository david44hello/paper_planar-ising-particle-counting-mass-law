-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceInner

@[expose] public section

/-!
# The influence of a distant boundary on one cell

By an average over translations the influence of the boundary of the square of radius `2n` on one spin at distance at most `n / 2` from the
centre is at most `C / (u n)²`, up to the factor `S`. The recursion for the cells gives the same bound for the logarithm of the quotient of the
probabilities of plus spins (`CellTest.logInfluence_cell_le`).
-/

open LatticeGibbs

namespace IsingParticleCounting

variable {C₀ K₁ H : ℝ} {N R l : ℕ} {A : Site → Finset Site}

/-- The average over translations. -/
theorem siteInfl_average {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) {n : ℕ} {x : Site} (hx : latDist 0 x ≤ (n / 2 : ℕ)) :
    (n : ℝ) ^ 2 * siteInfl β (fun _ => t) (sqr 0 (2 * n)) x ≤ ∑ w ∈ sqr 0 (n / 2), siteInfl β (fun _ => t) (sqr 0 n) w := by
  have h0 : 0 ≤ siteInfl β (fun _ => t) (sqr 0 (2 * n)) x := siteInfl_nonneg hβ _ (mem_sqr_iff.2 (by omega))
  have h1 : ∀ w ∈ sqr 0 (n / 2), siteInfl β (fun _ => t) (sqr 0 (2 * n)) x ≤ siteInfl β (fun _ => t) (sqr 0 n) w := by
    intro w hw
    have hw' := mem_sqr_iff.1 hw
    have hwn : w ∈ sqr 0 n := mem_sqr_iff.2 (by omega)
    have h2 := siteInfl_translate β t 0 (x - w) w n hwn
    rw [add_sub_cancel, zero_add] at h2
    rw [← h2]
    have h3 : latDist 0 (x - w) ≤ latDist 0 x + latDist 0 w := by
      have h4 := latDist_triangle 0 x (x - w)
      have h5 : latDist x (x - w) = latDist 0 w := by simp [latDist]
      linarith
    refine siteInfl_subset hβ _ (sqr_subset (by push_cast; omega)) (mem_sqr_iff.2 ?_)
    have h5 : latDist (x - w) x = latDist 0 w := by simp [latDist]
    rw [h5]; omega
  have h2 := Finset.card_nsmul_le_sum _ _ _ h1
  rw [card_sqr, nsmul_eq_mul] at h2
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h0) h2
  have : n ^ 2 ≤ (2 * (n / 2) + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact_mod_cast this

/-- **The influence on one cell.** The bound `C / (u s)²` with `s = n / R` for the cells near the centre of a square of radius `2n`. -/
theorem CellTest.logInfluence_cell_le (hT : CellTest C₀ K₁ H N R l A) {K : ℝ} (hK : 0 ≤ K) {n : ℕ} (hn : 16 * (H + 2) * R ≤ n)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hI : influence R (fun _ => u) (sqr 0 n) (sqr 0 (n / 2)) ≤ K / u ^ 2) {w : Site}
    (hw : (l : ℝ) * latDist 0 w ≤ n / 4) :
    logInfluence R (fun _ => u) (sqr 0 (2 * n)) (cell l w) ≤ (12 * K₁ * K + C₀ * (8 * (H + 1)) ^ 2) * (R / (u * n)) ^ 2 := by
  classical
  have hl := hT.hl
  have hH := hT.hH
  have hC₀ := hT.hC₀
  have hK₁ := hT.hK₁
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlR : (l : ℝ) ≤ R := by exact_mod_cast hT.hlR
  have hR0 : (0 : ℝ) < R := by linarith
  have hn96 : 96 * (R : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hHl : (H + 2) * l ≤ n / 16 := by nlinarith
  have hβ := betaR_nonneg R
  have hq0 : 0 ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)) := by positivity
  set U : Site → ℝ := fun w => logInfluence R (fun _ => u) (sqr 0 (2 * n)) (cell l w) with hU
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * n := by push_cast; ring
  -- the influence on the spins in one cell
  have hcell : ∀ w : Site, (l : ℝ) * latDist 0 w + l ≤ n / 2 → influence R (fun _ => u) (sqr 0 (2 * n)) (cell l w) ≤ 9 * K * (R / (u * n)) ^ 2 := by
    intro w hw
    have h1 : ∀ x ∈ cell l w, (R : ℝ) ^ (-(15 / 8 : ℝ)) * siteInfl (betaR R) (scaledField R fun _ => u) (sqr 0 (2 * n)) x ≤
        K / u ^ 2 / n ^ 2 := by
      intro x hx
      have h2 := mem_cell hx
      have h3 : 2 * ((l : ℤ) * latDist 0 w + l) ≤ n := by
        have : 2 * ((l : ℝ) * latDist 0 w + l) ≤ n := by linarith
        exact_mod_cast this
      have h4 := siteInfl_average hβ (u * (R : ℝ) ^ (-(15 / 8 : ℝ))) (n := n) (x := x) (by omega)
      rw [le_div_iff₀ (by positivity)]
      calc _ = (R : ℝ) ^ (-(15 / 8 : ℝ)) * ((n : ℝ) ^ 2 * siteInfl (betaR R) (scaledField R fun _ => u) (sqr 0 (2 * n)) x) := by ring
        _ ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ w ∈ sqr 0 (n / 2), siteInfl (betaR R) (scaledField R fun _ => u) (sqr 0 n) w :=
            mul_le_mul_of_nonneg_left h4 hq0
        _ ≤ _ := hI
    rw [influence_eq, Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [cell, card_sqr, nsmul_eq_mul]
    have h5 : (((2 * l + 1) ^ 2 : ℕ) : ℝ) ≤ (3 * R) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ (3 * (R : ℝ)) ^ 2 * (K / u ^ 2 / n ^ 2) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by field_simp; ring
  set B := 9 * K * (R / (u * n)) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set D : ℝ := (H + 1) * l with hD
  have hD0 : 0 < D := by positivity
  set J : ℕ := ⌊(n : ℝ) / (8 * D)⌋₊ with hJ
  have hJ1 : (J : ℝ) * D ≤ n / 8 := by
    have := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) / (8 * D))
    rw [← hJ, le_div_iff₀ (by positivity)] at this
    linarith
  have hJ2 : (n : ℝ) / (8 * D) < J + 1 := Nat.lt_floor_add_one _
  -- the iteration
  have hiter : ∀ j ≤ J, ∀ w : Site, (l : ℝ) * latDist 0 w ≤ n / 4 + (J - j) * D → U w ≤ 4 / 3 * (K₁ * B) + (1 / 4) ^ j * C₀ := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      simp only [Nat.cast_zero, sub_zero] at hw
      have h1 := hT.logInfluence_le (n := 2 * n) (w := w) (by rw [hcast]; linarith) u
      have h2 : 0 ≤ K₁ * B := by positivity
      simp only [pow_zero, one_mul]
      change U w ≤ _ at h1
      linarith
    | succ j ih =>
      intro hj w hw
      push_cast at hw
      have hjD : 0 ≤ (j : ℝ) * D := by positivity
      have hw1 : (l : ℝ) * latDist 0 w ≤ 3 / 8 * n := by nlinarith
      have h1 := hT.step (2 * n) u w hu.le hu1 (by rw [hcast]; linarith)
      have h2 := hcell w (by linarith)
      have h3 : ∀ w' ∈ A w, U w' ≤ 4 / 3 * (K₁ * B) + (1 / 4) ^ j * C₀ := by
        intro w' hw'
        refine ih (by omega) w' ?_
        have h4 := hT.near w w' hw'
        have h5 : (latDist 0 w' : ℝ) ≤ latDist 0 w + latDist w w' := by exact_mod_cast latDist_triangle 0 w w'
        have h6 : (l : ℝ) * latDist w w' ≤ D := by rw [hD, mul_comm]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
        have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ l)
        linarith
      have h4 : 1 / (4 * (N : ℝ)) * ∑ w' ∈ A w, U w' ≤ 1 / 4 * (4 / 3 * (K₁ * B) + (1 / 4) ^ j * C₀) := by
        have h5 := Finset.sum_le_card_nsmul _ _ _ h3
        rw [nsmul_eq_mul] at h5
        have h6 : ((A w).card : ℝ) ≤ N := by exact_mod_cast hT.card w
        have h7 : 0 ≤ 4 / 3 * (K₁ * B) + (1 / 4) ^ j * C₀ := by positivity
        have h8 := h5.trans (mul_le_mul_of_nonneg_right h6 h7)
        rcases Nat.eq_zero_or_pos N with hN | hN
        · rw [hN]; simp only [Nat.cast_zero, mul_zero, div_zero, zero_mul]; positivity
        · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
          calc _ ≤ 1 / (4 * (N : ℝ)) * (N * (4 / 3 * (K₁ * B) + (1 / 4) ^ j * C₀)) := mul_le_mul_of_nonneg_left h8 (by positivity)
            _ = _ := by field_simp
      have h5 := mul_le_mul_of_nonneg_left h2 hK₁
      change U w ≤ _ at h1
      rw [pow_succ]
      linarith
  have h1 := hiter J le_rfl w (by linarith)
  -- the last term
  have h2 : (1 / 4 : ℝ) ^ J * C₀ ≤ C₀ * (8 * (H + 1)) ^ 2 * (R / (u * n)) ^ 2 := by
    have h3 := quarter_pow_le J
    have h4 : 1 / ((J : ℝ) + 1) ^ 2 ≤ (8 * D / n) ^ 2 := by
      rw [one_div, ← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [← inv_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 hJ2.le
    have h5 : 8 * D / n ≤ 8 * (H + 1) * (R / (u * n)) := by
      rw [hD, mul_div_assoc']
      rw [div_le_div_iff₀ hn0 (by positivity)]
      have h6 : u * l ≤ R := by nlinarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 8 * (H + 1) * (n : ℝ))
      nlinarith
    calc (1 / 4 : ℝ) ^ J * C₀ ≤ (8 * D / n) ^ 2 * C₀ := mul_le_mul_of_nonneg_right (h3.trans h4) hC₀
      _ ≤ (8 * (H + 1) * (R / (u * n))) ^ 2 * C₀ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2) hC₀
      _ = _ := by ring
  refine h1.trans ?_
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) h2
  rw [hB]; ring

end IsingParticleCounting
