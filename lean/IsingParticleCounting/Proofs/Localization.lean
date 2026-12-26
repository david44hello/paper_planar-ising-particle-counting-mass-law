-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.Cutoffs
public import IsingParticleCounting.Proofs.CellPoincare

@[expose] public section

/-!
# Localization of the energy of a pair

The energy density of a function `g` on the square, minus `ε' g²`, is at least the sum of the
corresponding densities of the part `cornerCut * g` at the corners and of the part `middleCut * g`
along the diagonal. The part far from the diagonal is controlled by the potential alone.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The smoothed distance is at most `L / 4`. -/
theorem cutDist_le {L ℓ : ℝ} (hL : 0 < L) (hℓL : 4 * ℓ ≤ L) (p : ℝ × ℝ) :
    cutDist L ℓ p ≤ L / 4 := by
  refine max_le ?_ (by linarith)
  rw [div_le_iff₀ hL]
  nlinarith [sq_nonneg ((p.1 + p.2) / 2 - L / 2)]

/-- **Pointwise localization of the energy.** -/
theorem localization_pointwise {κ ε ε' A ℓ L : ℝ} (hκ : 0 < κ) (hℓ : 1 ≤ ℓ) (hℓL : 4 * ℓ ≤ L)
    (hε' : ε' ≤ ε + 1 / (4 * L ^ 2)) (hA1 : ε' + 1 / 64 + 4 * Real.pi ^ 2 ≤ A)
    (hA2 : A ≤ κ ^ 3 * ℓ) {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (h1 : DifferentiableAt ℝ (cornerAngle L ℓ) p)
    (h2 : DifferentiableAt ℝ (farAngle L ℓ) p) :
    (1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2) +
      ((1 / 2 * (fderiv ℝ (fun p => middleCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => middleCut L ℓ p * g p) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * (middleCut L ℓ p * g p) ^ 2)) -
        (ε + (cutDist L ℓ p)⁻¹ ^ 2 / 32 +
          if cutDist L ℓ p ≤ |p.2 - p.1| then 4 * Real.pi ^ 2 * (cutDist L ℓ p)⁻¹ ^ 2 else 0) *
            (middleCut L ℓ p * g p) ^ 2) ≤
      (1 / 2 * (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) +
        κ ^ 3 * (|p.2 - p.1| * g p ^ 2)) - ε' * g p ^ 2 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hL0 : 0 < L := by linarith
  have hπ := Real.pi_pos
  have hκ3 : 0 < κ ^ 3 := by positivity
  set r := cutDist L ℓ p with hr
  have hrℓ : ℓ ≤ r := le_cutDist L ℓ p
  have hr0 : 0 < r := hℓ0.trans_le hrℓ
  set q := r⁻¹ ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q ≤ 1 := by
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hℓ.trans hrℓ)
    exact pow_le_one₀ (inv_nonneg.mpr hr0.le) this
  have hqL : 1 / (4 * L ^ 2) ≤ q / 64 := by
    have h3 : r ≤ L / 4 := cutDist_le hL0 hℓL p
    have h4 : (L / 4)⁻¹ ≤ r⁻¹ := inv_anti₀ hr0 h3
    have h5 : (L / 4)⁻¹ ^ 2 ≤ q := pow_le_pow_left₀ (by positivity) h4 2
    have h6 : (L / 4)⁻¹ ^ 2 / 64 = 1 / (4 * L ^ 2) := by
      field_simp
      norm_num
    linarith
  -- the error of the localization
  have hang1 : ∀ v : ℝ × ℝ, ‖v‖ = 1 → fderiv ℝ (cornerAngle L ℓ) p v ^ 2 ≤ q / 64 := by
    intro v hv
    have h3 := (fderiv ℝ (cornerAngle L ℓ) p).le_of_opNorm_le
      (norm_fderiv_cornerAngle_le hL0 hℓ0 p) v
    rw [hv, mul_one, Real.norm_eq_abs] at h3
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    refine h4.trans (le_of_eq ?_)
    rw [hq]; ring
  set far : ℝ := if r ≤ |p.2 - p.1| then 4 * Real.pi ^ 2 * q else 0 with hfar
  have hfar0 : 0 ≤ far := by rw [hfar]; split_ifs <;> positivity
  have hfar1 : far ≤ 4 * Real.pi ^ 2 := by
    rw [hfar]
    split_ifs
    · exact mul_le_of_le_one_right (by positivity) hq1
    · positivity
  have hang2 : ∀ v : ℝ × ℝ, ‖v‖ = 1 → fderiv ℝ (farAngle L ℓ) p v ^ 2 ≤ far := by
    intro v hv
    rw [hfar]
    split_ifs with h
    · have h3 := (fderiv ℝ (farAngle L ℓ) p).le_of_opNorm_le
        (norm_fderiv_farAngle_le hL0 hℓ0 p) v
      rw [hv, mul_one, Real.norm_eq_abs] at h3
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h4
      refine h4.trans (le_of_eq ?_)
      rw [hq]; ring
    · rw [fderiv_farAngle_eq_zero hℓ0 (not_le.mp h)]
      simp
  have hn1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hn2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hl1 := localization_direction hg h1 h2 (1, 0)
  have hl2 := localization_direction hg h1 h2 (0, 1)
  have hG0 : 0 ≤ g p ^ 2 := sq_nonneg _
  have he1 := mul_le_mul_of_nonneg_right (add_le_add (hang1 _ hn1) (hang2 _ hn1)) hG0
  have he2 := mul_le_mul_of_nonneg_right (add_le_add (hang1 _ hn2) (hang2 _ hn2)) hG0
  -- the decomposition of `g²`
  set S := Real.sin (cornerAngle L ℓ p) with hS
  set T := Real.cos (cornerAngle L ℓ p) with hT
  set S' := Real.sin (farAngle L ℓ p) with hS'
  set T' := Real.cos (farAngle L ℓ p) with hT'
  have hST : S ^ 2 + T ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hST' : S' ^ 2 + T' ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hcc : cornerCut L ℓ p = S := rfl
  have hmc : middleCut L ℓ p = T * T' := rfl
  set t := |p.2 - p.1| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hdec : g p ^ 2 = (S * g p) ^ 2 + (T * T' * g p) ^ 2 + (T * S' * g p) ^ 2 := by
    have h3 : (S * g p) ^ 2 + (T * T' * g p) ^ 2 + (T * S' * g p) ^ 2 =
        (S ^ 2 + T ^ 2 * (S' ^ 2 + T' ^ 2)) * g p ^ 2 := by ring
    rw [h3, hST', mul_one, hST, one_mul]
  -- the part far from the diagonal
  have hfarpart : 0 ≤ (κ ^ 3 * t - (ε' + q / 64 + far)) * (T * S' * g p) ^ 2 := by
    by_cases h : t ≤ r
    · have h3 : S' = 0 := by rw [hS', farAngle_eq_zero hℓ0 h, Real.sin_zero]
      rw [h3]; simp
    · refine mul_nonneg ?_ (sq_nonneg _)
      have h3 : κ ^ 3 * ℓ ≤ κ ^ 3 * t :=
        mul_le_mul_of_nonneg_left (hrℓ.trans (not_le.mp h).le) hκ3.le
      linarith
  have hcornerpart : 0 ≤ (κ ^ 3 * t - (ε' + q / 64 + far) + A) * (S * g p) ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    have : 0 ≤ κ ^ 3 * t := by positivity
    linarith
  have hmiddlepart : 0 ≤ (ε + q / 32 + far - (ε' + q / 64 + far)) * (T * T' * g p) ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    linarith
  have hsum : (κ ^ 3 * t - (ε' + q / 64 + far)) * g p ^ 2 =
      (κ ^ 3 * t - (ε' + q / 64 + far)) * (S * g p) ^ 2 +
        (κ ^ 3 * t - (ε' + q / 64 + far)) * (T * T' * g p) ^ 2 +
        (κ ^ 3 * t - (ε' + q / 64 + far)) * (T * S' * g p) ^ 2 := by
    conv_lhs => rw [hdec]
    ring
  rw [hcc, hmc]
  linarith

end IsingParticleCounting
