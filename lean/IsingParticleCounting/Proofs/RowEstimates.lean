-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.EndsBound

@[expose] public section

/-!
# The uniform estimates on a row, from the gap, the ratio bound and the exceptional pins

The kernel of the row semigroup, its tail, and the product of two end projections on low energies are bounded with constants that depend only
on the constants of the ratio bound and of the exceptional pins.
-/

namespace IsingParticleCounting

theorem RatioMixing.mono {C c C' c' u : ℝ} {R : ℕ} (hu : 0 < u) (hu1 : u ≤ 1) (hC : 0 ≤ C) (hCC : C ≤ C') (hcc : c' ≤ c)
    (h : RatioMixing C c u R) : RatioMixing C' c' u R := by
  intro p U V d hU hd hUV ξ A hA
  have h1 := one_le_aU hu hu1 (Nat.cast_nonneg (α := ℝ) p)
  have h2 : C * aU u p ≤ C' * aU u p := mul_le_mul_of_nonneg_right hCC (by linarith)
  have hd0 : 0 ≤ d := (mul_nonneg hC (by linarith)).trans (h2.trans hd)
  refine (h p U V d hU (h2.trans hd) hUV ξ A hA).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)
  exact mul_le_mul hCC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (hC.trans hCC)

/-- **Theorem 2.1 (ii), (iii)**: the kernel, its tail, and two separated ends, from the row gap, the ratio bound and the exceptional pins. The
constants do not depend on the field `u`. -/
theorem rowEstimates_of_pins (C₁ c₁ C₂ c₂ δ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) (hc₂ : 0 < c₂) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 64) (hδc : 100 * δ ≤ c₂) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∃ R₁ : ℕ, ∀ R : ℕ, R₁ ≤ R →
      RowGap u R → RatioMixing C₁ c₁ u R → PinEvents C₂ c₂ δ u R (law u R) → RowEstimates C c u R := by
  -- the constant of the kernel
  obtain ⟨C₀, h01, h02, h03⟩ : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ 3 * C₁ ≤ C₀ ∧ C₁ ≤ c₁ * C₀ := by
    refine ⟨1 + 3 * C₁ + C₁ / c₁, by linarith [div_pos hC₁ hc₁], by linarith [div_pos hC₁ hc₁], ?_⟩
    have h1 : c₁ * (C₁ / c₁) = C₁ := mul_div_cancel₀ _ hc₁.ne'
    nlinarith [mul_pos hc₁ hC₁]
  -- the constant of all parts
  obtain ⟨C, h1, h2, h3, h4⟩ : ∃ C : ℝ, C₀ ≤ C ∧ 16 * C₂ ≤ c₂ * C ∧ 4 * C₀ + 5 ≤ 7 / 20 * (δ * C) ∧ 35 * C₂ + 20 ≤ C := by
    have a1 : 0 < 16 * C₂ / c₂ := by positivity
    have a2 : 0 < (4 * C₀ + 5) * 20 / (7 * δ) := by positivity
    refine ⟨C₀ + 16 * C₂ / c₂ + (4 * C₀ + 5) * 20 / (7 * δ) + (35 * C₂ + 20), by linarith, ?_, ?_, by linarith⟩
    · have h1 : c₂ * (16 * C₂ / c₂) = 16 * C₂ := mul_div_cancel₀ _ hc₂.ne'
      nlinarith [mul_pos hc₂ a2, mul_pos hc₂ hC₂, mul_pos hc₂ (zero_lt_one.trans_le h01)]
    · have h1 : 7 / 20 * (δ * ((4 * C₀ + 5) * 20 / (7 * δ))) = 4 * C₀ + 5 := by field_simp
      nlinarith [mul_pos hδ a1, mul_pos hδ hC₂, mul_pos hδ (zero_lt_one.trans_le h01)]
  have hC0 : 0 < C := by linarith
  have h5 : 3 * C₁ ≤ C := h02.trans h1
  have h6 : C₁ ≤ c₁ * C := h03.trans (mul_le_mul_of_nonneg_left h1 hc₁.le)
  refine ⟨C, min c₁ (δ / 4), hC0, lt_min hc₁ (by linarith), fun u hu hu1 => ⟨1, fun R hR hgap hr hP => ⟨hgap, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact hr.mono hu hu1 hC₁.le (by linarith) (min_le_left _ _)
  · exact kernelBound_of_ratio hu hu1 hR hC₁ hc₁ h5 h6 hr
  · exact tailBound_of_pins hu hu1 hR hC₁ hc₁ hC₂ hc₂ h5 h6 (by linarith) (by linarith) (by linarith)
      (by linarith [min_le_right c₁ (δ / 4)]) hr hP
  · exact endsBound_of_pins hu hu1 hR hC₁ hc₁ hC₂ hc₂ hδ hδc h01 h02 h03 (by linarith) h2 h3 (by linarith) (min_le_right _ _) hgap hr hP

end IsingParticleCounting
