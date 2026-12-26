-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms

@[expose] public section

/-!
# The energy of one wall

`kappaR R → 4`, and a lower bound for the energy of one wall as a function of the eigenvalue of the discrete Laplacian: up to an error
that vanishes for `R → ∞`, it is at least `4 + 8 (1 - (1 + R² λ / 32)⁻¹)` for all `λ ≥ 0`.
-/

namespace IsingParticleCounting

open Filter Topology

theorem betaStar_critical : betaStar betaC = betaC := by
  have hsh : 0 < Real.sinh betaC := Real.sinh_pos_iff.mpr betaC_pos
  have hch : 0 < Real.cosh betaC := Real.cosh_pos _
  have h := exp_two_betaC_mul_tanh
  rw [Real.tanh_eq_sinh_div_cosh] at h
  have h1 : Real.cosh betaC / Real.sinh betaC = Real.exp (2 * betaC) := by
    field_simp at h ⊢
    linarith
  rw [betaStar, h1, Real.log_exp]
  ring

theorem hasDerivAt_betaStar_betaC : HasDerivAt betaStar (-1) betaC := by
  have hsh : 0 < Real.sinh betaC := Real.sinh_pos_iff.mpr betaC_pos
  have hch : 0 < Real.cosh betaC := Real.cosh_pos _
  have h1 := (((Real.hasDerivAt_cosh betaC).div (Real.hasDerivAt_sinh betaC) hsh.ne').log (div_pos hch hsh).ne').const_mul (1 / 2 : ℝ)
  refine h1.congr_deriv ?_
  have h2 : 2 * Real.sinh betaC * Real.cosh betaC = 1 := by rw [← Real.sinh_two_mul, sinh_two_betaC]
  have h3 := Real.cosh_sq betaC
  simp only [Pi.div_apply]
  field_simp
  nlinarith

/-- The inverse correlation length in units of `1/R` tends to `4`. -/
theorem tendsto_kappaR_four : Tendsto (fun R : ℕ => kappaR R) atTop (𝓝 4) := by
  have h1 : HasDerivAt (fun β => β - betaStar β) (1 - (-1)) betaC := (hasDerivAt_id betaC).sub hasDerivAt_betaStar_betaC
  have h2 := h1.tendsto_slope_zero_right
  have h3 : Tendsto (fun R : ℕ => ((R : ℝ))⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h4 := (h2.comp h3).const_mul 2
  norm_num at h4
  refine h4.congr fun R => ?_
  simp only [betaStar_critical, sub_self, sub_zero, kappaR, betaR, one_div]
  ring

theorem one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cosh_sq] at h2
    linarith
  have h3 : |x / 2| ≤ |Real.sinh (x / 2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have h4 := sq_le_sq.mpr h3
  rw [h1]
  linarith

theorem cosh_le_quartic {x : ℝ} (hx : x ^ 2 ≤ 2) : Real.cosh x ≤ 1 + x ^ 2 / 2 + x ^ 4 / 4 := by
  have h1 := Real.cosh_le_exp_half_sq x
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := x ^ 2 / 2)
    (by rw [abs_of_nonneg (by positivity)]; linarith))).2
  have h3 : (x ^ 2 / 2) ^ 2 = x ^ 4 / 4 := by ring
  linarith

/-- A lower bound for the inverse hyperbolic cosine. -/
theorem le_invCosh {x y : ℝ} (hx : 0 ≤ x) (h : Real.cosh x ≤ y) : x ≤ Proofs.invCosh y := by
  have hy : 1 ≤ y := (Real.one_le_cosh x).trans h
  have h0 : 0 ≤ Proofs.invCosh y := by
    rcases hy.eq_or_lt with h1 | h1
    · rw [← h1]; simp [Proofs.invCosh]
    · exact (Proofs.invCosh_pos h1).le
  rw [← Proofs.cosh_invCosh hy, Real.cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg h0] at h
  exact h

/-- **Lower bound for the energy of one wall.** -/
theorem wallDispersion_ge {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 4) : ∀ᶠ R : ℕ in atTop, ∀ lam : ℝ, 0 ≤ lam →
    4 - δ + 8 * (1 - (1 + (R : ℝ) ^ 2 / 32 * lam)⁻¹) ≤ wallDispersion R lam := by
  have h1 : Tendsto (fun R : ℕ => kappaR R ^ 2 / 2 - 8 - 5184 / (R : ℝ) ^ 2) atTop (𝓝 (4 ^ 2 / 2 - 8 - 0)) := by
    refine (((tendsto_kappaR_four.pow 2).div_const 2).sub_const 8).sub ?_
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have h2 : ∀ᶠ R : ℕ in atTop, -(2 * δ) < kappaR R ^ 2 / 2 - 8 - 5184 / (R : ℝ) ^ 2 :=
    h1.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h2, eventually_ge_atTop 12] with R hR hR12 lam hlam
  have hR0 : (12 : ℝ) ≤ R := by exact_mod_cast hR12
  have hRpos : (0 : ℝ) < R := by linarith
  set Λ : ℝ := (R : ℝ) ^ 2 * lam with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hden : 0 < 32 + Λ := by linarith
  have hθ : 8 * (1 - (1 + (R : ℝ) ^ 2 / 32 * lam)⁻¹) = 8 * Λ / (32 + Λ) := by
    have h3 : 1 + (R : ℝ) ^ 2 / 32 * lam = (32 + Λ) / 32 := by rw [hΛ]; ring
    rw [h3, inv_div]
    field_simp
    ring
  rw [hθ]
  set θ : ℝ := 8 * Λ / (32 + Λ) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ8 : θ ≤ 8 := by rw [hθdef, div_le_iff₀ hden]; linarith
  have hθ2 : 8 * θ + θ ^ 2 ≤ 2 * Λ := by
    have h4 : 2 * Λ - (8 * θ + θ ^ 2) = 2 * Λ ^ 3 / (32 + Λ) ^ 2 := by
      rw [hθdef]; field_simp; ring
    have h5 : 0 ≤ 2 * Λ ^ 3 / (32 + Λ) ^ 2 := by positivity
    linarith
  set X : ℝ := 4 - δ + θ with hX
  have hX0 : 0 ≤ X := by linarith
  have hX12 : X ≤ 12 := by linarith
  have hX2 : X ^ 2 / 2 ≤ 8 + Λ - 2 * δ := by nlinarith
  have hX4 : X ^ 4 ≤ 20736 := by
    calc X ^ 4 ≤ 12 ^ 4 := pow_le_pow_left₀ hX0 hX12 4
      _ = 20736 := by norm_num
  have hcosh : Real.cosh (X / R) ≤ Real.cosh (kappaR R / R) + lam := by
    have h6 : (X / R) ^ 2 ≤ 2 := by
      have : X / R ≤ 1 := by rw [div_le_one hRpos]; linarith
      have h7 : 0 ≤ X / R := by positivity
      nlinarith
    have h8 := cosh_le_quartic h6
    have h9 := one_add_sq_div_two_le_cosh (kappaR R / R)
    have h10 : 1 + (X / R) ^ 2 / 2 + (X / R) ^ 4 / 4 ≤ 1 + (kappaR R / R) ^ 2 / 2 + lam := by
      have h11 : 1 + (kappaR R / R) ^ 2 / 2 + lam - (1 + (X / R) ^ 2 / 2 + (X / R) ^ 4 / 4) =
          (kappaR R ^ 2 / 2 + Λ - X ^ 2 / 2 - X ^ 4 / 4 / (R : ℝ) ^ 2) / (R : ℝ) ^ 2 := by
        rw [hΛ]; field_simp; ring
      have h12 : X ^ 4 / 4 / (R : ℝ) ^ 2 ≤ 5184 / (R : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h13 : 0 ≤ (kappaR R ^ 2 / 2 + Λ - X ^ 2 / 2 - X ^ 4 / 4 / (R : ℝ) ^ 2) / (R : ℝ) ^ 2 :=
        div_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have h14 := le_invCosh (by positivity) hcosh
  rw [div_le_iff₀ hRpos] at h14
  rw [wallDispersion]
  linarith

end IsingParticleCounting
