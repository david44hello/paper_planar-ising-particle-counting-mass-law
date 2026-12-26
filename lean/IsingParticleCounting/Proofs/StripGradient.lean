-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms

@[expose] public section

/-!
# The form of the discrete Laplacian on amplitudes of two walls

It is at least half of the sum of the squares of the differences in both variables.
-/

namespace IsingParticleCounting

open Matrix Finset Filter Topology
open IsingParticleCounting.Proofs (robinLaplacian)

/-- The sum of the squares of the differences of `w` in both variables. -/
noncomputable def pairGrad {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → ℂ) : ℝ :=
  (∑ j, ∑ k : Fin N, ‖w k.succ j - w k.castSucc j‖ ^ 2) + ∑ i, ∑ k : Fin N, ‖w i k.succ - w i k.castSucc‖ ^ 2

theorem pairGrad_nonneg {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → ℂ) : 0 ≤ pairGrad w := by
  unfold pairGrad
  positivity

theorem robinLaplacian_symm (N : ℕ) (r0 rN : ℝ) (i j : Fin (N + 1)) : robinLaplacian N r0 rN i j = robinLaplacian N r0 rN j i := by
  by_cases h : i = j
  · rw [h]
  · simp only [robinLaplacian, Matrix.of_apply, h, Ne.symm h, ite_false, or_comm]

/-- The form of the discrete Laplacian for a complex vector. -/
theorem robin_complex_form_ge (N : ℕ) {r0 rN c : ℝ} (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (hc : 0 ≤ c) (v : Fin (N + 1) → ℂ) :
    c / 2 * ∑ k : Fin N, ‖v k.succ - v k.castSucc‖ ^ 2 ≤
      (∑ i, ∑ i', star (v i) * (((c • robinLaplacian N r0 rN) i i' : ℝ) : ℂ) * v i').re := by
  have h1 : (∑ i, ∑ i', star (v i) * (((c • robinLaplacian N r0 rN) i i' : ℝ) : ℂ) * v i').re =
      c * ((∑ i, ∑ i', (v i).re * robinLaplacian N r0 rN i i' * (v i').re) +
        ∑ i, ∑ i', (v i).im * robinLaplacian N r0 rN i i' * (v i').im) := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, Proofs.robinLaplacian_quad_eq, Proofs.robinLaplacian_quad_eq]
  have h2 : ∑ k : Fin N, ‖v k.succ - v k.castSucc‖ ^ 2 =
      (∑ k : Fin N, ((v k.castSucc).re - (v k.succ).re) ^ 2) + ∑ k : Fin N, ((v k.castSucc).im - (v k.succ).im) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [h2]
  have h3 : ∀ x : ℝ, 0 ≤ r0 / 2 * x ^ 2 := fun x => by positivity
  have h4 : ∀ x : ℝ, 0 ≤ rN / 2 * x ^ 2 := fun x => by positivity
  have h5 := mul_nonneg hc (add_nonneg (add_nonneg (h3 (v ⟨0, Nat.zero_lt_succ N⟩).re) (h4 (v ⟨N, Nat.lt_succ_self N⟩).re))
    (add_nonneg (h3 (v ⟨0, Nat.zero_lt_succ N⟩).im) (h4 (v ⟨N, Nat.lt_succ_self N⟩).im)))
  linarith

/-- **The form of the discrete Laplacian on amplitudes of two walls.** -/
theorem pairForm_robin_ge (N : ℕ) {r0 rN c : ℝ} (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (hc : 0 ≤ c) (w : Fin (N + 1) → Fin (N + 1) → ℂ) :
    c / 2 * pairGrad w ≤ pairForm (c • robinLaplacian N r0 rN) w := by
  unfold pairForm pairGrad
  rw [Complex.re_sum, Complex.re_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun j _ => robin_complex_form_ge N h0 hN hc fun i => w i j)
    (Finset.sum_le_sum fun i _ => robin_complex_form_ge N h0 hN hc fun j => w i j)

theorem robinLaplacian_posSemidef (N : ℕ) {r0 rN : ℝ} (h0 : 0 ≤ r0) (hN : 0 ≤ rN) : (robinLaplacian N r0 rN).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, robinLaplacian_symm]
  · have h1 : star v ⬝ᵥ (robinLaplacian N r0 rN *ᵥ v) = ∑ i, ∑ j, v i * robinLaplacian N r0 rN i j * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, mul_assoc]
    rw [h1, Proofs.robinLaplacian_quad_eq]
    positivity

/-- The Robin terms of the wall are positive. -/
theorem wallLaplacian_params {R : ℕ} (hR : 0 < R) :
    0 ≤ 1 - (Real.cosh (2 * betaR R) + 1) * (Real.cosh (2 * betaStar (betaR R)) - 1) ∧
      0 ≤ 1 - (Real.cosh (2 * betaR R) - 1) * (Real.cosh (2 * betaStar (betaR R)) - 1) := by
  have hβ : betaC < betaR R := by
    have : (0:ℝ) < 1 / R := by positivity
    unfold betaR
    linarith
  obtain ⟨h1, h2, h3⟩ := Proofs.robin_boundary_params_pos hβ
  constructor <;> linarith

end IsingParticleCounting
