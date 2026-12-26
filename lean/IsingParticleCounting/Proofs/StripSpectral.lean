-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms
public import IsingParticleCounting.Proofs.StripResolvent

@[expose] public section

/-!
# The energy of two walls and the smoothed amplitude

Let `A` be a real symmetric matrix with nonnegative eigenvalues, `J = (1 + t A)⁻¹`, and let `e` be a function with
`a + 8 (1 - (1 + t λ)⁻¹) ≤ e λ` for `λ ≥ 0`. The form of `e(A)`, acting on both walls of an amplitude `g`, is at least
`2 a ‖g‖²`, plus the form of `8 t A` at the smoothed amplitude `w = J g Jᵀ`, plus `4 ‖g - w‖²`.
-/

namespace IsingParticleCounting

open Matrix Finset
open IsingParticleCounting.Proofs (robinLaplacian)

section Diagonal
variable {n : ℕ}

/-- The complex matrix of a real matrix. -/
noncomputable abbrev cplx (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := M.map ((↑) : ℝ → ℂ)

theorem cplx_mul (M P : Matrix (Fin n) (Fin n) ℝ) : cplx (M * P) = cplx M * cplx P :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem cplx_one : cplx (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  Matrix.map_one ((↑) : ℝ → ℂ) Complex.ofReal_zero Complex.ofReal_one

theorem cplx_conjTranspose (M : Matrix (Fin n) (Fin n) ℝ) : (cplx M)ᴴ = cplx Mᵀ := by
  ext i j
  simp [cplx, Matrix.conjTranspose_apply]

theorem pairNormSq_eq_trace (g : Fin n → Fin n → ℂ) : pairNormSq g = (trace ((of g)ᴴ * of g)).re := by
  unfold pairNormSq
  rw [Finset.sum_comm, trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Matrix.of_apply]

theorem pairForm_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) :
    pairForm M g = (trace ((of g)ᴴ * cplx M * of g)).re + (trace (of g * cplx Mᵀ * (of g)ᴴ)).re := by
  unfold pairForm
  congr 2
  · rw [trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ => by simp [Matrix.conjTranspose_apply, _root_.mul_assoc]
  · rw [trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j' _ => by simp [Matrix.conjTranspose_apply]; ring

/-- The amplitude in the coordinates of an orthogonal matrix `U`. -/
noncomputable def pairCoord (U : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => (cplx Uᵀ * of g * cplx U) i j

theorem of_pairCoord (U : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) : of (pairCoord U g) = cplx Uᵀ * of g * cplx U := by
  ext i j; rfl

theorem conjTranspose_pairCoord (U : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) :
    (of (pairCoord U g))ᴴ = cplx Uᵀ * (of g)ᴴ * cplx U := by
  rw [of_pairCoord]
  simp only [conjTranspose_mul, cplx_conjTranspose, transpose_transpose, Matrix.mul_assoc]

theorem cplx_diagonal (d : Fin n → ℝ) : cplx (diagonal d) = diagonal fun i => ((d i : ℝ) : ℂ) := by
  rw [cplx, diagonal_map Complex.ofReal_zero]

theorem conj_diagonal_symm (U : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : (U * diagonal d * Uᵀ)ᵀ = U * diagonal d * Uᵀ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

variable {U : Matrix (Fin n) (Fin n) ℝ}

theorem pairNormSq_coord (hU : U * Uᵀ = 1) (g : Fin n → Fin n → ℂ) : pairNormSq (pairCoord U g) = pairNormSq g := by
  have h1 : cplx U * cplx Uᵀ = 1 := by rw [← cplx_mul, hU, cplx_one]
  rw [pairNormSq_eq_trace, pairNormSq_eq_trace, conjTranspose_pairCoord, of_pairCoord]
  congr 1
  calc trace (cplx Uᵀ * (of g)ᴴ * cplx U * (cplx Uᵀ * of g * cplx U))
      = trace (cplx Uᵀ * ((of g)ᴴ * (cplx U * cplx Uᵀ) * of g * cplx U)) := by simp only [Matrix.mul_assoc]
    _ = trace ((of g)ᴴ * of g * (cplx U * cplx Uᵀ)) := by
        rw [trace_mul_comm, h1, Matrix.mul_one, Matrix.mul_assoc, h1]
    _ = _ := by rw [h1, Matrix.mul_one]

/-- The form of a matrix that is diagonal in the coordinates of `U`. -/
theorem pairForm_diagonal (hU : U * Uᵀ = 1) (d : Fin n → ℝ) (g : Fin n → Fin n → ℂ) :
    pairForm (U * diagonal d * Uᵀ) g = ∑ i, ∑ j, (d i + d j) * ‖pairCoord U g i j‖ ^ 2 := by
  have h1 : cplx U * cplx Uᵀ = 1 := by rw [← cplx_mul, hU, cplx_one]
  have h2 : trace ((of g)ᴴ * cplx (U * diagonal d * Uᵀ) * of g) =
      trace ((of (pairCoord U g))ᴴ * cplx (diagonal d) * of (pairCoord U g)) := by
    rw [conjTranspose_pairCoord, of_pairCoord, cplx_mul, cplx_mul]
    calc trace ((of g)ᴴ * (cplx U * cplx (diagonal d) * cplx Uᵀ) * of g)
        = trace ((of g)ᴴ * (cplx U * cplx (diagonal d) * cplx Uᵀ) * of g * (cplx U * cplx Uᵀ)) := by rw [h1, Matrix.mul_one]
      _ = trace (cplx Uᵀ * ((of g)ᴴ * (cplx U * cplx (diagonal d) * cplx Uᵀ) * of g * cplx U)) := by
          rw [trace_mul_comm (cplx Uᵀ)]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h3 : trace (of g * cplx (U * diagonal d * Uᵀ) * (of g)ᴴ) =
      trace (of (pairCoord U g) * cplx (diagonal d) * (of (pairCoord U g))ᴴ) := by
    rw [conjTranspose_pairCoord, of_pairCoord, cplx_mul, cplx_mul]
    calc trace (of g * (cplx U * cplx (diagonal d) * cplx Uᵀ) * (of g)ᴴ)
        = trace (of g * (cplx U * cplx (diagonal d) * cplx Uᵀ) * (of g)ᴴ * (cplx U * cplx Uᵀ)) := by rw [h1, Matrix.mul_one]
      _ = trace (cplx Uᵀ * (of g * (cplx U * cplx (diagonal d) * cplx Uᵀ) * (of g)ᴴ * cplx U)) := by
          rw [trace_mul_comm (cplx Uᵀ)]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [pairForm_eq_trace, conj_diagonal_symm, h2, h3, cplx_diagonal]
  generalize pairCoord U g = k
  have h4 : (trace ((of k)ᴴ * diagonal (fun i => ((d i : ℝ) : ℂ)) * of k)).re = ∑ i, ∑ j, d i * ‖k i j‖ ^ 2 := by
    rw [trace, Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm, Matrix.of_apply]
  have h5 : (trace (of k * diagonal (fun i => ((d i : ℝ) : ℂ)) * (of k)ᴴ)).re = ∑ i, ∑ j, d j * ‖k i j‖ ^ 2 := by
    rw [trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, mul_comm, Matrix.of_apply]
  rw [h4, h5, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem of_pairSmooth (J : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) :
    of (pairSmooth J g) = cplx J * of g * cplx Jᵀ := by
  ext i j
  rw [Matrix.of_apply, pairSmooth_apply, Fintype.sum_prod_type, Finset.sum_comm, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [cplx, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
  push_cast
  ring

theorem pairCoord_smooth (hU' : Uᵀ * U = 1) (d : Fin n → ℝ) (g : Fin n → Fin n → ℂ) (i j : Fin n) :
    pairCoord U (pairSmooth (U * diagonal d * Uᵀ) g) i j = ((d i * d j : ℝ) : ℂ) * pairCoord U g i j := by
  have h1 : cplx Uᵀ * cplx U = 1 := by rw [← cplx_mul, hU', cplx_one]
  have h2 : of (pairCoord U (pairSmooth (U * diagonal d * Uᵀ) g)) =
      cplx (diagonal d) * of (pairCoord U g) * cplx (diagonal d) := by
    rw [of_pairCoord, of_pairSmooth, conj_diagonal_symm, of_pairCoord, cplx_mul, cplx_mul]
    calc cplx Uᵀ * (cplx U * cplx (diagonal d) * cplx Uᵀ * of g * (cplx U * cplx (diagonal d) * cplx Uᵀ)) * cplx U
        = (cplx Uᵀ * cplx U) * cplx (diagonal d) * (cplx Uᵀ * of g * cplx U) * cplx (diagonal d) * (cplx Uᵀ * cplx U) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  have h3 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) h2
  simp only [cplx_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply] at h3
  rw [h3]
  push_cast
  ring

theorem pairCoord_sub (g h : Fin n → Fin n → ℂ) (i j : Fin n) : pairCoord U (g - h) i j = pairCoord U g i j - pairCoord U h i j := by
  have h1 : of (g - h) = of g - of h := by ext a b; rfl
  simp only [pairCoord, h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]

end Diagonal

/-- The scalar inequality in the coordinates of the eigenvectors. -/
theorem scalar_form_ge {a t x y ex ey : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) (h1 : a + 8 * (1 - (1 + t * x)⁻¹) ≤ ex)
    (h2 : a + 8 * (1 - (1 + t * y)⁻¹) ≤ ey) :
    2 * a + (8 * t * x + 8 * t * y) * ((1 + t * x)⁻¹ * (1 + t * y)⁻¹) ^ 2 + 4 * (1 - (1 + t * x)⁻¹ * (1 + t * y)⁻¹) ^ 2 ≤ ex + ey := by
  have hx1 : 0 < 1 + t * x := by positivity
  have hy1 : 0 < 1 + t * y := by positivity
  set p := (1 + t * x)⁻¹ with hp
  set q := (1 + t * y)⁻¹ with hq
  have hp0 : 0 < p := inv_pos.mpr hx1
  have hq0 : 0 < q := inv_pos.mpr hy1
  have hp1 : p ≤ 1 := inv_le_one_of_one_le₀ (by have := mul_nonneg ht hx; linarith)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by have := mul_nonneg ht hy; linarith)
  have hpx : t * x * p = 1 - p := by
    have : (1 + t * x) * p = 1 := mul_inv_cancel₀ hx1.ne'
    linarith
  have hqy : t * y * q = 1 - q := by
    have : (1 + t * y) * q = 1 := mul_inv_cancel₀ hy1.ne'
    linarith
  have e1 : (8 * t * x + 8 * t * y) * (p * q) ^ 2 = 8 * ((1 - p) * p * q ^ 2 + (1 - q) * q * p ^ 2) := by
    rw [← hpx, ← hqy]; ring
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp0.le hp1
  have e2 : (1 - p) * p * q ^ 2 ≤ (1 - p) * p := mul_le_of_le_one_right (mul_nonneg (by linarith) hp0.le) hq2
  have e3 : (1 - q) * q * p ^ 2 ≤ (1 - q) * q := mul_le_of_le_one_right (mul_nonneg (by linarith) hq0.le) hp2
  have e4 : (1 - p * q) ^ 2 ≤ 2 * ((1 - p) ^ 2 + (1 - q) ^ 2) := by
    have e5 : 0 ≤ 1 - p * q := by nlinarith
    have e6 : 1 - p * q ≤ (1 - p) + (1 - q) := by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)]
    nlinarith [pow_le_pow_left₀ e5 e6 2, sq_nonneg ((1 - p) - (1 - q))]
  rw [e1]
  nlinarith

/-- **The energy of two walls and the smoothed amplitude.** -/
theorem pairForm_cfc_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {e : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (he : ∀ x, 0 ≤ x → a + 8 * (1 - (1 + t * x)⁻¹) ≤ e x) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ, (1 + t • A) * J = 1 ∧ (∀ i j, J i j = J j i) ∧ ∀ g : Fin n → Fin n → ℂ,
      2 * a * pairNormSq g + pairForm ((8 * t) • A) (pairSmooth J g) + 4 * pairNormSq (g - pairSmooth J g) ≤ pairForm (cfc e A) g := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  set lam := hA.1.eigenvalues with hlam
  have hl0 : ∀ i, 0 ≤ lam i := hA.eigenvalues_nonneg
  have hU' : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU'
  have hcfc : ∀ f : ℝ → ℝ, cfc f A = U * diagonal (fun i => f (lam i)) * Uᵀ := by
    intro f
    rw [hA.1.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    rfl
  have hAd : A = U * diagonal lam * Uᵀ := by
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hAt : ∀ s : ℝ, s • A = U * diagonal (fun i => s * lam i) * Uᵀ := by
    intro s
    have h1 : (diagonal fun i => s * lam i) = s • diagonal lam := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, ← hAd]
  set j : Fin n → ℝ := fun i => (1 + t * lam i)⁻¹ with hj
  refine ⟨U * diagonal j * Uᵀ, ?_, fun i k => ?_, fun g => ?_⟩
  · have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + t • A = U * diagonal (fun i => 1 + t * lam i) * Uᵀ := by
      have h2 : (diagonal fun i => 1 + t * lam i) = (1 : Matrix (Fin n) (Fin n) ℝ) + diagonal fun i => t * lam i := by
        rw [← diagonal_one, diagonal_add]
      rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, hAt t]
    rw [h1]
    calc U * diagonal (fun i => 1 + t * lam i) * Uᵀ * (U * diagonal j * Uᵀ)
        = U * (diagonal (fun i => 1 + t * lam i) * (Uᵀ * U) * diagonal j) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hU', Matrix.mul_one, diagonal_mul_diagonal]
        have h3 : (diagonal fun i => (1 + t * lam i) * j i) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [← diagonal_one]
          congr 1
          funext i
          exact mul_inv_cancel₀ (by have := mul_nonneg ht (hl0 i); positivity)
        rw [h3, Matrix.mul_one, hU]
  · have hT : (U * diagonal j * Uᵀ)ᵀ = U * diagonal j * Uᵀ := by
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have h4 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hT
    exact h4
  · set k := pairCoord U g with hk
    have hw := fun a b => pairCoord_smooth hU' j g a b
    rw [hcfc e, hAt, pairForm_diagonal hU, pairForm_diagonal hU, ← pairNormSq_coord hU g,
      ← pairNormSq_coord hU (g - _), pairNormSq, pairNormSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : pairCoord U (g - pairSmooth (U * diagonal j * Uᵀ) g) a' b = ((1 - j a' * j b : ℝ) : ℂ) * k a' b := by
      rw [pairCoord_sub, hw]
      push_cast
      ring
    rw [h1, hw, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    have h3 := scalar_form_ge ht (hl0 a') (hl0 b) (he _ (hl0 a')) (he _ (hl0 b))
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖k a' b‖)
    linarith

end IsingParticleCounting
