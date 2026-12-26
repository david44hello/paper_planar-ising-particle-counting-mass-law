-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Finite traces

For a finite orthonormal family `e` with the projection `E` on its span: the trace `∑ ⟪e_i, A e_i⟫` of `E A E`, the square
`∑ ‖A e_i‖²` of the Hilbert--Schmidt norm of `A E`, the cyclic rule, and the inequality of Cauchy and Schwarz.
-/

namespace IsingParticleCounting

open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `E` is the orthogonal projection on the span of the orthonormal family `e`. -/
structure IsFrame (E : X →L[ℂ] X) (e : ι → X) : Prop where
  orth : Orthonormal ℂ e
  apply : ∀ f, E f = ∑ i, ⟪e i, f⟫_ℂ • e i

/-- The trace of `E A E`. -/
noncomputable def ftr (e : ι → X) (A : X →L[ℂ] X) : ℂ := ∑ i, ⟪e i, A (e i)⟫_ℂ

/-- The square of the Hilbert--Schmidt norm of `A E`. -/
noncomputable def fhs (e : ι → X) (A : X →L[ℂ] X) : ℝ := ∑ i, ‖A (e i)‖ ^ 2

theorem fhs_nonneg (e : ι → X) (A : X →L[ℂ] X) : 0 ≤ fhs e A := Finset.sum_nonneg fun _ _ => sq_nonneg _

section
variable {E : X →L[ℂ] X} {e : ι → X} (hE : IsFrame E e)
include hE

theorem IsFrame.symm (f g : X) : ⟪E f, g⟫_ℂ = ⟪f, E g⟫_ℂ := by
  rw [hE.apply, hE.apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

theorem IsFrame.fix (i : ι) : E (e i) = e i := by
  classical
  rw [hE.apply, Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq_to_K, hE.orth.1 i]; simp
  · intro j _ hj
    rw [hE.orth.2 hj, zero_smul]
  · simp

theorem IsFrame.adjoint_eq : ContinuousLinearMap.adjoint E = E :=
  ((ContinuousLinearMap.eq_adjoint_iff E E).2 hE.symm).symm

/-- Parseval's identity on the range of `E`. -/
theorem IsFrame.inner_eq_sum (f g : X) : ⟪f, E g⟫_ℂ = ∑ i, ⟪f, e i⟫_ℂ * ⟪e i, g⟫_ℂ := by
  rw [hE.apply, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]

theorem IsFrame.norm_sq_eq_sum (f : X) : ‖E f‖ ^ 2 = ∑ i, ‖⟪e i, f⟫_ℂ‖ ^ 2 := by
  have h1 : ⟪E f, E f⟫_ℂ = ((∑ i, ‖⟪e i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hE.inner_eq_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hE.symm, hE.fix, ← inner_conj_symm f, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h2 : ((‖E f‖ ^ 2 : ℝ) : ℂ) = ⟪E f, E f⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  exact Complex.ofReal_injective (h2.trans h1)

/-- The cyclic rule. -/
theorem IsFrame.ftr_cyclic (A B : X →L[ℂ] X) : ftr e (A ∘L E ∘L B) = ftr e (B ∘L E ∘L A) := by
  have h : ∀ A B : X →L[ℂ] X, ftr e (A ∘L E ∘L B) = ∑ i, ∑ j, ⟪e i, A (e j)⟫_ℂ * ⟪e j, B (e i)⟫_ℂ := fun A B => by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hE.apply, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_right, mul_comm]
  rw [h, h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The Hilbert--Schmidt norm does not depend on the side: Bessel's inequality for a second family. -/
theorem IsFrame.sum_norm_sq_le {d : κ → X} (hd : Orthonormal ℂ d) (B : X →L[ℂ] X) :
    ∑ k, ‖E (B (d k))‖ ^ 2 ≤ fhs e (ContinuousLinearMap.adjoint B) := by
  simp only [hE.norm_sq_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ∀ k, ‖⟪e i, B (d k)⟫_ℂ‖ = ‖⟪d k, ContinuousLinearMap.adjoint B (e i)⟫_ℂ‖ := fun k => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
  simp only [h1]
  exact hd.sum_inner_products_le _

/-- The inequality of Cauchy and Schwarz: the trace of `A E Z` over another family `d`. -/
theorem IsFrame.norm_ftr_le {d : κ → X} (hd : Orthonormal ℂ d) (A Z : X →L[ℂ] X) :
    ‖ftr d (A ∘L E ∘L Z)‖ ≤ Real.sqrt (fhs e A) * Real.sqrt (fhs d Z) := by
  have h1 : ∀ k, ‖⟪d k, (A ∘L E ∘L Z) (d k)⟫_ℂ‖ ≤ ‖E (ContinuousLinearMap.adjoint A (d k))‖ * ‖Z (d k)‖ := fun k => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, ← hE.symm]
    exact norm_inner_le_norm _ _
  have h2 := hE.sum_norm_sq_le hd (ContinuousLinearMap.adjoint A)
  rw [ContinuousLinearMap.adjoint_adjoint] at h2
  calc ‖ftr d (A ∘L E ∘L Z)‖ ≤ ∑ k, ‖E (ContinuousLinearMap.adjoint A (d k))‖ * ‖Z (d k)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h1 k)
    _ ≤ Real.sqrt (∑ k, ‖E (ContinuousLinearMap.adjoint A (d k))‖ ^ 2) * Real.sqrt (∑ k, ‖Z (d k)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)

/-- If the span of `d` is contained in the span of `e`, the Hilbert--Schmidt norm of `B F` can be computed with `e`. -/
theorem IsFrame.fhs_comp {F : X →L[ℂ] X} {d : κ → X} (hF : IsFrame F d) (hEF : ∀ k, E (d k) = d k) (B : X →L[ℂ] X) :
    fhs e (B ∘L F) = fhs d B := by
  classical
  have h1 : ((fhs e (B ∘L F) : ℝ) : ℂ) = ∑ i, ∑ k, ∑ l, (⟪d l, e i⟫_ℂ * ⟪e i, d k⟫_ℂ) * ⟪B (d k), B (d l)⟫_ℂ := by
    rw [fhs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ((‖(B ∘L F) (e i)‖ ^ 2 : ℝ) : ℂ) = ⟪(B ∘L F) (e i), (B ∘L F) (e i)⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h2, ContinuousLinearMap.comp_apply, hF.apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have h3 : ((fhs d B : ℝ) : ℂ) = ∑ k, ⟪B (d k), B (d k)⟫_ℂ := by
    rw [fhs, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h4 : ((fhs e (B ∘L F) : ℝ) : ℂ) = ((fhs d B : ℝ) : ℂ) := by
    rw [h1, h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have h5 : ∀ l, ∑ i, (⟪d l, e i⟫_ℂ * ⟪e i, d k⟫_ℂ) * ⟪B (d k), B (d l)⟫_ℂ = ⟪d l, d k⟫_ℂ * ⟪B (d k), B (d l)⟫_ℂ := fun l => by
      rw [← Finset.sum_mul, ← hE.inner_eq_sum, hEF]
    rw [Finset.sum_congr rfl fun l _ => h5 l, Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, hF.orth.1 k]; simp
    · intro l _ hl
      rw [hF.orth.2 hl, zero_mul]
    · simp
  exact Complex.ofReal_injective h4

end

theorem fhs_comp_le (e : ι → X) (A B : X →L[ℂ] X) : fhs e (A ∘L B) ≤ ‖A‖ ^ 2 * fhs e B := by
  rw [fhs, fhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

/-- The triangle inequality for the Hilbert--Schmidt norm. -/
theorem sqrt_fhs_add_le (e : ι → X) (A B : X →L[ℂ] X) :
    Real.sqrt (fhs e (A + B)) ≤ Real.sqrt (fhs e A) + Real.sqrt (fhs e B) := by
  have h : ∀ A : X →L[ℂ] X, Real.sqrt (fhs e A) = ‖(WithLp.toLp 2 fun i => A (e i) : PiLp 2 fun _ : ι => X)‖ := fun A => by
    rw [PiLp.norm_eq_of_L2]
    rfl
  rw [h, h, h]
  exact norm_add_le (WithLp.toLp 2 fun i => A (e i) : PiLp 2 fun _ : ι => X) (WithLp.toLp 2 fun i => B (e i))

end IsingParticleCounting
