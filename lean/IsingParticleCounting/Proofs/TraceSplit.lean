-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.TraceTools

@[expose] public section

/-!
# Hilbert--Schmidt norms along two overlapping projections
-/

namespace IsingParticleCounting

open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]

theorem IsFrame.idem {E : X →L[ℂ] X} {e : ι → X} (hE : IsFrame E e) (f : X) : E (E f) = E f := by
  rw [hE.apply f, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hE.fix]

section
variable {EJ EA : X →L[ℂ] X} {eJ : ι → X} {eA : α → X} (hJ : IsFrame EJ eJ) (hA : IsFrame EA eA) (hAJ : ∀ f, EJ (EA f) = EA f)
include hJ hA hAJ

theorem IsFrame.sub_proj (f : X) : EA (EJ f) = EA f := ext_inner_left ℂ fun g => by rw [← hA.symm, ← hJ.symm, hAJ, hA.symm]

/-- Pythagoras along `E_J = E_A + (E_J - E_A)`. -/
theorem IsFrame.fhs_split (B : X →L[ℂ] X) : fhs eJ B = fhs eJ (B ∘L EA) + fhs eJ (B ∘L (EJ - EA)) := by
  have hAJ' := hJ.sub_proj hA hAJ
  have hcross : ∑ i, ⟪B (EA (eJ i)), B ((EJ - EA) (eJ i))⟫_ℂ = 0 := by
    have h1 : ∑ i, ⟪B (EA (eJ i)), B ((EJ - EA) (eJ i))⟫_ℂ =
        ftr eJ (EA ∘L EJ ∘L ((ContinuousLinearMap.adjoint B ∘L B) ∘L (EJ - EA))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hAJ', ← hA.symm, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, hJ.ftr_cyclic]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : (EJ - EA) (EJ (EA (eJ i))) = 0 := by simp only [sub_apply, hAJ, hA.idem, sub_self]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h2, map_zero, map_zero, inner_zero_right]
  have hre : ∑ i, (⟪B (EA (eJ i)), B ((EJ - EA) (eJ i))⟫_ℂ).re = 0 := by
    have := congrArg Complex.re hcross
    rwa [Complex.re_sum, Complex.zero_re] at this
  have hone : ∀ i, ‖B (eJ i)‖ ^ 2 = ‖(B ∘L EA) (eJ i)‖ ^ 2 + ‖(B ∘L (EJ - EA)) (eJ i)‖ ^ 2 +
      2 * (⟪B (EA (eJ i)), B ((EJ - EA) (eJ i))⟫_ℂ).re := fun i => by
    have h1 : B (eJ i) = B (EA (eJ i)) + B ((EJ - EA) (eJ i)) := by
      rw [← map_add]
      congr 1
      simp only [sub_apply, hJ.fix]
      abel
    rw [h1, @norm_add_sq ℂ]
    simp only [ContinuousLinearMap.comp_apply, RCLike.re_to_complex]
    ring
  simp only [fhs]
  rw [Finset.sum_congr rfl fun i _ => hone i, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre]
  ring

end

/-- Three projections `E_A, E_B ≤ E_J` with finite orthonormal bases, and an orthogonal projection `P`. The square of the
Hilbert--Schmidt norm of `P E_J` is at most the one of `P E_A` plus `(‖P E_B‖₂ + δ)²`, if `δ²` bounds the trace of `D* D` for
`D = (E_J - E_A)(E_J - E_B) P`. -/
theorem fhs_subadditive {EJ EA EB P : X →L[ℂ] X} {eJ : ι → X} {eA : α → X} {eB : β → X} (hJ : IsFrame EJ eJ) (hA : IsFrame EA eA)
    (hB : IsFrame EB eB) (hAJ : ∀ f, EJ (EA f) = EA f) (hBJ : ∀ f, EJ (EB f) = EB f) (hP : ∀ f g, ⟪P f, g⟫_ℂ = ⟪f, P g⟫_ℂ)
    (hPP : ∀ f, P (P f) = P f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ‖ftr eJ ((((EJ - EB) ∘L (EJ - EA)) ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P)) ∘L P)‖ ≤ δ ^ 2) :
    fhs eJ P ≤ fhs eA P + (Real.sqrt (fhs eB P) + δ) ^ 2 := by
  have hAJ' := hJ.sub_proj hA hAJ
  have hBJ' := hJ.sub_proj hB hBJ
  have hMs : ∀ f g, ⟪(EJ - EA) f, g⟫_ℂ = ⟪f, (EJ - EA) g⟫_ℂ := fun f g => by
    simp only [sub_apply, inner_sub_left, inner_sub_right, hJ.symm, hA.symm]
  have hNs : ∀ f g, ⟪(EJ - EB) f, g⟫_ℂ = ⟪f, (EJ - EB) g⟫_ℂ := fun f g => by
    simp only [sub_apply, inner_sub_left, inner_sub_right, hJ.symm, hB.symm]
  have hJM : ∀ f, EJ ((EJ - EA) f) = (EJ - EA) f := fun f => by simp only [sub_apply, map_sub, hJ.idem, hAJ]
  have hJN : ∀ f, EJ ((EJ - EB) f) = (EJ - EB) f := fun f => by simp only [sub_apply, map_sub, hJ.idem, hBJ]
  have hfA : fhs eJ (P ∘L EA) = fhs eA P := hJ.fhs_comp hA (fun k => by
    have := hAJ (eA k)
    rwa [hA.fix] at this) P
  have hfB : fhs eJ (P ∘L EB) = fhs eB P := hJ.fhs_comp hB (fun k => by
    have := hBJ (eB k)
    rwa [hB.fix] at this) P
  have hPM : P ∘L (EJ - EA) = (P ∘L EB) ∘L (EJ - EA) + P ∘L (EJ - EB) ∘L (EJ - EA) := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.comp_apply, add_apply]
    rw [← map_add]
    congr 1
    rw [sub_apply EJ EB, hJM]
    abel
  have hfirst : fhs eJ ((P ∘L EB) ∘L (EJ - EA)) ≤ fhs eB P := by
    rw [← hfB, hJ.fhs_split hA hAJ (P ∘L EB)]
    exact le_add_of_nonneg_left (fhs_nonneg _ _)
  have hsecond : fhs eJ (P ∘L (EJ - EB) ∘L (EJ - EA)) ≤ δ ^ 2 := by
    have h1 : ((fhs eJ (P ∘L (EJ - EB) ∘L (EJ - EA)) : ℝ) : ℂ) =
        ftr eJ ((((EJ - EA) ∘L (EJ - EB)) ∘L P) ∘L EJ ∘L ((EJ - EB) ∘L (EJ - EA))) := by
      rw [fhs, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : ((‖(P ∘L (EJ - EB) ∘L (EJ - EA)) (eJ i)‖ ^ 2 : ℝ) : ℂ) =
          ⟪(P ∘L (EJ - EB) ∘L (EJ - EA)) (eJ i), (P ∘L (EJ - EB) ∘L (EJ - EA)) (eJ i)⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h2]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hP, hPP, hNs, hMs, hJN]
    have h3 : ftr eJ (((EJ - EB) ∘L (EJ - EA)) ∘L EJ ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P)) =
        ftr eJ ((((EJ - EB) ∘L (EJ - EA)) ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P)) ∘L P) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hPP, hJM]
    rw [hJ.ftr_cyclic, h3] at h1
    rw [← h1, Complex.norm_real, Real.norm_of_nonneg (fhs_nonneg _ _)] at hδ
    exact hδ
  rw [hJ.fhs_split hA hAJ P, hfA]
  refine add_le_add_right ?_ _
  have h4 : Real.sqrt (fhs eJ (P ∘L (EJ - EA))) ≤ Real.sqrt (fhs eB P) + δ := by
    rw [hPM]
    refine (sqrt_fhs_add_le eJ _ _).trans (add_le_add (Real.sqrt_le_sqrt hfirst) ?_)
    rw [← Real.sqrt_sq hδ0]
    exact Real.sqrt_le_sqrt hsecond
  calc fhs eJ (P ∘L (EJ - EA)) = Real.sqrt (fhs eJ (P ∘L (EJ - EA))) ^ 2 := (Real.sq_sqrt (fhs_nonneg _ _)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2

end IsingParticleCounting
