-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.SliceBound

@[expose] public section

/-!
# Lipschitz functions on a strip and their channel coefficients

A function `u (s, t)` that is Lipschitz, vanishes for `t = 0`, for large `t` and on two lines
`s = ℓ`, `s = L - ℓ` has the channel coefficients `h_i(s) = ∫ φ_i(t) u(s, t) dt`. These are
Lipschitz, and `∑ h_i'(s)² ≤ ∫ (∂_s u)² dt` for almost all `s`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- `u` is Lipschitz and vanishes for `t = 0`, for `t ≥ B`, for `s = ℓ` and for `s = L - ℓ`. -/
structure IsStripFun (u : ℝ × ℝ → ℝ) (K : NNReal) (B ℓ L : ℝ) : Prop where
  lip : LipschitzWith K u
  B_nonneg : 0 ≤ B
  zero : ∀ s, u (s, 0) = 0
  far : ∀ s t, B ≤ t → u (s, t) = 0
  left : ∀ t, u (ℓ, t) = 0
  right : ∀ t, u (L - ℓ, t) = 0

/-- The coefficient of `u (s, ·)` in the channel `i`. -/
noncomputable def channelCoef (κ : ℝ) (i : ℕ) (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), airyPhi κ i t * u (s, t)

namespace IsStripFun

variable {u : ℝ × ℝ → ℝ} {K : NNReal} {B ℓ L : ℝ}

theorem abs_sub_snd_le (hu : IsStripFun u K B ℓ L) (s x y : ℝ) :
    |u (s, y) - u (s, x)| ≤ K * |y - x| := by
  have h := hu.lip.dist_le_mul (s, y) (s, x)
  simpa [Prod.dist_eq, Real.dist_eq] using h

theorem abs_sub_fst_le (hu : IsStripFun u K B ℓ L) (t x y : ℝ) :
    |u (y, t) - u (x, t)| ≤ K * |y - x| := by
  have h := hu.lip.dist_le_mul (y, t) (x, t)
  simpa [Prod.dist_eq, Real.dist_eq] using h

theorem abs_le (hu : IsStripFun u K B ℓ L) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) : |u (s, t)| ≤ K * B := by
  rcases le_total t B with h | h
  · have h1 := hu.abs_sub_snd_le s 0 t
    rw [hu.zero, sub_zero, sub_zero, abs_of_nonneg ht] at h1
    exact h1.trans (by gcongr)
  · rw [hu.far s t h, abs_zero]
    exact mul_nonneg K.2 hu.B_nonneg

/-- Every slice belongs to the class of functions on the half line. -/
theorem isHalfLineFun (hu : IsStripFun u K B ℓ L) (s : ℝ) :
    IsHalfLineFun (fun t => u (s, t)) (K * (B + 1) * Real.exp B) 1 := by
  have hB := hu.B_nonneg
  have hK : (0 : ℝ) ≤ K := K.2
  have hexp : ∀ x, x ≤ B → K * (B + 1) ≤ K * (B + 1) * Real.exp B * Real.exp (-(1 * x)) := by
    intro x hx
    rw [mul_assoc _ (Real.exp B), ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith))
  refine ⟨hu.zero s, by positivity, one_pos, fun x hx => ?_, fun x y hx hxy => ?_⟩
  · rcases le_total x B with h | h
    · have h1 := hu.abs_le s hx
      have h2 : (K : ℝ) * B ≤ K * (B + 1) := by gcongr; linarith
      exact h1.trans (h2.trans (hexp x h))
    · simp only [hu.far s x h, abs_zero]
      positivity
  · have hd : 0 ≤ y - x := by linarith
    rcases le_total x B with h | h
    · have h1 := hu.abs_sub_snd_le s x y
      rw [abs_of_nonneg hd] at h1
      have h2 : (K : ℝ) ≤ K * (B + 1) := le_mul_of_one_le_right hK (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans (hexp x h)) hd)
    · simp only [hu.far s x h, hu.far s y (h.trans hxy), sub_zero, abs_zero]
      positivity

theorem abs_fderiv_fst_le (hu : IsStripFun u K B ℓ L) (p : ℝ × ℝ) :
    |fderiv ℝ u p (1, 0)| ≤ K := by
  have h := (fderiv ℝ u p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu.lip) (1, 0)
  simpa [Prod.norm_def] using h

theorem abs_fderiv_snd_le (hu : IsStripFun u K B ℓ L) (p : ℝ × ℝ) :
    |fderiv ℝ u p (0, 1)| ≤ K := by
  have h := (fderiv ℝ u p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu.lip) (0, 1)
  simpa [Prod.norm_def] using h

theorem fderiv_eq_zero (hu : IsStripFun u K B ℓ L) {s t : ℝ} (ht : B < t) :
    fderiv ℝ u (s, t) = 0 := by
  have h : u =ᶠ[𝓝 (s, t)] fun _ => 0 := by
    have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), B < p.2 :=
      continuous_snd.continuousAt.eventually (lt_mem_nhds ht)
    filter_upwards [h1] with p hp using hu.far p.1 p.2 hp.le
  rw [h.fderiv_eq]
  simp

/-- A measurable function that is bounded for `t ≤ B` and vanishes for `t > B` is integrable. -/
theorem integrableOn_strip {G : ℝ × ℝ → ℝ} (hG : Measurable G) {a b B M : ℝ}
    (hb : ∀ s ∈ Ioc a b, ∀ t ∈ Ioc 0 B, |G (s, t)| ≤ M) (h0 : ∀ s t, B < t → G (s, t) = 0) :
    IntegrableOn G (Ioc a b ×ˢ Ioi 0) := by
  have h1 : IntegrableOn G (Ioc a b ×ˢ Ioc 0 B) := by
    refine Measure.integrableOn_of_bounded (M := M) ?_ hG.aestronglyMeasurable ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact hb p.1 hp.1 p.2 hp.2
  refine IntegrableOn.of_forall_sdiff_eq_zero h1 (measurableSet_Ioc.prod measurableSet_Ioi) ?_
  rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
  refine h0 s t ?_
  by_contra hlt
  exact hn ⟨hs, ht, not_lt.mp hlt⟩

theorem ae_ae_differentiableAt (hu : IsStripFun u K B ℓ L) :
    ∀ᵐ s : ℝ, ∀ᵐ t : ℝ, DifferentiableAt ℝ u (s, t) := by
  have h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ u p := hu.lip.ae_differentiableAt
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

theorem channelCoef_left (hu : IsStripFun u K B ℓ L) (κ : ℝ) (i : ℕ) :
    channelCoef κ i u ℓ = 0 := by simp [channelCoef, hu.left]

theorem channelCoef_right (hu : IsStripFun u K B ℓ L) (κ : ℝ) (i : ℕ) :
    channelCoef κ i u (L - ℓ) = 0 := by simp [channelCoef, hu.right]

variable {κ : ℝ}

theorem integrableOn_phi_mul (hu : IsStripFun u K B ℓ L) (hκ : 0 < κ) (i : ℕ) (s : ℝ) :
    IntegrableOn (fun t => airyPhi κ i t * u (s, t)) (Ioi 0) := by
  obtain ⟨C, r, h⟩ := airyPhi_isHalfLineFun hκ i
  exact h.integrableOn_mul (hu.isHalfLineFun s)

/-- The channel coefficients are Lipschitz. -/
theorem channelCoef_lipschitz (hu : IsStripFun u K B ℓ L) (hκ : 0 < κ) (i : ℕ) :
    ∃ K' : NNReal, LipschitzWith K' (channelCoef κ i u) := by
  obtain ⟨C, r, hφ⟩ := airyPhi_isHalfLineFun hκ i
  have hI : IntegrableOn (fun t => |airyPhi κ i t|) (Ioi 0) := hφ.integrableOn.abs
  refine ⟨Real.toNNReal ((∫ t in Ioi (0 : ℝ), |airyPhi κ i t|) * K), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h0 : 0 ≤ (∫ t in Ioi (0 : ℝ), |airyPhi κ i t|) * K :=
    mul_nonneg (integral_nonneg fun _ => abs_nonneg _) K.2
  rw [Real.coe_toNNReal _ h0, Real.dist_eq, Real.dist_eq, channelCoef, channelCoef,
    ← integral_sub (hu.integrableOn_phi_mul hκ i x) (hu.integrableOn_phi_mul hκ i y),
    ← Real.norm_eq_abs, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hI.mul_const _) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hu.abs_sub_fst_le t y x) (abs_nonneg _)

/-- The derivative of a channel coefficient, for almost all `s`. -/
theorem ae_deriv_channelCoef (hu : IsStripFun u K B ℓ L) (hκ : 0 < κ) (i : ℕ) :
    ∀ᵐ s : ℝ, deriv (channelCoef κ i u) s =
      ∫ t in Ioi (0 : ℝ), airyPhi κ i t * fderiv ℝ u (s, t) (1, 0) := by
  obtain ⟨C, r, hφ⟩ := airyPhi_isHalfLineFun hκ i
  filter_upwards [hu.ae_ae_differentiableAt] with s hs
  have hm : Measurable fun t : ℝ => fderiv ℝ u (s, t) (1, 0) :=
    (measurable_fderiv_apply_const ℝ u (1, 0)).comp measurable_prodMk_left
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun s t => airyPhi κ i t * u (s, t)) (x₀ := s) (s := univ)
    (F' := fun t => airyPhi κ i t * fderiv ℝ u (s, t) (1, 0))
    (bound := fun t => |airyPhi κ i t| * K) univ_mem
    (Eventually.of_forall fun x => (hu.integrableOn_phi_mul hκ i x).aestronglyMeasurable)
    (hu.integrableOn_phi_mul hκ i s)
    ((continuous_airyPhi κ i).measurable.mul hm).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_) (hφ.integrableOn.abs.mul_const _) ?_
  · exact h.2.deriv
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs, abs_mul, abs_abs,
      NNReal.abs_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.abs_sub_fst_le t y x) (abs_nonneg _)
  · refine ae_restrict_of_ae ?_
    filter_upwards [hs] with t ht
    have h1 : HasDerivAt (fun x : ℝ => (x, t)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
    exact (ht.hasFDerivAt.comp_hasDerivAt s h1).const_mul _

/-- **Bessel's inequality for the derivatives of the channel coefficients.** -/
theorem ae_sum_deriv_channelCoef_sq_le (hu : IsStripFun u K B ℓ L) (hκ : 0 < κ) (J : ℕ) :
    ∀ᵐ s : ℝ, ∑ i : Fin J, deriv (channelCoef κ i u) s ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), fderiv ℝ u (s, t) (1, 0) ^ 2 := by
  have h : ∀ᵐ s : ℝ, ∀ i : Fin J, deriv (channelCoef κ i u) s =
      ∫ t in Ioi (0 : ℝ), airyPhi κ i t * fderiv ℝ u (s, t) (1, 0) :=
    ae_all_iff.mpr fun i => hu.ae_deriv_channelCoef hκ i
  filter_upwards [h] with s hs
  simp only [hs]
  have hm : Measurable fun t : ℝ => fderiv ℝ u (s, t) (1, 0) :=
    (measurable_fderiv_apply_const ℝ u (1, 0)).comp measurable_prodMk_left
  have hL : MemLp (fun t : ℝ => fderiv ℝ u (s, t) (1, 0)) 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    have h1 : IntegrableOn (fun t : ℝ => fderiv ℝ u (s, t) (1, 0) ^ 2) (Ioc 0 B) := by
      refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) (by simp)
        (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hu.abs_fderiv_fst_le _) 2
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 measurableSet_Ioi ?_
    rintro t ⟨ht, hn⟩
    have hBt : B < t := by
      by_contra hlt
      exact hn ⟨ht, not_lt.mp hlt⟩
    simp [hu.fderiv_eq_zero hBt]
  refine bessel_inequality (φ := fun i : Fin J => airyPhi κ i) (fun i j => ?_)
    (fun i => airyPhi_memLp hκ i) hL
  rw [airyPhi_orthonormal hκ]
  simp [Fin.ext_iff]

end IsStripFun

end IsingParticleCounting
