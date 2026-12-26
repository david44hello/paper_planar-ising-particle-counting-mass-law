-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms
public import IsingParticleCounting.Proofs.StripDispersion
public import IsingParticleCounting.Proofs.StripSpectral
public import IsingParticleCounting.Proofs.StripGradient

@[expose] public section

/-!
# The low energies of the strip and a quadratic form on the grid

From the lower bound `StripLow`, the number of energies at most `μ + b u^(2/3)` is at most the dimension of a space of antisymmetric
amplitudes `w` on the grid with `R² / 8 ∑ ‖Δ w‖² + 2 M₀ u ⟨w, d w⟩ ≤ (b + η) u^(2/3) ∑ ‖w‖²`.
-/

namespace IsingParticleCounting

open Filter Topology Finset

theorem pairNormSq_nonneg {n : ℕ} (g : Fin n → Fin n → ℂ) : 0 ≤ pairNormSq g := by
  unfold pairNormSq
  positivity

theorem pairDist_nonneg (R : ℕ) {n : ℕ} (g : Fin n → Fin n → ℂ) : 0 ≤ pairDist R g := by
  unfold pairDist
  positivity

/-- `‖g‖² ≤ (1 + ρ) ‖w‖² + (1 + 1 / ρ) ‖g - w‖²`. -/
theorem pairNormSq_le_split {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (g w : Fin n → Fin n → ℂ) :
    ρ * pairNormSq g ≤ ρ * (1 + ρ) * pairNormSq w + (1 + ρ) * pairNormSq (g - w) := by
  unfold pairNormSq
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : ‖g i j‖ ≤ ‖w i j‖ + ‖(g - w) i j‖ := by
    have h2 := norm_add_le (w i j) ((g - w) i j)
    rwa [Pi.sub_apply, Pi.sub_apply, add_sub_cancel] at h2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := mul_le_mul_of_nonneg_left h3 hρ.le
  nlinarith [sq_nonneg (ρ * ‖w i j‖ - ‖(g - w) i j‖)]

/-- One vector: the bound for the smoothed amplitude, and the smoothing does not vanish. -/
theorem lattice_vector_bound {n m w2 z2 P Q T Dg Dw β e ρ δ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 2 / 5) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hx : x + e + 3 * δ + 2 * β ≤ ρ) (hm0 : 0 ≤ m) (hmn : m ≤ n) (hz : 0 ≤ z2)
    (h1 : 1.05 * 8 * (n - m) + P + β * Dg ≤ (8 + x + e + δ) * n) (h2 : 2 * (4 - δ) * m + Q + 4 * z2 ≤ P) (h3 : T ≤ Q)
    (h4 : Dw ≤ Dg + 2 * m) (h5 : ρ * m ≤ ρ * (1 + ρ) * w2 + (1 + ρ) * z2) :
    T + β * Dw ≤ ρ * (1 + ρ) * w2 ∧ (w2 = 0 → 0 ≤ T + β * Dw → n = 0) := by
  have h6 := mul_le_mul_of_nonneg_left h4 hβ
  have h7 : (x + e + 3 * δ + 2 * β) * n ≤ ρ * n := mul_le_mul_of_nonneg_right hx (hm0.trans hmn)
  have h8 : 2 * δ * m ≤ 2 * δ * n := mul_le_mul_of_nonneg_left hmn (by positivity)
  have h9 : 2 * β * m ≤ 2 * β * n := mul_le_mul_of_nonneg_left hmn (by positivity)
  have key : 2 / 5 * (n - m) + 4 * z2 + (T + β * Dw) ≤ ρ * n := by linarith
  have h10 : ρ * (n - m) ≤ 2 / 5 * (n - m) := mul_le_mul_of_nonneg_right hρ1.le (by linarith)
  have h11 : ρ * z2 ≤ 2 / 5 * z2 := mul_le_mul_of_nonneg_right hρ1.le hz
  refine ⟨by linarith, fun hw hT => ?_⟩
  rw [hw, mul_zero, zero_add] at h5
  have h12 : (2 / 5 - ρ) * (n - m) ≤ 0 := by linarith
  have h13 : n - m ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos (sub_pos.mpr hρ1) hcon]
  have h14 : z2 ≤ 0 := by linarith
  have h15 : ρ * m ≤ 0 := by nlinarith
  have h16 : m ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hρ hcon]
  linarith

theorem tendsto_rpow_nhdsGT_zero {s : ℝ} (hs : 0 < s) : Tendsto (fun u : ℝ => u ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u ^ s) (𝓝 0) (𝓝 ((0:ℝ) ^ s)) := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem M0_pos : 0 < M0 := by
  unfold M0
  positivity

/-- The errors of the form bound are small compared to `u^(2/3)`. -/
theorem eventually_strip_errors {C c₁ c₂ b η : ℝ} (hc₁ : 0 < c₁) (hη : 0 < η) : ∀ᶠ u in 𝓝[>] (0:ℝ),
    u ≤ 1 ∧ u ^ (-(9 / 8 : ℝ)) ≤ c₁ * u ^ (-(6 / 5 : ℝ)) ∧ c₂ * u ^ (-(6 / 5 : ℝ)) ≤ 4 * u ^ (-(5 / 4 : ℝ)) ∧
      b * u ^ (2 / 3 : ℝ) ≤ 0.32 ∧ (b + η / 2) * u ^ (2 / 3 : ℝ) < 2 / 5 ∧ (b + η / 2) ^ 2 * u ^ (2 / 3 : ℝ) ≤ η / 2 ∧
      η * u ^ (2 / 3 : ℝ) ≤ 4 ∧
      |C| * (u + |c₂| * u ^ (4 / 5 : ℝ)) * Real.log u⁻¹ + 4 * M0 * u ≤ η / 4 * u ^ (2 / 3 : ℝ) := by
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := eventually_mem_nhdsWithin
  have t1 := (tendsto_rpow_nhdsGT_zero (s := 3 / 40) (by norm_num)).eventually (gt_mem_nhds hc₁)
  have t2 := ((tendsto_rpow_nhdsGT_zero (s := 1 / 20) (by norm_num)).const_mul c₂).eventually
    (gt_mem_nhds (show c₂ * 0 < 4 by norm_num))
  have t3 := ((tendsto_rpow_nhdsGT_zero (s := 2 / 3) (by norm_num)).const_mul b).eventually
    (gt_mem_nhds (show b * 0 < 0.32 by norm_num))
  have t4 := ((tendsto_rpow_nhdsGT_zero (s := 2 / 3) (by norm_num)).const_mul (b + η / 2)).eventually
    (gt_mem_nhds (show (b + η / 2) * 0 < 2 / 5 by norm_num))
  have t5 := ((tendsto_rpow_nhdsGT_zero (s := 2 / 3) (by norm_num)).const_mul ((b + η / 2) ^ 2)).eventually
    (gt_mem_nhds (show (b + η / 2) ^ 2 * 0 < η / 2 by linarith))
  have t6 := ((tendsto_rpow_nhdsGT_zero (s := 2 / 3) (by norm_num)).const_mul η).eventually
    (gt_mem_nhds (show η * 0 < 4 by norm_num))
  have t7 : Tendsto (fun u : ℝ => |C| * (u ^ (1 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) +
      |C| * |c₂| * (u ^ (4 / 5 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) + 4 * M0 * u ^ (1 / 3 : ℝ)) (𝓝[>] 0)
      (𝓝 (|C| * 0 + |C| * |c₂| * 0 + 4 * M0 * 0)) :=
    (((tendsto_rpow_mul_log_inv_div_two_thirds (by norm_num)).const_mul _).add
      ((tendsto_rpow_mul_log_inv_div_two_thirds (by norm_num)).const_mul _)).add
      ((tendsto_rpow_nhdsGT_zero (by norm_num)).const_mul _)
  have t8 := t7.eventually (gt_mem_nhds (show |C| * 0 + |C| * |c₂| * 0 + 4 * M0 * 0 < η / 4 by simp; positivity))
  filter_upwards [hpos, Ioc_mem_nhdsGT one_pos, t1, t2, t3, t4, t5, t6, t8] with u hu h0 h1 h2 h3 h4 h5 h6 h7
  refine ⟨h0.2, ?_, ?_, h3.le, h4, h5.le, h6.le, ?_⟩
  · have e1 : u ^ (-(9 / 8 : ℝ)) = u ^ (3 / 40 : ℝ) * u ^ (-(6 / 5 : ℝ)) := by rw [← Real.rpow_add hu]; norm_num
    rw [e1]
    exact mul_le_mul_of_nonneg_right h1.le (by positivity)
  · have e1 : u ^ (-(6 / 5 : ℝ)) = u ^ (1 / 20 : ℝ) * u ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add hu]; norm_num
    rw [e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2.le (by positivity)
  · have hp : 0 < u ^ (2 / 3 : ℝ) := by positivity
    have e2 : u ^ (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) = u := by rw [← Real.rpow_add hu]; norm_num
    have e3 := mul_le_mul_of_nonneg_right h7.le hp.le
    refine le_trans (le_of_eq ?_) e3
    rw [add_mul, add_mul, Real.rpow_one, one_div, mul_assoc (4 * M0), e2]
    field_simp

/-- **From the strip to a form on the grid.** -/
theorem lattice_low {𝒲 : Set (ℕ → ℝ)} (hlow : StripLow 𝒲) {c₁ c₂ b η : ℝ} (hc₁ : 0 < c₁) (hb : 0 < b) (hη : 0 < η) :
    ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W → 2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) →
      ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, Tendsto WR atTop (𝓝 W) → (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
      ∀ᶠ R : ℕ in atTop, ∃ V : Submodule ℂ (Fin (N R + 1) → Fin (N R + 1) → ℂ),
        stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) ≤ Module.finrank ℂ V ∧ (∀ w ∈ V, ∀ i j, w j i = -w i j) ∧
        ∀ w ∈ V, (R : ℝ) ^ 2 / 8 * pairGrad w + 2 * M0 * u * pairDist R w ≤ (b + η) * u ^ (2 / 3 : ℝ) * pairNormSq w := by
  obtain ⟨C, u₁, hC, hu₁, hlow⟩ := hlow
  have hev := (eventually_strip_errors (C := C) (c₂ := c₂) (b := b) hc₁ hη).and (Ioc_mem_nhdsGT hu₁)
  obtain ⟨u₀, hu₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp hev
  refine ⟨u₀, hu₀, fun u hu hule W hW1 hW2 WR hWc N hWR hN => ?_⟩
  obtain ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7⟩, -, hu1⟩ := hsub ⟨hu, hule⟩
  set ε : ℝ := u ^ (2 / 3 : ℝ) with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hu _
  have hδ : 0 < η / 16 * ε := by positivity
  filter_upwards [hlow u hu hu1 W (e1.trans hW1) (hW2.trans e2) WR hWc N ⟨hWR, hN⟩ (η / 16 * ε) hδ,
    wallDispersion_ge hδ (by linarith), eventually_gt_atTop 0] with R hR hdisp hR0
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hmu : mu = 8 := by norm_num [mu, kappa]
  obtain ⟨F, G, hcount, hanti, hF⟩ := hR (mu + b * ε) (by rw [hmu]; linarith)
  obtain ⟨p0, pN⟩ := wallLaplacian_params hR0
  have hpsd : (wallLaplacian R (N R)).PosSemidef := robinLaplacian_posSemidef (N R) p0 pN
  obtain ⟨J, hJ1, hJs, hJ⟩ := pairForm_cfc_ge hpsd (e := wallDispersion R) (a := 4 - η / 16 * ε) (t := (R : ℝ) ^ 2 / 32)
    (by positivity) hdisp
  have ht : (0 : ℝ) ≤ (R : ℝ) ^ 2 / 32 := by positivity
  have hJ0 := resolvent_nonneg p0 pN ht hJ1
  have hJr := resolvent_rowSum_le p0 pN ht hJ1
  have hJm := resolvent_moment_le p0 pN ht hJ1 hRr (by linarith [sq_nonneg (R : ℝ)])
  -- the bound for one vector
  have hM := M0_pos
  have hvec : ∀ ψ ∈ F, (R : ℝ) ^ 2 / 8 * pairGrad (pairSmooth J (G ψ)) + 2 * M0 * u * pairDist R (pairSmooth J (G ψ)) ≤
      (b + η / 2) * ε * (1 + (b + η / 2) * ε) * pairNormSq (pairSmooth J (G ψ)) ∧
      (pairNormSq (pairSmooth J (G ψ)) = 0 → 0 ≤ (R : ℝ) ^ 2 / 8 * pairGrad (pairSmooth J (G ψ)) +
        2 * M0 * u * pairDist R (pairSmooth J (G ψ)) → ∑ η, ‖ψ η‖ ^ 2 = 0) := by
    intro ψ hψ
    obtain ⟨h1, h2⟩ := hF ψ hψ
    have h3 := pairForm_robin_ge (N R) p0 pN (c := 8 * ((R : ℝ) ^ 2 / 32)) (by positivity) (pairSmooth J (G ψ))
    have h4 := pairDist_pairSmooth_le hR0 hJ0 hJs hJr hJm (G ψ)
    rw [hmu] at h2
    have herr : C * (u + u ^ 2 * (2 * W)) * Real.log u⁻¹ + 4 * M0 * u ≤ η / 4 * ε := by
      refine le_trans ?_ e7
      have hlog : 0 ≤ Real.log u⁻¹ := Real.log_nonneg ((one_le_inv₀ hu).mpr e0)
      have h5 : u ^ 2 * (2 * W) ≤ |c₂| * u ^ (4 / 5 : ℝ) := by
        have h6 : u ^ 2 * u ^ (-(6 / 5 : ℝ)) = u ^ (4 / 5 : ℝ) := by
          rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; norm_num
        calc u ^ 2 * (2 * W) ≤ u ^ 2 * (c₂ * u ^ (-(6 / 5 : ℝ))) := mul_le_mul_of_nonneg_left hW2 (by positivity)
          _ = c₂ * u ^ (4 / 5 : ℝ) := by rw [← h6]; ring
          _ ≤ |c₂| * u ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have h7 : C * (u + u ^ 2 * (2 * W)) ≤ |C| * (u + |c₂| * u ^ (4 / 5 : ℝ)) := by
        rw [abs_of_pos hC]
        exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      have h8 := mul_le_mul_of_nonneg_right h7 hlog
      linarith
    refine lattice_vector_bound (n := ∑ η, ‖ψ η‖ ^ 2) (m := pairNormSq (G ψ)) (z2 := pairNormSq (G ψ - pairSmooth J (G ψ)))
      (P := pairForm (wallEnergy R (N R)) (G ψ)) (Q := pairForm ((8 * ((R : ℝ) ^ 2 / 32)) • wallLaplacian R (N R)) (pairSmooth J (G ψ)))
      (Dg := pairDist R (G ψ)) (e := C * (u + u ^ 2 * (2 * W)) * Real.log u⁻¹) (δ := η / 16 * ε) (x := b * ε)
      (by positivity) e4 (by positivity) hδ.le ?_ (pairNormSq_nonneg _) h1 (pairNormSq_nonneg _) ?_ (hJ (G ψ)) ?_ h4
      (pairNormSq_le_split (by positivity) _ _)
    · nlinarith
    · linarith
    · refine le_trans (le_of_eq ?_) h3
      ring
  set T : ((Fin (N R) → Bool) → ℂ) →ₗ[ℂ] (Fin (N R + 1) → Fin (N R + 1) → ℂ) := pairSmooth J ∘ₗ G with hT
  refine ⟨LinearMap.range (T ∘ₗ F.subtype), ?_, ?_, ?_⟩
  · have hinj : Function.Injective (T ∘ₗ F.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨ψ, hψ⟩ h0
      have h1 : pairSmooth J (G ψ) = 0 := h0
      have h2 := (hvec ψ hψ).2 (by rw [h1]; simp [pairNormSq]) (by
        have := pairGrad_nonneg (pairSmooth J (G ψ))
        have := pairDist_nonneg R (pairSmooth J (G ψ))
        positivity)
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun η _ => sq_nonneg ‖ψ η‖).mp h2
      refine Subtype.ext (funext fun η => ?_)
      simpa using h3 η (mem_univ η)
    rw [LinearMap.finrank_range_of_inj hinj]
    exact hcount
  · rintro _ ⟨ψ, rfl⟩ i j
    exact pairSmooth_antisymm J (hanti ψ.1) i j
  · rintro _ ⟨ψ, rfl⟩
    refine (hvec ψ.1 ψ.2).1.trans (mul_le_mul_of_nonneg_right ?_ (pairNormSq_nonneg _))
    have h1 : (b + η / 2) ^ 2 * ε * ε ≤ η / 2 * ε := mul_le_mul_of_nonneg_right e5 hε0.le
    linarith

end IsingParticleCounting
