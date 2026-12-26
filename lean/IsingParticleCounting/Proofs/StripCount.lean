-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms
public import IsingParticleCounting.Proofs.PairCount
public import IsingParticleCounting.Proofs.Combine
public import IsingParticleCounting.Proofs.StripLattice
public import IsingParticleCounting.Proofs.StripSquare

@[expose] public section

/-!
# The number of low energies of the strip

From the lower bound `StripLow`: the number of energies of the strip at most `μ + b u^(2/3)` is at most
`2 W u^(1/3) (airySum b + ε)`, if the width `2 W` is comparable to `u^(-6/5)`, for small `u` and then large `R`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The levels of the pair with the kinetic coefficient `1/κ` and the potential `2 M₀` are the Airy levels. -/
theorem level_eq_airyLevel (j : ℕ) : level (1 / kappa) (2 * M0) j = airyLevel (j + 1) := by
  have hκ : 0 < kappa := by norm_num [kappa]
  have hM := M0_pos
  rw [level, airyLevel, Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow hκ.le, ← Real.rpow_neg hκ.le,
    ← Real.rpow_natCast (2 * M0) 2, ← Real.rpow_mul (by positivity)]
  norm_num
  ring

/-- The constant of the pair count is the constant of the Airy sum. -/
theorem pair_constant_eq (L b : ℝ) :
    2 * L / (Real.pi * Real.sqrt (1 / kappa)) * ∑' j : ℕ, Real.sqrt (max (b - level (1 / kappa) (2 * M0) j) 0) = L * airySum b := by
  have hκ : 0 < kappa := by norm_num [kappa]
  have hs : 0 < Real.sqrt kappa := Real.sqrt_pos.mpr hκ
  have hπ := Real.pi_pos
  simp only [level_eq_airyLevel]
  rw [airySum, one_div, Real.sqrt_inv]
  field_simp

/-- From the form on the grid to the form on the square. -/
theorem square_energy_le {N : ℕ} {R u h b η : ℝ} (hR : 0 < R) (hu : 0 < u) (hh : h = u ^ (1 / 3 : ℝ) / R) (hb : 0 < b) (hη : 0 < η)
    (hsmall : 4 * M0 * h + 8 * (b + 2 * η) * (b + η) * h ^ 2 ≤ η) (w : Fin (N + 1) → Fin (N + 1) → ℂ)
    (hw : R ^ 2 / 8 * pairGrad w + 2 * M0 * u * (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / R * ‖w i j‖ ^ 2) ≤ (b + η) * u ^ (2 / 3 : ℝ) * pairNormSq w) :
    ∫ p in Icc (0:ℝ) (((N : ℝ) + 1) * h) ×ˢ Icc (0:ℝ) (((N : ℝ) + 1) * h),
        (1 / kappa / 2 * (‖fderiv ℝ (pairInterp h N w) p (1, 0)‖ ^ 2 + ‖fderiv ℝ (pairInterp h N w) p (0, 1)‖ ^ 2) +
          2 * M0 * |p.2 - p.1| * ‖pairInterp h N w p‖ ^ 2) ≤
      (b + 2 * η) * ∫ p in Icc (0:ℝ) (((N : ℝ) + 1) * h) ×ˢ Icc (0:ℝ) (((N : ℝ) + 1) * h), ‖pairInterp h N w p‖ ^ 2 := by
  have hM := M0_pos
  set v : ℝ := u ^ (1 / 3 : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu _
  have hv2 : u ^ (2 / 3 : ℝ) = v ^ 2 := by rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hv3 : u = v ^ 3 := by rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hh0 : 0 < h := by rw [hh]; positivity
  have hhR : h * R = v := by rw [hh]; field_simp
  set S := pairGrad w with hS
  set W2 := pairNormSq w with hW2
  set D := ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / R * ‖w i j‖ ^ 2 with hD
  have hS0 : 0 ≤ S := pairGrad_nonneg w
  have hW0 : 0 ≤ W2 := pairNormSq_nonneg w
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h1 := pairInterp_energy_le hh0 (α := 1 / kappa) (β := 2 * M0) (by norm_num [kappa]) (by positivity) w
  have h2 := pairInterp_mass_ge hh0 w
  have h3 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * h + 2 * h) * ‖w i j‖ ^ 2 =
      v * D + 2 * h * W2 := by
    rw [hD, hW2, pairNormSq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hhR]
    field_simp
  rw [h3] at h1
  rw [hv2] at hw
  -- the bound on the grid in units of the square
  have h4 : S / 8 + 2 * M0 * h ^ 2 * (v * D) ≤ (b + η) * h ^ 2 * W2 := by
    have h5 : R ^ 2 * (S / 8 + 2 * M0 * h ^ 2 * (v * D)) ≤ R ^ 2 * ((b + η) * h ^ 2 * W2) := by
      have e1 : R ^ 2 * (S / 8 + 2 * M0 * h ^ 2 * (v * D)) = R ^ 2 / 8 * S + 2 * M0 * u * D := by
        have : R ^ 2 * (S / 8 + 2 * M0 * h ^ 2 * (v * D)) = R ^ 2 / 8 * S + 2 * M0 * ((h * R) ^ 2 * v) * D := by ring
        rw [this, hhR, hv3]; ring
      have e2 : R ^ 2 * ((b + η) * h ^ 2 * W2) = (b + η) * v ^ 2 * W2 := by rw [← hhR]; ring
      rw [e1, e2]
      exact hw
    exact le_of_mul_le_mul_left h5 (by positivity)
  have h6 : S ≤ 8 * (b + η) * h ^ 2 * W2 := by
    have : 0 ≤ 2 * M0 * h ^ 2 * (v * D) := by positivity
    linarith
  have hκ : 1 / kappa / 2 * S = S / 8 := by rw [kappa]; ring
  rw [hκ] at h1
  refine h1.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ b + 2 * η))
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (b + 2 * η) * h ^ 2)
  have h8 := mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ h ^ 2 * W2)
  linarith

/-- The dimension of a space of amplitudes on the grid with a small form. -/
theorem lattice_count {b η : ℝ} (hb : 0 < b) (hη : 0 < η) : ∃ C : ℝ, ∀ (N : ℕ) (R u h : ℝ), 0 < R → 0 < u →
    h = u ^ (1 / 3 : ℝ) / R → 4 * M0 * h + 8 * (b + 2 * η) * (b + η) * h ^ 2 ≤ η → 1 ≤ ((N : ℝ) + 1) * h →
    ∀ V : Submodule ℂ (Fin (N + 1) → Fin (N + 1) → ℂ), (∀ w ∈ V, ∀ i j, w j i = -w i j) →
    (∀ w ∈ V, R ^ 2 / 8 * pairGrad w + 2 * M0 * u * (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / R * ‖w i j‖ ^ 2) ≤ (b + η) * u ^ (2 / 3 : ℝ) * pairNormSq w) →
    (Module.finrank ℂ V : ℝ) ≤ ((N : ℝ) + 1) * h * airySum (b + 2 * η) + C := by
  have hM := M0_pos
  obtain ⟨C, hC⟩ := pair_count (1 / kappa) (2 * M0) (by norm_num [kappa]) (by positivity) (b + 2 * η)
  refine ⟨C, fun N R u h hR hu hh hsmall hL V hanti hV => ?_⟩
  have hh0 : 0 < h := by rw [hh]; positivity
  have hinj : Function.Injective (pairInterp h N) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact eq_zero_of_pairInterp hh0 fun p _ => by rw [hw]; rfl
  have h1 := hC (((N : ℝ) + 1) * h) hL (V.map (pairInterp h N)) inferInstance ?_ ?_ ?_ ?_
  · rw [pair_constant_eq, ← (Submodule.equivMapOfInjective _ hinj V).finrank_eq] at h1
    exact h1
  · rintro _ ⟨w, -, rfl⟩
    exact pairInterp_lipschitz w
  · rintro _ ⟨w, hw, rfl⟩ x y
    exact pairInterp_antisymm (hanti w hw) x y
  · rintro _ ⟨w, -, rfl⟩ h0
    rw [eq_zero_of_pairInterp hh0 h0, map_zero]
  · rintro _ ⟨w, hw, rfl⟩
    exact square_energy_le hR hu hh hb hη hsmall w (hV w hw)

theorem stripCount_le_of_le {u : ℝ} {R N : ℕ} {a a' : ℝ} (h : a ≤ a') : stripCount u R N a ≤ stripCount u R N a' :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.trans h⟩

theorem airyLevel_pos (j : ℕ) : 0 < airyLevel (j + 1) := by
  have hM := M0_pos
  have hκ : 0 < kappa := by norm_num [kappa]
  have h1 := airyZero_pos (j := j + 1) (by omega)
  unfold airyLevel
  positivity

theorem airyLevel_one_le (j : ℕ) : airyLevel 1 ≤ airyLevel (j + 1) := by
  have hM := M0_pos
  have hκ : 0 < kappa := by norm_num [kappa]
  have h1 : airyZero 1 ≤ airyZero (j + 1) := airyZero_strictMono.monotone (by omega)
  unfold airyLevel
  gcongr

/-- The Airy sum vanishes up to the first level. -/
theorem airySum_eq_zero {b : ℝ} (hb : b ≤ airyLevel 1) : airySum b = 0 := by
  have h1 : ∀ j : ℕ, Real.sqrt (max (b - airyLevel (j + 1)) 0) = 0 := fun j => by
    rw [max_eq_right (by linarith [airyLevel_one_le j]), Real.sqrt_zero]
  rw [airySum]
  simp [h1]

/-- The count for positive `b`. -/
theorem strip_count_of_low_pos {𝒲 : Set (ℕ → ℝ)} (hlow : StripLow 𝒲) {c₁ c₂ b ε : ℝ} (hc₁ : 0 < c₁) (hb : 0 < b) (hε : 0 < ε) :
    ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ,
    c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W → 2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) → ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, Tendsto WR atTop (𝓝 W) →
    (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
    ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) : ℝ) ≤ 2 * W * u ^ (1 / 3 : ℝ) * (airySum b + ε) := by
  -- the margin in the energy
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, airySum (b + 2 * η) < airySum b + ε / 2 := by
    have hcont := (airySum_continuous tendsto_airyZero_atTop).tendsto b
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds
      (show airySum b < airySum b + ε / 2 by linarith)))
    refine ⟨δ / 4, by positivity, hball ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨u₁, hu₁, hlat⟩ := lattice_low hlow (c₂ := c₂) hc₁ hb hη
  obtain ⟨C, hC⟩ := lattice_count hb hη
  -- the scaled width is large
  have hD : Tendsto (fun u : ℝ => c₁ * u ^ (-(13 / 15 : ℝ))) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).const_mul_atTop hc₁
  have hev := (hD.eventually_gt_atTop (max 1 (2 * |C| / ε))).and (Ioc_mem_nhdsGT hu₁)
  obtain ⟨u₀, hu₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp hev
  refine ⟨u₀, hu₀, fun u hu hule W hW1 hW2 WR hWc N hWR hN => ?_⟩
  obtain ⟨hbig, -, hu1⟩ := hsub ⟨hu, hule⟩
  set v : ℝ := u ^ (1 / 3 : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu _
  have hDv : c₁ * u ^ (-(13 / 15 : ℝ)) ≤ 2 * W * v := by
    have e1 : u ^ (-(13 / 15 : ℝ)) = u ^ (-(6 / 5 : ℝ)) * v := by rw [hv, ← Real.rpow_add hu]; norm_num
    rw [e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW1 hv0.le
  have hD1 : 1 < 2 * W * v := ((le_max_left _ _).trans_lt hbig).trans_le hDv
  have hDC : C < 2 * W * v * (ε / 2) := by
    have h1 := ((le_max_right _ _).trans_lt hbig).trans_le hDv
    rw [div_lt_iff₀ hε] at h1
    linarith [le_abs_self C]
  -- the grid
  have hinv : Tendsto (fun R : ℕ => ((R : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hh : Tendsto (fun R : ℕ => v / (R : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul v
  have hL : Tendsto (fun R : ℕ => ((N R : ℝ) + 1) * (v / R)) atTop (𝓝 (2 * W * v)) := by
    have h1 : Tendsto (fun R : ℕ => (N R : ℝ) / R) atTop (𝓝 (2 * W)) := by
      have h2 : Tendsto (fun R : ℕ => (N R : ℝ) / R - 2 * WR R) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hinv
        filter_upwards [hN, eventually_gt_atTop 0] with R h3 hR0
        have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
        have h4 : (N R : ℝ) / R - 2 * WR R = ((N R : ℝ) - 2 * WR R * R) / R := by field_simp
        rw [h4, Real.norm_eq_abs, abs_div, abs_of_pos hRr, ← one_div]
        exact div_le_div_of_nonneg_right h3 hRr.le
      have h5 := h2.add (hWR.const_mul 2)
      rw [zero_add] at h5
      exact h5.congr fun R => by ring
    have h6 := (h1.add hinv).mul_const v
    rw [add_zero] at h6
    exact h6.congr fun R => by ring
  have hsm : Tendsto (fun R : ℕ => 4 * M0 * (v / R) + 8 * (b + 2 * η) * (b + η) * (v / R) ^ 2) atTop
      (𝓝 (4 * M0 * 0 + 8 * (b + 2 * η) * (b + η) * 0 ^ 2)) := (hh.const_mul _).add ((hh.pow 2).const_mul _)
  have hfin : Tendsto (fun R : ℕ => ((N R : ℝ) + 1) * (v / R) * airySum (b + 2 * η) + C) atTop
      (𝓝 (2 * W * v * airySum (b + 2 * η) + C)) := (hL.mul_const _).add_const _
  have hlt : 2 * W * v * airySum (b + 2 * η) + C < 2 * W * v * (airySum b + ε) := by
    have h1 := mul_lt_mul_of_pos_left hηb (by linarith : 0 < 2 * W * v)
    linarith
  filter_upwards [hlat u hu hu1 W hW1 hW2 WR hWc N hWR hN, hL.eventually (lt_mem_nhds hD1),
    hsm.eventually (gt_mem_nhds (show 4 * M0 * 0 + 8 * (b + 2 * η) * (b + η) * 0 ^ 2 < η by simpa using hη)),
    hfin.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with R h1 h2 h3 h4 hR0
  obtain ⟨V, hcount, hanti, hV⟩ := h1
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have h5 := hC (N R) R u (v / R) hRr hu rfl h3.le h2.le V hanti hV
  have h6 : (stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) : ℝ) ≤ Module.finrank ℂ V := by exact_mod_cast hcount
  linarith

/-- **The low energies of the strip**, the first half of `StripCountStatement`, from the lower bound `StripLow`. -/
theorem strip_count_of_low {𝒲 : Set (ℕ → ℝ)} (hlow : StripLow 𝒲) : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ → ∀ b : ℝ, ∀ ε > 0, ∃ u₀ > 0,
    ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ,
    c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W → 2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) → ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, Tendsto WR atTop (𝓝 W) →
    (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
    ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) : ℝ) ≤ 2 * W * u ^ (1 / 3 : ℝ) * (airySum b + ε) := by
  intro c₁ c₂ hc₁ _ b ε hε
  by_cases hb : 0 < b
  · exact strip_count_of_low_pos hlow hc₁ hb hε
  · -- below the first level the bound at half of the first level is enough
    have h1 : 0 < airyLevel 1 := airyLevel_pos 0
    obtain ⟨u₀, hu₀, h2⟩ := strip_count_of_low_pos hlow (c₂ := c₂) hc₁ (half_pos h1) hε
    refine ⟨u₀, hu₀, fun u hu hule W hW1 hW2 WR hWc N hWR hN => ?_⟩
    filter_upwards [h2 u hu hule W hW1 hW2 WR hWc N hWR hN] with R hR
    have h3 : b * u ^ (2 / 3 : ℝ) ≤ airyLevel 1 / 2 * u ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h4 : (stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) : ℝ) ≤ stripCount u R (N R) (mu + airyLevel 1 / 2 * u ^ (2 / 3 : ℝ)) := by
      exact_mod_cast stripCount_le_of_le (by linarith)
    rw [airySum_eq_zero (by linarith)] at hR ⊢
    exact h4.trans hR

end IsingParticleCounting
