-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Start
public import IsingParticleCounting.Proofs.Separator
public import IsingParticleCounting.Proofs.Pins
public import IsingParticleCounting.Proofs.RowEstimates

@[expose] public section

/-!
# The uniform estimates on a row from three starting bounds

The three starting bounds are: cross ratios that are bounded at all scales, uniformly in the field; the row gap with the ratio for two
patches; the ratio for one patch and any distant set, with a rate proportional to the field.
-/

namespace IsingParticleCounting

open MeasureTheory Filter

theorem LocalBound.mono {C₀ C₀' : ℝ} {R : ℕ} {μ : Measure Config} (h : LocalBound C₀ R μ) (hC : C₀ ≤ C₀') : LocalBound C₀' R μ :=
  fun r x N U V n h1 h2 h3 h4 => (h r x N U V n h1 h2 h3 h4).trans hC

theorem TwoPatchRatio.mono {R : ℕ} {μ : Measure Config} {s y y' : ℝ} (h : TwoPatchRatio R μ s y) (hy : y ≤ y') :
    TwoPatchRatio R μ s y' :=
  fun U V h1 h2 h3 b c => (h U V h1 h2 h3 b c).trans (mul_le_mul_of_nonneg_right hy (mul_nonneg measureReal_nonneg measureReal_nonneg))

/-- The uniform estimates (Theorem 2.1) from the starting bounds, and the estimate for exceptional pins on one or two rows. -/
theorem mixing_of_start (C₀ C₁ C₁' c₁ : ℝ) (hc₁ : 0 < c₁) (h0 : UniformLocalBound C₀) (h1 : GapStart C₁) (h2 : PatchStart C₁' c₁) :
    MixingStatement ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → RowPins u := by
  set K₀ := max C₀ 1 with hK₀
  set K₁ := max (max C₁ C₁') 1 with hK₁
  have hK₀' : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK₁' : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hC₁ : C₁ ≤ K₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁' : C₁' ≤ K₁ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Cr, cr, Rr, hCr, hcr, hratio⟩ := ratioMixing_of_start K₀ K₁ c₁ hK₀' hK₁' hc₁
  obtain ⟨A, hA60, hpatch⟩ := patchRatio_of_start K₀ K₁ c₁ hK₁' hc₁
  obtain ⟨Cp, cp, δ, Rp, hCp, hcp, hδ, hδ', hδc, hpin⟩ :=
    exists_pin_event K₀ (20 * K₁) 1 A hK₀' (by positivity) one_pos (by linarith)
  obtain ⟨C, c, hC, hc, hrow⟩ := rowEstimates_of_pins Cr cr Cp cp δ hCr hcr hCp hcp hδ hδ' hδc
  have hpins : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ R : ℕ in atTop, RatioMixing Cr cr u R ∧ PinEvents Cp cp δ u R (law u R) := by
    intro u hu hu1
    filter_upwards [h0 u hu hu1, h1 u hu hu1, h2 u hu hu1, eventually_ge_atTop Rr, eventually_ge_atTop Rp,
      eventually_ge_atTop 1] with R e0 e1 e2 g2 g3 g4
    have hF := law_fkg hu.le R
    have hM := law_markov hu.le R
    have hL := e0.mono (le_max_left C₀ 1)
    have hT : ∀ s : ℝ, 1 ≤ s → TwoPatchRatio R (law u R) s (K₁ * Real.exp (-7 * s)) := fun s hs =>
      (e1.2 s hs).mono (mul_le_mul_of_nonneg_right hC₁ (Real.exp_pos _).le)
    have hP : ∀ s : ℝ, 1 ≤ s → PatchRatio R (law u R) s (K₁ * Real.exp (-c₁ * u * s)) := fun s hs =>
      (e2 s hs).mono (mul_le_mul_of_nonneg_right hC₁' (Real.exp_pos _).le)
    refine ⟨(ratioMixing_iff _ _ _ _).2 (hratio u hu hu1 R g2 _ hF hM hL hT hP), ?_⟩
    intro p U N t₁ t₂ D hU hN hD
    refine hpin u hu hu1 R g3 _ hF hM hL (fun s hs => ?_) p U N t₁ t₂ D hU hN hD
    have := hpatch u hu hu1 R g4 _ hF hM hL hT hP s hs
    simpa only [neg_mul, one_mul] using this
  refine ⟨⟨C, c, hC, hc, fun u hu hu1 => ?_⟩, fun u hu hu1 => ⟨Cp, cp, δ, hCp, hcp, (hpins u hu hu1).mono fun R hR => hR.2⟩⟩
  obtain ⟨R₁, hR₁⟩ := hrow u hu hu1
  filter_upwards [h1 u hu hu1, hpins u hu hu1, eventually_ge_atTop R₁] with R e1 e2 g1
  exact hR₁ R g1 e1.1 e2.1 e2.2

end IsingParticleCounting
