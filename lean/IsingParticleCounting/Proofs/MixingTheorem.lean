-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PatchStart
public import IsingParticleCounting.Proofs.GapStart
public import IsingParticleCounting.Proofs.MixingOf

@[expose] public section

/-!
# Theorem 2.1 from the cited bounds in finite sets
-/

namespace IsingParticleCounting

open Filter

/-- Bounded cross ratios at all scales, uniformly in the field: from Proposition 7.4 (i) of the cited paper. -/
theorem uniformLocalBound_of (hF : PartFourInputs) : ∃ C₀ : ℝ, 0 < C₀ ∧ UniformLocalBound C₀ := by
  obtain ⟨C₀, K₁, H, Cm, κ, N, R₀, hC₀, hH, hall⟩ := exists_cellTest hF
  refine ⟨C₀, hC₀, fun u hu _ => (eventually_ge_atTop R₀).mono fun R hR => ?_⟩
  obtain ⟨hR1, _, _, _, _, hT⟩ := hall R hR
  exact localBound_of_cross hT.cross hR1 hu.le

/-- Theorem 2.1, and the estimate for exceptional pins in its proof. -/
theorem mixing_and_pins_of (hF : PartFourInputs) : MixingStatement ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → RowPins u := by
  obtain ⟨C₀, hC₀, h0⟩ := uniformLocalBound_of hF
  obtain ⟨C₁, hC₁, h1⟩ := gapStart_of C₀ h0
  obtain ⟨-, C, c, hC, hc, h2⟩ := patchStart_of hF C₁ h1
  exact mixing_of_start C₀ C₁ C c hc h0 h1 h2

/-- **Theorem 2.1**: the row gap, the ratio mixing, the kernel with its tail, and the product of the two end projections, with
constants that do not depend on the field `0 < u ≤ 1`. -/
theorem mixingStatement_of (hF : PartFourInputs) : MixingStatement := (mixing_and_pins_of hF).1

/-- For most values of fixed spins on one or two rows the spins in a bounded set are nearly independent of far spins. -/
theorem rowPins_of (hF : PartFourInputs) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : RowPins u := (mixing_and_pins_of hF).2 u hu hu1

end IsingParticleCounting
