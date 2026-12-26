-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.LocalMix

@[expose] public section

/-!
# The starting bounds for the mixing estimates: the statements
-/

namespace IsingParticleCounting

open Filter

/-- Bounded cross ratios at all scales, uniformly in the field: the constant does not depend on `u` and `R`. -/
def UniformLocalBound (C₀ : ℝ) : Prop := ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ R : ℕ in atTop, LocalBound C₀ R (law u R)

/-- The row gap `7`, and the ratio for two unit patches with the rate `7`. -/
def GapStart (C₁ : ℝ) : Prop := ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ R : ℕ in atTop, RowGap u R ∧
  ∀ s : ℝ, 1 ≤ s → TwoPatchRatio R (law u R) s (C₁ * Real.exp (-7 * s))

/-- The ratio for one unit patch and any distant set, with a rate proportional to the field. -/
def PatchStart (C₁ c₁ : ℝ) : Prop := ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ R : ℕ in atTop,
  ∀ s : ℝ, 1 ≤ s → PatchRatio R (law u R) s (C₁ * Real.exp (-c₁ * u * s))

end IsingParticleCounting
