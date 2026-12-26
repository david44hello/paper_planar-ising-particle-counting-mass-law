-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Strip
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# The heat trace and the coarse count of the strip: the statements

The strip has `L R` active sites, `L` an integer, and `L` lies between `u^(-9/8)` and `4 u^(-5/4)`.
-/

namespace IsingParticleCounting

open Filter

/-- The heat trace of the strip is bounded at times of the order of the logarithm of the width. -/
def StripHeat : Prop :=
  ∃ C K u₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ L : ℕ, u ^ (-(9 / 8 : ℝ)) ≤ L → (L : ℝ) ≤ 4 * u ^ (-(5 / 4 : ℝ)) →
    ∀ s : ℝ, K * Real.log (2 + L) ≤ s → s ≤ u ^ (-(1 / 4 : ℝ)) →
      ∀ᶠ R : ℕ in atTop, ∑ i, Real.exp (-s * stripEnergy u R (L * R) i) ≤ C

/-- The coarse count of the strip through the energy `9`. -/
def StripCoarse : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ L : ℕ, u ^ (-(9 / 8 : ℝ)) ≤ L → (L : ℝ) ≤ 4 * u ^ (-(5 / 4 : ℝ)) →
    ∀ᶠ R : ℕ in atTop, (stripCount u R (L * R) 9 : ℝ) ≤ C * L ^ 2

end IsingParticleCounting
