-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Strip
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.External.Strip.StripFreeFermion
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

@[expose] public section

/-!
# The strip: two intermediate statements

`StripDom`: the energies of the strip in a weak field are at least `19/20` of the energies without a field, up to a small error.
`StripLow`: a quadratic form in the positions of two walls bounds the low energies of the strip from below, and the dimension is kept.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology

/-- The discrete Laplacian of one wall on the positions `0, …, N`, with the Robin conditions of the strip at the scale `R`. -/
noncomputable def wallLaplacian (R N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Proofs.robinLaplacian N (1 - (Real.cosh (2 * betaR R) + 1) * (Real.cosh (2 * betaStar (betaR R)) - 1))
    (1 - (Real.cosh (2 * betaR R) - 1) * (Real.cosh (2 * betaStar (betaR R)) - 1))

/-- The energy of one wall as a function of the eigenvalue of the Laplacian: `R arccosh (cosh (κ_R / R) + λ)`. -/
noncomputable def wallDispersion (R : ℕ) (lam : ℝ) : ℝ := R * Proofs.invCosh (Real.cosh (kappaR R / R) + lam)

/-- The energy operator of one wall. -/
noncomputable def wallEnergy (R N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := cfc (wallDispersion R) (wallLaplacian R N)

/-- The form of a one-wall operator `M`, acting on both walls of the amplitude `g`. -/
noncomputable def pairForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) : ℝ :=
  (∑ j, ∑ i, ∑ i', star (g i j) * (M i i' : ℂ) * g i' j).re + (∑ i, ∑ j, ∑ j', star (g i j) * (M j j' : ℂ) * g i j').re

/-- `∑ ‖g‖²`. -/
noncomputable def pairNormSq {n : ℕ} (g : Fin n → Fin n → ℂ) : ℝ := ∑ i, ∑ j, ‖g i j‖ ^ 2

/-- Domination by the energies without a field, uniformly in the width. -/
def StripDom : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, u ^ (-(9 / 8 : ℝ)) ≤ 2 * W → 2 * W ≤ 4 * u ^ (-(5 / 4 : ℝ)) →
    ∀ (WR : ℕ → ℝ) (N : ℕ → ℕ), StripWidths W WR N → ∀ᶠ R : ℕ in atTop, ∀ i,
      19 / 20 * stripEnergy 0 R (N R) i - C * (u + u ^ 2 * (2 * W)) ≤ stripEnergy u R (N R) i

/-- The lower bound by a form in the positions of two walls: the eigenvectors with energies at most `a ≤ 1.04 μ` give a space `F` of at
least the dimension of the count, and a linear map `G` from `F` to antisymmetric amplitudes of two walls. The part of `‖ψ‖²` that `G`
loses enters the lower bound with the factor `1.05 μ`. The error is `C (u + u² 2W) log (1/u)` plus an error `δ` that vanishes for `R → ∞`. -/
def StripLow (𝒲 : Set (ℕ → ℝ)) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, u ^ (-(9 / 8 : ℝ)) ≤ 2 * W → 2 * W ≤ 4 * u ^ (-(5 / 4 : ℝ)) →
    ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, StripWidths W WR N → ∀ δ > 0, ∀ᶠ R : ℕ in atTop, ∀ a : ℝ, a ≤ 1.04 * mu →
      ∃ (F : Submodule ℂ ((Fin (N R) → Bool) → ℂ)) (G : ((Fin (N R) → Bool) → ℂ) →ₗ[ℂ] (Fin (N R + 1) → Fin (N R + 1) → ℂ)),
        stripCount u R (N R) a ≤ Module.finrank ℂ F ∧ (∀ ψ i j, G ψ j i = -G ψ i j) ∧
        ∀ ψ ∈ F, pairNormSq (G ψ) ≤ ∑ η, ‖ψ η‖ ^ 2 ∧
          1.05 * mu * (∑ η, ‖ψ η‖ ^ 2 - pairNormSq (G ψ)) + pairForm (wallEnergy R (N R)) (G ψ) + 2 * M0 * u * pairDist R (G ψ) ≤
            (a + C * (u + u ^ 2 * (2 * W)) * Real.log u⁻¹ + δ) * ∑ η, ‖ψ η‖ ^ 2

end IsingParticleCounting
