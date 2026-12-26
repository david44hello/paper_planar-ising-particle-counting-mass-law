-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# The strip with plus spins at both sides, and the statement of Theorem 4.1

A row of the strip has `N` active sites. `stripCount` counts the energies of the transfer matrix above the vacuum.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology

/-- `β ∑ σ_j σ_{j+1} + h ∑ σ_j` for a row of `N` spins between two plus spins. -/
noncomputable def stripRowEnergy (N : ℕ) (β h : ℝ) (η : Fin N → Bool) : ℝ :=
  β * ∑ j ∈ Finset.range (N + 1), LatticeGibbs.spin (if h : j - 1 < N ∧ 1 ≤ j then η ⟨j - 1, h.1⟩ else true) *
    LatticeGibbs.spin (if h : j < N then η ⟨j, h⟩ else true) + h * ∑ j, LatticeGibbs.spin (η j)

/-- The symmetric transfer matrix of the strip: half of the energy of each row, and the bonds between the two rows. -/
noncomputable def stripMatrix (N : ℕ) (β h : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  Matrix.of fun η ζ => Real.exp (stripRowEnergy N β h η / 2 + β * ∑ j, LatticeGibbs.spin (η j) * LatticeGibbs.spin (ζ j) +
    stripRowEnergy N β h ζ / 2)

theorem stripMatrix_isHermitian (N : ℕ) (β h : ℝ) : (stripMatrix N β h).IsHermitian := by
  ext η ζ
  simp only [stripMatrix, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => mul_comm (LatticeGibbs.spin (ζ j)) (LatticeGibbs.spin (η j))]
  ring

/-- The eigenvalues `τ_0 ≥ τ_1 ≥ …` of the transfer matrix at the scale `R` and the field `u`. -/
noncomputable def stripEigenvalue (u : ℝ) (R N : ℕ) (i : Fin (Fintype.card (Fin N → Bool))) : ℝ :=
  (stripMatrix_isHermitian N (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))).eigenvalues₀ i

/-- The energies `E_i = -R log (τ_i / τ_0)`. -/
noncomputable def stripEnergy (u : ℝ) (R N : ℕ) (i : Fin (Fintype.card (Fin N → Bool))) : ℝ :=
  -R * Real.log (stripEigenvalue u R N i / stripEigenvalue u R N ⟨0, Fintype.card_pos⟩)

/-- The number of energies `E_i ≤ a`, `i ≥ 1`, with multiplicity. The vacuum `i = 0` is omitted. -/
noncomputable def stripCount (u : ℝ) (R N : ℕ) (a : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Fintype.card (Fin N → Bool)) => 0 < i.val ∧ stripEnergy u R N i ≤ a).card

/-- The sharp constant times the sum over the Airy levels: `(2 √κ / π) ∑_j √(b - λ_j)₊`. -/
noncomputable def airySum (b : ℝ) : ℝ :=
  2 * Real.sqrt kappa / Real.pi * ∑' j : ℕ, Real.sqrt (max (b - airyLevel (j + 1)) 0)

/-- **Theorem 4.1.** The low energies of a strip whose width `2W` is comparable to `u^(-6/5)`, for every sequence of half-widths
`W_R → W` in the class `𝒲` and every choice of the numbers `N_R` of active sites with `|N_R - 2 W_R R| ≤ 1`. The bounds are uniform in
`W`. The paper prints it for all sequences, `𝒲 = Set.univ`. `theorem_4_1` is the case of constant half-widths, `𝒲 = constWidths`. -/
def StripCountStatement (𝒲 : Set (ℕ → ℝ)) : Prop :=
  ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ →
    (∀ b : ℝ, ∀ ε > 0, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W →
      2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) → ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, Tendsto WR atTop (𝓝 W) →
      (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
      ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) (mu + b * u ^ (2 / 3 : ℝ)) : ℝ) ≤ 2 * W * u ^ (1 / 3 : ℝ) * (airySum b + ε)) ∧
    ∃ C : ℝ, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W →
      2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) → ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, Tendsto WR atTop (𝓝 W) →
      (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
      ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) 9 : ℝ) ≤ C * (2 * W) ^ 2

end IsingParticleCounting
