-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Strip
public import IsingParticleCounting.Defs.Rows
public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# The localized trace, and the statements of Propositions 3.4 and 5.1
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology

/-- The sites of the interval `[a, b)` of a row, `a, b` integers in units of `R` lattice steps. -/
def seg (R : ℕ) (a b : ℤ) : Finset ℤ := Finset.Ico (a * R) (b * R)

/-- The localized trace `F_R(L, a) = Tr(E_I P_R(a) E_I)`, `I = [0, L)`. -/
noncomputable def localTrace (u : ℝ) (R : ℕ) (L : ℕ) (a : ℝ) : ℝ := hsSq u R (lowProj u R a) (seg R 0 L)

section Density
variable {u : ℝ} (T : ScalingTheory u)

/-- The density of momentum states per unit length below the energy `a ≤ 2μ`: `π⁻¹ ∑_{m_j < a} (a² - m_j²)^(1/2)`, for finitely many particles below
`2μ`. Theorem 1.1(i) of doi:10.5281/zenodo.25630120 gives this finiteness. Lean's convention without it: a mass with unbounded multiplicity contributes
zero, and if infinitely many masses below `a` have nonzero summands, the finite sum returns zero. -/
noncomputable def ScalingTheory.density (a : ℝ) : ℝ :=
  Real.pi⁻¹ * ∑ᶠ m ∈ T.masses ∩ Set.Iio a, (T.mult m : ℝ) * Real.sqrt (a ^ 2 - m ^ 2)

end Density

/-- The length `L₀ = ⌈u^(-6/5)⌉`. -/
noncomputable def L0 (u : ℝ) : ℕ := ⌈u ^ (-(6 / 5 : ℝ))⌉₊

/-- The padding `D₀ = ⌈u^(-11/10)⌉`. -/
noncomputable def D0 (u : ℝ) : ℕ := ⌈u ^ (-(11 / 10 : ℝ))⌉₊

/-- **Proposition 5.1.** The localized trace on `[0, L₀)` at the energy `μ + b u^(2/3)` is at most one plus the number of the energies up to
`μ + (b + η) u^(2/3)`, without the vacuum, of the strip whose active sites are `[-D₀, L₀ + D₀)`, plus any `ε > 0`, for small `u` and large `R`. -/
def CompareStatement : Prop :=
  ∀ b η : ℝ, 0 < b → 0 < η → ∀ ε > 0, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    localTrace u R (L0 u) (mu + b * u ^ (2 / 3 : ℝ)) ≤
      1 + stripCount u R ((L0 u + 2 * D0 u) * R) (mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ)) + ε

/-- **Proposition 3.4.** The density of momentum states below `a` is at most the localized trace per unit length at `L₀`, up to
an error in the numerator and a loss in the denominator, uniformly for `0 < a ≤ 9`: the statement for one theory at each small field. The upper limit of the traces enters through its upper bounds. -/
def TraceStatement (T : ∀ u : PosField, ScalingTheory u) : Prop :=
  ∃ C c u₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < u₀ ∧ ∀ u : PosField, (u : ℝ) ≤ u₀ → ∀ a : ℝ, 0 < a → a ≤ 9 → ∀ B : ℝ,
    (∀ᶠ R : ℕ in atTop, localTrace u R (L0 u) a ≤ B) →
    0 < (L0 u : ℝ) - C * (u : ℝ) ^ (-(21 / 20 : ℝ)) ∧
    (T u).density a ≤ (B + C * Real.exp (-c * (u : ℝ) ^ (-(21 / 20 : ℝ)))) / (L0 u - C * (u : ℝ) ^ (-(21 / 20 : ℝ)))

end IsingParticleCounting
