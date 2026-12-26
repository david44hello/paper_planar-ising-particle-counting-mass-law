-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# The strip in a weak field: objects that only the proofs use
-/

namespace IsingParticleCounting

open Matrix

namespace PartP

/-- `A = exp (u V_L / (2R))`. -/
noncomputable def fieldFactor (u : ℝ) (R N : ℕ) : Op N :=
  Matrix.diagonal fun η => (Real.exp (u / (2 * R) * fieldSum R Finset.univ η) : ℂ)

/-- `T̂_u = B^(1/2) A² B^(1/2)`. -/
noncomputable def That (u : ℝ) (R N : ℕ) : Op N := sqrtB R N * (fieldFactor u R N * fieldFactor u R N) * sqrtB R N

/-- `P_ultra = Q_ultra + P_{≥4}`. -/
noncomputable def Pultra (R N : ℕ) : Op N := Qultra R N + sector4 R N

/-- `X = χ₁(H₀) P₂`. -/
noncomputable def opX (χ₁ : ℝ → ℝ) (R N : ℕ) : Op N := cfc χ₁ (H0 R N) * sector2 R N

/-- `Y = χ₂(H₀) P₂ + P_{≥4}`. -/
noncomputable def opY (χ₂ : ℝ → ℝ) (R N : ℕ) : Op N := cfc χ₂ (H0 R N) * sector2 R N + sector4 R N

/-- `η_R(H₀)`, `η_R(E) = e^(-E/(2R)) χ₁(E) / (1 + χ₂(E))`. -/
noncomputable def opEta (χ₁ χ₂ : ℝ → ℝ) (R N : ℕ) : Op N :=
  cfc (fun E : ℝ => Real.exp (-E / (2 * R)) * χ₁ E / (1 + χ₂ E)) (H0 R N)

end PartP

end IsingParticleCounting
