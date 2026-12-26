-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripReduction
public import IsingParticleCounting.Proofs.StripCount

@[expose] public section

/-!
# Theorem 4.1 from the cited estimates for the strip
-/

namespace IsingParticleCounting

/-- **Theorem 4.1** for the class `𝒲` of sequences of half-widths for which the cited estimates hold. -/
theorem stripCountStatement_of {𝒲 : Set (ℕ → ℝ)} (hP : PartPInputs 𝒲) : StripCountStatement 𝒲 := fun c₁ c₂ hc₁ hc₂ => by
  refine ⟨strip_count_of_low (stripLow_of hP) c₁ c₂ hc₁ hc₂, ?_⟩
  obtain ⟨C, u₀, hu₀, h⟩ := strip_count_coarse' (stripDom_of hP.vacuum) c₁ c₂ hc₁ hc₂
  exact ⟨C, u₀, hu₀, fun u hu hu' W hW1 hW2 WR _ N hWR hN => h u hu hu' W hW1 hW2 WR N hWR hN⟩

end IsingParticleCounting
