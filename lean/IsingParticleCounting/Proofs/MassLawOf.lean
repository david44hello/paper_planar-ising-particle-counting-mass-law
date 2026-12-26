-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.AiryZeros
public import IsingParticleCounting.Proofs.Combine
public import IsingParticleCounting.Proofs.TraceIter

@[expose] public section

/-!
# The Airy mass law from the counting statements
-/

namespace IsingParticleCounting

open Filter Topology

/-- The mass law from the bound for the density of momentum states and the known upper bounds for the masses. -/
theorem airyMassLaw_of_densityBound {T : ∀ u : PosField, ScalingTheory u} (hN : WeakFieldMasses T) (hd : DensityBound T) :
    AiryMassLaw T := by
  refine ⟨fun j hj => ⟨hN.exists_nth j hj, ?_⟩, fun J => ?_, fun a b ha hb I h1 h2 => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact shift_tendsto hN tendsto_airyZero_atTop hd i
  · filter_upwards [eventually_simple hN airyZero_strictMono tendsto_airyZero_atTop hd J] with u hu j hj1 hj2
    exact hu.2 j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
  · exact eventually_count hN tendsto_airyZero_atTop hd ha hb h1 h2

/-- The mass law from the uniform estimates on a row, the lower bound for the local trace at each fixed field, the count of the strip
energies, and the comparison of the two counts. -/
theorem airyMassLaw_of (hmix : MixingStatement) {T : ∀ u : PosField, ScalingTheory u} (hN : WeakFieldMasses T)
    (hlow : ∀ u : PosField, (u : ℝ) ≤ 1 → TraceLower (T u)) (hstrip : StripCountStatement constWidths) (hcmp : CompareStatement) : AiryMassLaw T :=
  airyMassLaw_of_densityBound hN (densityBound_of tendsto_airyZero_atTop (trace_of hmix T hlow) hstrip hcmp)

end IsingParticleCounting
