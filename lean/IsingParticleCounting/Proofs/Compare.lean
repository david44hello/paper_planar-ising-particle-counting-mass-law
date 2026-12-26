-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.StripHeat
public import IsingParticleCounting.Proofs.CompareNumbers
public import IsingParticleCounting.Proofs.CompareScale

@[expose] public section

/-!
# From the interval to the strip

The localized trace on the interval `[0, L₀)` below the energy `a` is at most the number of the energies of the strip below a slightly larger
energy, up to an error that tends to zero with the field.
-/

namespace IsingParticleCounting

open Filter Topology

/-- **Proposition 5.1**, from the uniform estimates on a row, the heat trace of the strip and the coarse count of its energies. -/
theorem compare_of (hmix : MixingStatement) (hheat : StripHeat) (hcoarse : StripCoarse) : CompareStatement := by
  obtain ⟨C, c, hC, hc, hrow⟩ := hmix
  obtain ⟨Ch, K, u₁, hCh, hK, hu₁, hheat⟩ := hheat
  obtain ⟨Cc, u₂, hCc, hu₂, hcoarse⟩ := hcoarse
  intro b η hb hη ε hε
  obtain ⟨u₃, hu₃, hnum⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_numbers hC hc hCh hK hCc (b := b) hη hε)
  refine ⟨min (min u₁ u₂) (min u₃ 1), lt_min (lt_min hu₁ hu₂) (lt_min hu₃ one_pos), fun u hu hule => ?_⟩
  have h1 : u ≤ u₁ := hule.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : u ≤ u₂ := hule.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : u ≤ u₃ := hule.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : u ≤ 1 := hule.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨T, hT1, hD, hT, hhalf, ha9, hLlow, hLup, hs1, hs2, herr⟩ := hnum ⟨hu, h3⟩
  have hL1 : 1 ≤ L0 u := Nat.one_le_ceil_iff.2 (by positivity)
  refine eventually_atTop.1 ?_
  filter_upwards [hrow u hu h4, hheat u hu h1 (L0 u + 2 * D0 u) hLlow hLup _ le_rfl hs1, hcoarse u hu h2 (L0 u + 2 * D0 u) hLlow hLup,
    eventually_ge_atTop 1] with R hest hheatR hcountR hR
  have ha0 : 0 ≤ mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ) := by
    have : (0 : ℝ) ≤ mu := by norm_num [mu, kappa]
    positivity
  have hmain := localTrace_le_strip hu.le hR hL1 hT1 hC.le hest hD hT hhalf (mu + b * u ^ (2 / 3 : ℝ)) ha0 hs2
  refine hmain.trans (add_le_add_right (le_trans ?_ herr) _)
  have hcount : (stripCount u R ((L0 u + 2 * D0 u) * R) (mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ)) : ℝ) ≤
      Cc * ((L0 u + 2 * D0 u : ℕ) : ℝ) ^ 2 := le_trans (by exact_mod_cast stripCount_mono u R _ ha9) hcountR
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hheatR (Real.exp_pos _).le) ?_) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsingParticleCounting
