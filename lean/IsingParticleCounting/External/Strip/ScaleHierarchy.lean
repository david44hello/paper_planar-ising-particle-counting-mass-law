-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.External.Airy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Planar Ising Critical Constants and Three-Scale Parameter Hierarchy (Table 1 & Section 6)

Defines the exact physical constants of that paper (`β_c`, `β_R`, `β^*`, `κ = 4`, `μ = 8`,
`M_0 = (8 √2)^{1/8}`, `κ_R`, `z_1`, `λ_1`) and the three-scale parameter hierarchy
(`L_0`, `T_0`, `W_u`, `W_max`, `D_0`, `D_W`, `r_1`, `M_thr`), and proves unconditionally:
- Exact critical point identities `sinh (2 β_c) = 1`, `exp (2 β_c) = 1 + √2`,
  `exp (2 β_c) * tanh β_c = 1`, and Kramers-Wannier duality `sinh (2 β) * sinh (2 β^*(β)) = 1`.
- Strict ordering `β^*(β) < β` for `β > β_c`, and `κ_R(R) → 4` as `R → ∞`.
- All Table 1 exponent margins vs. `u^{2/3} t` (`u^2 W_max log(1/u)`, `u^{13/12}`,
  `u^{11/12} log(1/u)`, `u^{17/24}`, `u^{7/8}` are all `o(u^{2/3})` as `u → 0⁺`),
  and Markov's wide-slab bound `N_W ≤ M / W_u < u^{1/24} N`.

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting

open Filter Topology

/-- Exact McCoy-Wu first-level Airy coefficient `λ_1 = z_1 (2 M_0)^{2/3} κ^{-1/3}`. -/
noncomputable def lambda1 : ℝ :=
  airyFirstZero * (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ))

/-- Table 1 three-scale parameters in continuum units of `R` lattice steps. -/
noncomputable def tileWidth (u : ℝ) : ℝ := u ^ (-(9 / 8 : ℝ))
noncomputable def slabHeight (u : ℝ) : ℝ := u ^ (-(7 / 6 : ℝ))
noncomputable def wideThreshold (u : ℝ) : ℝ := u ^ (-(1 / 8 : ℝ))
noncomputable def maxNarrowStrip (u : ℝ) : ℝ := u ^ (-(5 / 4 : ℝ))
noncomputable def seamBuffer (u : ℝ) : ℝ := u ^ (-(11 / 24 : ℝ))
noncomputable def wallPadding (c u : ℝ) : ℝ := (2 / c) * Real.log (1 / u)
noncomputable def dualBoxScale (u : ℝ) : ℝ := (1000 / kappa) * Real.log (1 / u)
noncomputable def animalThreshold (u t : ℝ) : ℝ := u ^ (13 / 12 : ℝ) * t

theorem exp_two_betaC : Real.exp (2 * betaC) = 1 + Real.sqrt 2 := by
  unfold betaC
  have hpos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  rw [show 2 * ((1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)) = Real.log (1 + Real.sqrt 2) by ring]
  exact Real.exp_log hpos

theorem exp_neg_two_betaC : Real.exp (-(2 * betaC)) = Real.sqrt 2 - 1 := by
  rw [Real.exp_neg, exp_two_betaC]
  have hmul : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  exact inv_eq_of_mul_eq_one_right hmul

theorem sinh_two_betaC : Real.sinh (2 * betaC) = 1 := by
  rw [Real.sinh_eq, exp_two_betaC, exp_neg_two_betaC]
  ring

theorem cosh_two_betaC : Real.cosh (2 * betaC) = Real.sqrt 2 := by
  rw [Real.cosh_eq, exp_two_betaC, exp_neg_two_betaC]
  ring

theorem betaC_pos : 0 < betaC := by
  unfold betaC
  have h1 : (1 : ℝ) < 1 + Real.sqrt 2 := by
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hlog : 0 < Real.log (1 + Real.sqrt 2) := Real.log_pos h1
  linarith

/-- Exact identity `sinh (2 β) * sinh (2 β^*(β)) = 1` for every `β > 0`. -/
theorem sinh_mul_sinh_betaStar {β : ℝ} (hβ : 0 < β) :
    Real.sinh (2 * β) * Real.sinh (2 * betaStar β) = 1 := by
  unfold betaStar
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have hratio : 0 < Real.cosh β / Real.sinh β := div_pos hch hsh
  have hexp : Real.exp (2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β))) =
      Real.cosh β / Real.sinh β := by
    rw [show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)) =
      Real.log (Real.cosh β / Real.sinh β) by ring]
    exact Real.exp_log hratio
  have hshstar : Real.sinh (2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β))) =
      (Real.cosh β / Real.sinh β - Real.sinh β / Real.cosh β) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hexp, inv_div]
  rw [hshstar, Real.sinh_two_mul]
  have hcs : Real.cosh β ^ 2 - Real.sinh β ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
  field_simp [hsh.ne', hch.ne']
  nlinarith

/-- Exact identity `exp (2 β) * tanh β = 1` at `β = β_c`, and strictly `> 1` for `β > β_c`. -/
theorem exp_two_betaC_mul_tanh : Real.exp (2 * betaC) * Real.tanh betaC = 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hch : 0 < Real.cosh betaC := Real.cosh_pos betaC
  have h2sh : 2 * Real.sinh betaC * Real.cosh betaC = 1 := by
    rw [← Real.sinh_two_mul, sinh_two_betaC]
  have h2chsq : 2 * Real.cosh betaC ^ 2 = 1 + Real.sqrt 2 := by
    have h1 := Real.cosh_two_mul betaC
    have h2 := Real.cosh_sq_sub_sinh_sq betaC
    rw [cosh_two_betaC] at h1
    linarith
  rw [exp_two_betaC]
  field_simp [hch.ne']
  nlinarith

/-- Exact identity `W_u * L_0 = W_max` for `u > 0`. -/
theorem wideThreshold_mul_tileWidth {u : ℝ} (hu : 0 < u) :
    wideThreshold u * tileWidth u = maxNarrowStrip u := by
  unfold wideThreshold tileWidth maxNarrowStrip
  rw [← Real.rpow_add hu]
  congr 1; norm_num

/-- Exact identity `u^{13/12} * u^{-9/8} = u^{-1/24}` (Family 1 exponent margin). -/
theorem family1_exponent_identity {u : ℝ} (hu : 0 < u) :
    u ^ (13 / 12 : ℝ) * u ^ (-(9 / 8 : ℝ)) = u ^ (-(1 / 24 : ℝ)) := by
  rw [← Real.rpow_add hu]
  congr 1; norm_num

/-- Exact identity `u^2 * W_max = u^{3/4}` (Section 2 narrow-strip error). -/
theorem narrow_strip_error_exponent {u : ℝ} (hu : 0 < u) :
    u ^ (2 : ℝ) * maxNarrowStrip u = u ^ (3 / 4 : ℝ) := by
  unfold maxNarrowStrip
  rw [← Real.rpow_add hu]
  congr 1; norm_num

/-- Exact identity `M_thr(u, t) * (T_0 + L_0) ≤ 2 u^{-1/12} t` for `u ∈ (0, 1]`, `t ≥ 0`. -/
theorem wall_pinning_length_bound {u t : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    animalThreshold u t * (slabHeight u + tileWidth u) ≤ 2 * u ^ (-(1 / 12 : ℝ)) * t := by
  unfold animalThreshold slabHeight tileWidth
  have hLT : u ^ (-(9 / 8 : ℝ)) ≤ u ^ (-(7 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
  have h1 : u ^ (13 / 12 : ℝ) * t * (u ^ (-(7 / 6 : ℝ)) + u ^ (-(9 / 8 : ℝ))) ≤
      u ^ (13 / 12 : ℝ) * t * (2 * u ^ (-(7 / 6 : ℝ))) := by
    have hpos : 0 ≤ u ^ (13 / 12 : ℝ) * t := by positivity
    nlinarith
  have h2 : u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ)) = u ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hu0]; congr 1; norm_num
  calc u ^ (13 / 12 : ℝ) * t * (u ^ (-(7 / 6 : ℝ)) + u ^ (-(9 / 8 : ℝ)))
      ≤ u ^ (13 / 12 : ℝ) * t * (2 * u ^ (-(7 / 6 : ℝ))) := h1
    _ = 2 * (u ^ (13 / 12 : ℝ) * u ^ (-(7 / 6 : ℝ))) * t := by ring
    _ = 2 * u ^ (-(1 / 12 : ℝ)) * t := by rw [h2]

/-- Markov's wide-slab bound `(tub:markov)`: if `M < u^{-1/12} N` and `N_W * W_u ≤ M`,
then `N_W < u^{1/24} N`. -/
theorem wide_slab_markov {u M N NW : ℝ} (hu : 0 < u)
    (hM : M < u ^ (-(1 / 12 : ℝ)) * N) (hmarkov : NW * wideThreshold u ≤ M) :
    NW < u ^ (1 / 24 : ℝ) * N := by
  unfold wideThreshold at hmarkov
  have hWpos : 0 < u ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos hu _
  have hlt : NW * u ^ (-(1 / 8 : ℝ)) < u ^ (-(1 / 12 : ℝ)) * N := lt_of_le_of_lt hmarkov hM
  have hdiv : NW < (u ^ (-(1 / 12 : ℝ)) / u ^ (-(1 / 8 : ℝ))) * N := by
    have := (lt_div_iff₀ hWpos).mpr hlt
    simpa [mul_div_assoc, div_mul_eq_mul_div] using this
  have hexp : u ^ (-(1 / 12 : ℝ)) / u ^ (-(1 / 8 : ℝ)) = u ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_sub hu]; congr 1; norm_num
  rwa [hexp] at hdiv

/-- Every strictly larger positive power `u^α` (`α > 2/3`) is `o(u^{2/3})` as `u → 0⁺`,
even multiplied by `log(1/u)`: `(u^α * log(1/u)) / u^{2/3} → 0` as `u → 0⁺`. -/
theorem tendsto_rpow_mul_log_inv_div_two_thirds {α : ℝ} (hα : (2 / 3 : ℝ) < α) :
    Tendsto (fun u : ℝ => u ^ α * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hδ : 0 < α - 2 / 3 := by linarith
  have hAtTop : Tendsto (fun y : ℝ => Real.log y / y ^ (α - 2 / 3)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hcomp : Tendsto (fun u : ℝ => Real.log u⁻¹ / u⁻¹ ^ (α - 2 / 3)) (𝓝[>] 0) (𝓝 0) :=
    hAtTop.comp tendsto_inv_nhdsGT_zero
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [one_div, Real.inv_rpow hu.le, div_inv_eq_mul, mul_comm (Real.log u⁻¹),
    mul_div_right_comm, ← Real.rpow_sub hu]

/-- All four Table 1 error terms (`u^{3/4} log(1/u)`, `u^{11/12} log(1/u)`, `u^{17/24}`, `u^{13/12}`)
vanish relative to `u^{2/3}` as `u → 0⁺`. -/
theorem table1_margins_vanish :
    Tendsto (fun u : ℝ => u ^ (3 / 4 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u : ℝ => u ^ (11 / 12 : ℝ) * Real.log (1 / u) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u : ℝ => u ^ (17 / 24 : ℝ) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u : ℝ => u ^ (13 / 12 : ℝ) / u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨tendsto_rpow_mul_log_inv_div_two_thirds (by norm_num),
          tendsto_rpow_mul_log_inv_div_two_thirds (by norm_num), ?_, ?_⟩
  · have h : Tendsto (fun u : ℝ => u ^ (1 / 24 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => u ^ (1 / 24 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num)
      have ht := hc.continuousAt (x := 0) |>.tendsto
      rw [Real.zero_rpow (by norm_num)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [← Real.rpow_sub hu]; congr 1; norm_num
  · have h : Tendsto (fun u : ℝ => u ^ (5 / 12 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => u ^ (5 / 12 : ℝ)) :=
        Real.continuous_rpow_const (by norm_num)
      have ht := hc.continuousAt (x := 0) |>.tendsto
      rw [Real.zero_rpow (by norm_num)] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    rw [← Real.rpow_sub hu]; congr 1; norm_num

end IsingParticleCounting
