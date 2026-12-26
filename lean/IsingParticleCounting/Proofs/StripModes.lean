-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.External.Strip.StripFreeFermion

@[expose] public section

/-!
# The energies of the modes: elementary bounds

`kappaR R → 4` as `R → ∞`, and a lower bound for the momenta from the quantization condition.
-/

namespace IsingParticleCounting

open Filter Topology
open Proofs (robinPhase)

theorem betaStar_betaC : betaStar betaC = betaC := by
  have h1 := sinh_mul_sinh_betaStar betaC_pos
  rw [sinh_two_betaC, one_mul, ← sinh_two_betaC] at h1
  have h2 := Real.sinh_injective h1
  linarith

/-- `κ_R → κ = 4`. -/
theorem tendsto_kappaR : Tendsto (fun R : ℕ => kappaR R) atTop (𝓝 4) := by
  have hs : 0 < Real.sinh betaC := Real.sinh_pos_iff.2 betaC_pos
  have hc : 0 < Real.cosh betaC := Real.cosh_pos _
  have h2 : 2 * Real.sinh betaC * Real.cosh betaC = 1 := by rw [← Real.sinh_two_mul, sinh_two_betaC]
  have hd : HasDerivAt (fun β => β - betaStar β) 2 betaC := by
    have h3 : HasDerivAt betaStar (-1) betaC := by
      have h4 := (((Real.hasDerivAt_cosh betaC).div (Real.hasDerivAt_sinh betaC) hs.ne').log (div_pos hc hs).ne').const_mul (1 / 2 : ℝ)
      refine h4.congr_deriv ?_
      have h5 := Real.cosh_sq_sub_sinh_sq betaC
      simp only [Pi.div_apply]
      field_simp
      nlinarith
    have := (hasDerivAt_id betaC).sub h3
    refine this.congr_deriv ?_
    norm_num
  have h3 := hd.tendsto_slope_zero_right
  have h4 : Tendsto (fun R : ℕ => (R : ℝ)⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h5 := (h3.comp h4).const_mul 2
  norm_num at h5
  refine h5.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  simp only [betaStar_betaC, sub_self, sub_zero, kappaR, betaR, one_div]
  ring

theorem robinPhase_le {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk0 : 0 < k) (hk : k < Real.pi) :
    robinPhase ρ k ≤ 1 / (1 - ρ) * k := by
  have h1 : ∀ x ∈ interior (Set.Icc (0 : ℝ) Real.pi), HasDerivAt (robinPhase ρ)
      ((1 - ρ * Real.cos x) / (1 - 2 * ρ * Real.cos x + ρ ^ 2)) x := fun x hx => by
    rw [interior_Icc] at hx
    exact Proofs.hasDerivAt_robinPhase hρ0 hρ1 hx.1 hx.2
  have h2 := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0 : ℝ) Real.pi) (Proofs.continuousOn_robinPhase hρ0 hρ1)
    (fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt)
    (C := 1 / (1 - ρ)) (fun x hx => by rw [(h1 x hx).deriv]; exact (Proofs.robin_phase_deriv_bounds hρ0 hρ1).2)
    0 ⟨le_rfl, Real.pi_pos.le⟩ k ⟨hk0.le, hk.le⟩ hk0.le
  rwa [Proofs.robinPhase_zero, sub_zero, sub_zero] at h2

/-- The quantization condition gives `k ≥ m π / (N + R/4 + 3)`. -/
theorem momentum_ge {R N : ℕ} (hR : 1 ≤ R) {k m : ℝ} (hk0 : 0 < k) (hk : k < Real.pi)
    (h : k * N + robinPhase ((Real.cosh (2 * betaR R) + 1) * (Real.cosh (2 * betaStar (betaR R)) - 1)) k +
      robinPhase ((Real.cosh (2 * betaR R) - 1) * (Real.cosh (2 * betaStar (betaR R)) - 1)) k = m * Real.pi) :
    m * Real.pi ≤ k * (N + R / 4 + 3) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hβ : betaC < betaR R := by unfold betaR; linarith [one_div_pos.2 hR0]
  obtain ⟨h1, h2, h3⟩ := Proofs.robin_boundary_params_pos hβ
  have h4 := robinPhase_le (h1.trans h2) h3 hk0 hk
  have h5 := robinPhase_le h1 (h2.trans h3) hk0 hk
  have h6 := Proofs.inv_r0_le_R_div_four_add_one hR0
  have h7 := Proofs.inv_rN_lt_two hβ
  dsimp only at h6 h7
  have h8 := mul_le_mul_of_nonneg_right h6 hk0.le
  have h9 := mul_le_mul_of_nonneg_right h7.le hk0.le
  nlinarith

end IsingParticleCounting
