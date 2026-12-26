-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.Finish

@[expose] public section

/-!
# The bound for the scaled density

The trace bound, the comparison with a strip, and the count of the strip energies give the density bound at `μ + b u^(2/3)`.
-/

namespace IsingParticleCounting

open Finset MeasureTheory Filter Topology

/-- Powers of a small field. -/
theorem tendsto_rpow_zero {s : ℝ} (hs : 0 < s) : Tendsto (fun u : ℝ => u ^ s) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u ^ s) (𝓝 0) (𝓝 ((0:ℝ) ^ s)) :=
    (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto
  rw [Real.zero_rpow hs.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem smallField_eventually {p : ℝ → Prop} (h : ∀ᶠ u in 𝓝[>] (0:ℝ), p u) : ∀ᶠ u : PosField in smallField, p u := by
  rw [eventually_nhdsWithin_iff] at h
  unfold smallField
  filter_upwards [h.comap Subtype.val] with u hu
  exact hu u.2

theorem eventually_le_small {u₀ : ℝ} (h : 0 < u₀) : ∀ᶠ u in 𝓝[>] (0:ℝ), u ≤ u₀ := by
  filter_upwards [Ioo_mem_nhdsGT h] with u hu using hu.2.le

/-- `L₀ u^(6/5) → 1`, `D₀ u^(6/5) → 0`: bounds for the lengths. -/
theorem L0_bounds {u : ℝ} (hu : 0 < u) :
    u ^ (-(6 / 5 : ℝ)) ≤ L0 u ∧ (L0 u : ℝ) ≤ u ^ (-(6 / 5 : ℝ)) + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.rpow_nonneg hu.le _)).le⟩

theorem D0_bounds {u : ℝ} (hu : 0 < u) :
    u ^ (-(11 / 10 : ℝ)) ≤ D0 u ∧ (D0 u : ℝ) ≤ u ^ (-(11 / 10 : ℝ)) + 1 :=
  ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.rpow_nonneg hu.le _)).le⟩

/-- `(L₀ + 2 D₀) / (L₀ - C u^(-21/20)) → 1`. -/
theorem length_ratio (C : ℝ) : Tendsto (fun u : ℝ => ((L0 u : ℝ) + 2 * D0 u) / (L0 u - C * u ^ (-(21 / 20 : ℝ))))
    (𝓝[>] 0) (𝓝 1) := by
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := eventually_mem_nhdsWithin
  have hL : Tendsto (fun u : ℝ => (L0 u : ℝ) * u ^ (6 / 5 : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => 1 + u ^ (6 / 5 : ℝ)) (𝓝[>] 0) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_rpow_zero (by norm_num))
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hpos] with u hu
      have h2 : u ^ (-(6 / 5 : ℝ)) * u ^ (6 / 5 : ℝ) = 1 := by rw [← Real.rpow_add hu]; norm_num
      calc (1:ℝ) = u ^ (-(6 / 5 : ℝ)) * u ^ (6 / 5 : ℝ) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (L0_bounds hu).1 (by positivity)
    · filter_upwards [hpos] with u hu
      have h2 : u ^ (-(6 / 5 : ℝ)) * u ^ (6 / 5 : ℝ) = 1 := by rw [← Real.rpow_add hu]; norm_num
      calc _ ≤ (u ^ (-(6 / 5 : ℝ)) + 1) * u ^ (6 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right (L0_bounds hu).2 (by positivity)
        _ = _ := by rw [add_mul, h2, one_mul]
  have hD : Tendsto (fun u : ℝ => (D0 u : ℝ) * u ^ (6 / 5 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (1 / 10 : ℝ) + u ^ (6 / 5 : ℝ)) (𝓝[>] 0) (𝓝 (0 + 0)) :=
      (tendsto_rpow_zero (by norm_num)).add (tendsto_rpow_zero (by norm_num))
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [hpos] with u hu
      positivity
    · filter_upwards [hpos] with u hu
      have h2 : u ^ (-(11 / 10 : ℝ)) * u ^ (6 / 5 : ℝ) = u ^ (1 / 10 : ℝ) := by rw [← Real.rpow_add hu]; norm_num
      calc _ ≤ (u ^ (-(11 / 10 : ℝ)) + 1) * u ^ (6 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right (D0_bounds hu).2 (by positivity)
        _ = _ := by rw [add_mul, h2, one_mul]
  have hC : Tendsto (fun u : ℝ => C * u ^ (3 / 20 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_zero (s := 3 / 20) (by norm_num)).const_mul C
  have hlim := ((hL.add (hD.const_mul 2)).div (hL.sub hC) (by norm_num))
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with u hu
  have hp : 0 < u ^ (6 / 5 : ℝ) := Real.rpow_pos_of_pos hu _
  have h2 : C * u ^ (3 / 20 : ℝ) = C * u ^ (-(21 / 20 : ℝ)) * u ^ (6 / 5 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hu]; norm_num
  rw [Pi.div_apply, h2]
  rw [show (L0 u : ℝ) * u ^ (6 / 5 : ℝ) + 2 * ((D0 u : ℝ) * u ^ (6 / 5 : ℝ)) =
      ((L0 u : ℝ) + 2 * D0 u) * u ^ (6 / 5 : ℝ) by ring, ← sub_mul]
  exact mul_div_mul_right _ _ hp.ne'

/-- The errors that do not grow with the length are negligible: `u^(-1/3) / (L₀ - C u^(-21/20)) → 0`. -/
theorem error_ratio (C : ℝ) : Tendsto (fun u : ℝ => u ^ (-(1 / 3 : ℝ)) / (L0 u - C * u ^ (-(21 / 20 : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := eventually_mem_nhdsWithin
  have h1 := length_ratio C
  have h2 : Tendsto (fun u : ℝ => u ^ (13 / 15 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_rpow_zero (by norm_num)
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  have hden : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < (L0 u : ℝ) - C * u ^ (-(21 / 20 : ℝ)) := by
    filter_upwards [h1.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)), hpos] with u hu hu0
    have hn : 0 ≤ (L0 u : ℝ) + 2 * D0 u := by positivity
    by_contra hcon
    exact absurd hu (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos hn (not_lt.mp hcon)))
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [hden, hpos] with u hu hu0
    positivity
  · filter_upwards [hden, hpos] with u hu hu0
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hu.le
    have h4 : u ^ (-(1 / 3 : ℝ)) = u ^ (-(6 / 5 : ℝ)) * u ^ (13 / 15 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
    rw [h4]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := (L0_bounds hu0).1
    have : (0:ℝ) ≤ 2 * D0 u := by positivity
    linarith

theorem airySum_nonneg (b : ℝ) : 0 ≤ airySum b := by
  unfold airySum
  have : 0 ≤ ∑' j : ℕ, Real.sqrt (max (b - airyLevel (j + 1)) 0) := tsum_nonneg fun _ => Real.sqrt_nonneg _
  positivity

/-- The sum over the levels is continuous in the energy. -/
theorem airySum_continuous (hz : Tendsto airyZero atTop atTop) : Continuous airySum := by
  have htop : Tendsto (fun j => airyLevel (j + 1)) atTop atTop := (airyLevel_tendsto hz).comp (tendsto_add_atTop_nat 1)
  rw [continuous_iff_continuousAt]
  intro b
  obtain ⟨J, hJ⟩ := levels_support htop (b + 1)
  have hc : Continuous fun x : ℝ => 2 * Real.sqrt kappa / Real.pi *
      ∑ j ∈ range J, Real.sqrt (max (x - airyLevel (j + 1)) 0) := by fun_prop
  refine hc.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (show b < b + 1 by linarith)] with x hx
  unfold airySum
  rw [tsum_levels (ℓ := fun j => airyLevel (j + 1)) (J := J) fun j hj => by linarith [hJ j hj, Set.mem_Iio.mp hx]]

/-- **The density bound** of Section 6 from Proposition 3.4, Theorem 4.1 and Proposition 5.1. -/
theorem densityBound_of (hz : Tendsto airyZero atTop atTop) {T : ∀ u : PosField, ScalingTheory u}
    (h3 : TraceStatement T) (h4 : StripCountStatement constWidths) (h5 : CompareStatement) : DensityBound T := by
  intro b hb ε hε
  -- choose the energy margin `η` by continuity
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, airySum (b + η) < airySum b + ε / 4 := by
    have hcont := (airySum_continuous hz).tendsto b
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds
      (show airySum b < airySum b + ε / 4 by linarith)))
    exact ⟨δ / 2, by positivity, hball (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)⟩
  obtain ⟨C, c, u₁, hC, hc, hu₁, htr⟩ := h3
  obtain ⟨u₂, hu₂, hcmp⟩ := h5 b η hb hη 1 one_pos
  obtain ⟨hstrip, -⟩ := h4 1 9 one_pos (by norm_num)
  obtain ⟨u₃, hu₃, hcount⟩ := hstrip (b + η) (ε / 8) (by positivity)
  set K := airySum (b + η) + ε / 8 with hK
  have hK0 : 0 ≤ K := by have := airySum_nonneg (b + η); positivity
  -- the two error ratios
  have hr1 : Tendsto (fun u : ℝ => ((L0 u : ℝ) + 2 * D0 u) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * K +
      u ^ (-(1 / 3 : ℝ)) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * (2 + C)) (𝓝[>] 0) (𝓝 (1 * K + 0 * (2 + C))) :=
    ((length_ratio C).mul_const K).add ((error_ratio C).mul_const (2 + C))
  rw [one_mul, zero_mul, add_zero] at hr1
  have hfin : ∀ᶠ u in 𝓝[>] (0:ℝ), ((L0 u : ℝ) + 2 * D0 u) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * K +
      u ^ (-(1 / 3 : ℝ)) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * (2 + C) < airySum b + ε :=
    hr1.eventually (gt_mem_nhds (by linarith))
  have hsmall9 : ∀ᶠ u in 𝓝[>] (0:ℝ), mu + b * u ^ (2 / 3 : ℝ) ≤ 9 := by
    have h1 : Tendsto (fun u : ℝ => mu + b * u ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 (mu + b * 0)) :=
      ((tendsto_rpow_zero (by norm_num)).const_mul b).const_add mu
    rw [mul_zero, add_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (show mu < 9 by norm_num [mu, kappa]))] with u hu using hu.le
  apply smallField_eventually (p := fun u => ∀ hu : 0 < u, u ^ (-(1 / 3 : ℝ)) * (T ⟨u, hu⟩).density (mu + b * u ^ (2 / 3 : ℝ)) ≤
      airySum b + ε) ?_ |>.mono fun u hu => hu u.2
  filter_upwards [eventually_mem_nhdsWithin, eventually_le_small hu₁, eventually_le_small hu₂, eventually_le_small hu₃,
    eventually_le_small one_pos, hfin, hsmall9] with u hu hle1 hle2 hle3 hle4 hf h9 hu'
  have hu0 : 0 < u := hu
  have hLb := L0_bounds hu0
  have hDb := D0_bounds hu0
  -- the width of the strip is comparable to `u^(-6/5)`
  have hp1 : (1:ℝ) ≤ u ^ (-(6 / 5 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hle4 (by norm_num)
  have hp2 : u ^ (-(11 / 10 : ℝ)) ≤ u ^ (-(6 / 5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hle4 (by norm_num)
  set W : ℝ := ((L0 u : ℝ) + 2 * D0 u) / 2 with hW
  have hW2 : 2 * W = (L0 u : ℝ) + 2 * D0 u := by rw [hW]; ring
  have hc1 : 1 * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W := by
    rw [hW2, one_mul]
    have : (0:ℝ) ≤ 2 * D0 u := by positivity
    linarith
  have hc2 : 2 * W ≤ 9 * u ^ (-(6 / 5 : ℝ)) := by rw [hW2]; linarith
  have hN := hcount u hu0 hle3 W hc1 hc2 (fun _ => W) ⟨W, fun _ => rfl⟩ (fun R => (L0 u + 2 * D0 u) * R) tendsto_const_nhds
    (Eventually.of_forall fun R => by
      rw [hW2]; push_cast; rw [sub_self, abs_zero]; exact zero_le_one)
  obtain ⟨R₀, hR₀⟩ := hcmp u hu0 hle2
  have hB : ∀ᶠ R : ℕ in atTop, localTrace u R (L0 u) (mu + b * u ^ (2 / 3 : ℝ)) ≤
      2 + 2 * W * u ^ (1 / 3 : ℝ) * K := by
    filter_upwards [hN, eventually_ge_atTop R₀] with R h1 h2
    have h3 := hR₀ R h2
    rw [show mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ) = mu + (b + η) * u ^ (2 / 3 : ℝ) by ring] at h3
    linarith
  have hmu : 0 < mu := by norm_num [mu, kappa]
  obtain ⟨hden, hdens⟩ := htr ⟨u, hu0⟩ hle1 (mu + b * u ^ (2 / 3 : ℝ)) (by positivity) h9 _ hB
  simp only at hden hdens
  have hexp : C * Real.exp (-c * u ^ (-(21 / 20 : ℝ))) ≤ C :=
    mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ u ^ (-(21 / 20 : ℝ)) := Real.rpow_nonneg hu0.le _
      nlinarith))
  have hpow : u ^ (-(1 / 3 : ℝ)) * u ^ (1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hu0]; norm_num
  have hp3 : 0 < u ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hu0 _
  calc u ^ (-(1 / 3 : ℝ)) * (T ⟨u, hu'⟩).density (mu + b * u ^ (2 / 3 : ℝ))
      ≤ u ^ (-(1 / 3 : ℝ)) * ((2 + 2 * W * u ^ (1 / 3 : ℝ) * K + C) / (L0 u - C * u ^ (-(21 / 20 : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (hdens.trans ?_) hp3.le
        exact div_le_div_of_nonneg_right (by linarith) hden.le
    _ = (2 * W) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * (u ^ (-(1 / 3 : ℝ)) * u ^ (1 / 3 : ℝ)) * K +
          u ^ (-(1 / 3 : ℝ)) / (L0 u - C * u ^ (-(21 / 20 : ℝ))) * (2 + C) := by ring
    _ ≤ airySum b + ε := by rw [hpow, mul_one, hW2]; exact hf.le

end IsingParticleCounting
