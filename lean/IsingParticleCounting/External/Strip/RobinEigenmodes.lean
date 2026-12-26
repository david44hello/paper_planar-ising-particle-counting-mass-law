-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Order.IntermediateValue
public import IsingParticleCounting.External.Strip.RobinLaplacian
public import IsingParticleCounting.External.Strip.FreeFermionSpectrum

@[expose] public section

/-!
# Exact Discrete Robin Laplacian Eigenmodes and Quantization (Lemma 2.2(ii))

Completes the finite-`N` spectral theory of the Robin Laplacian `L_N = robinLaplacian N (1 - ρ₀) (1 - ρ_N)`
from that paper's Lemma 2.2(ii) without any assumed range or eigenvector hypothesis:

1. **Exact eigenvector equation (`robinLaplacian_mulVec_sin`):**
   Whenever `k ∈ (0, π)` and `θ₀` satisfy the boundary conditions
   `sin k * cos θ₀ = (cos k - ρ₀) * sin θ₀` and
   `sin k * cos (k * N + θ₀) = -(cos k - ρ_N) * sin (k * N + θ₀)`,
   the sequence `v j = c * sin (k * j + θ₀)` is an exact eigenvector of
   `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` with eigenvalue `2 * sin (k / 2) ^ 2`.
2. **Exact phase function `robinPhase ρ k` and quantization (`robin_quantization_and_eigenvector_bounds`):**
   For `0 < ρ < 1`, `robinPhase ρ k = π / 2 - arctan ((cos k - ρ) / sin k)` on `(0, π)`
   (extended continuously by `0` at `0` and `π` at `π`) satisfies
   `HasDerivAt (robinPhase ρ) ((1 - ρ cos k) / (1 - 2 ρ cos k + ρ²)) k` and the exact
   boundary identity `sin k * cos (robinPhase ρ k) = (cos k - ρ) * sin (robinPhase ρ k)`.
   Hence `Φ(k) = k * N + robinPhase ρ₀ k + robinPhase ρ_N k` maps `[0, π]` strictly increasingly
   onto `[0, (N + 2) π]`, giving for each `m ∈ {1, ..., N + 1}` a root `k_m ∈ (0, π)` of
   `Φ(k_m) = m π` whose normalized sine mode `v_m` is an exact eigenvector of
   `robinLaplacian N (1 - ρ₀) (1 - ρ_N)` obeying the proved spacing and uniform `L^∞` /
   first-difference bounds whenever `1 / (1 - ρ₀) + 1 / (1 - ρ_N) ≤ N`.

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open scoped Real

/-- Continuous Robin boundary phase function `θ_ρ(k)` on `[0, π]`:
`θ_ρ(0) = 0`, `θ_ρ(π) = π`, and `θ_ρ(k) = π / 2 - arctan ((cos k - ρ) / sin k)` for `k ∈ (0, π)`. -/
noncomputable def robinPhase (ρ k : ℝ) : ℝ :=
  if k ≤ 0 then 0
  else if Real.pi ≤ k then Real.pi
  else Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k)

theorem robinPhase_eq_of_Ioo {ρ k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    robinPhase ρ k = Real.pi / 2 - Real.arctan ((Real.cos k - ρ) / Real.sin k) := by
  unfold robinPhase
  rw [if_neg (not_le.mpr hk0), if_neg (not_le.mpr hkpi)]

theorem robinPhase_zero (ρ : ℝ) : robinPhase ρ 0 = 0 := by
  unfold robinPhase; simp

theorem robinPhase_pi (ρ : ℝ) : robinPhase ρ Real.pi = Real.pi := by
  unfold robinPhase
  rw [if_neg (not_le.mpr Real.pi_pos), if_pos le_rfl]

/-- Exact boundary trigonometric identity for `robinPhase ρ k`:
`sin k * cos (robinPhase ρ k) = (cos k - ρ) * sin (robinPhase ρ k)` for all `k ∈ (0, π)`. -/
theorem sin_mul_cos_robinPhase {ρ k : ℝ} (hk0 : 0 < k) (hkpi : k < Real.pi) :
    Real.sin k * Real.cos (robinPhase ρ k) = (Real.cos k - ρ) * Real.sin (robinPhase ρ k) := by
  rw [robinPhase_eq_of_Ioo hk0 hkpi, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  set t : ℝ := (Real.cos k - ρ) / Real.sin k
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  have hcos_pos : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
  have htan : Real.sin (Real.arctan t) / Real.cos (Real.arctan t) = t := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hsin_eq : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) :=
    (div_eq_iff (ne_of_gt hcos_pos)).mp htan
  rw [hsin_eq]
  dsimp only [t]
  field_simp [ne_of_gt hsin_pos]

/-- Exact derivative of `robinPhase ρ` on `(0, π)`:
`(robinPhase ρ)'(k) = (1 - ρ cos k) / (1 - 2 ρ cos k + ρ²)`. -/
theorem hasDerivAt_robinPhase {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hk0 : 0 < k) (hkpi : k < Real.pi) :
    HasDerivAt (robinPhase ρ)
      ((1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2)) k := by
  have hsin_pos : 0 < Real.sin k := Real.sin_pos_of_pos_of_lt_pi hk0 hkpi
  have hsin_ne : Real.sin k ≠ 0 := ne_of_gt hsin_pos
  have hev : robinPhase ρ =ᶠ[nhds k]
      fun x => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x) := by
    have hopen : IsOpen (Set.Ioo (0 : ℝ) Real.pi) := isOpen_Ioo
    filter_upwards [hopen.mem_nhds ⟨hk0, hkpi⟩] with x hx
    exact robinPhase_eq_of_Ioo hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun x => Real.cos x - ρ) (-Real.sin k) k :=
    (Real.hasDerivAt_cos k).sub_const ρ
  have hquot : HasDerivAt (fun x => (Real.cos x - ρ) / Real.sin x)
      (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2) k :=
    hnum.div (Real.hasDerivAt_sin k) hsin_ne
  have harc : HasDerivAt (fun x => Real.arctan ((Real.cos x - ρ) / Real.sin x))
      ((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2)) k := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arctan ((Real.cos k - ρ) / Real.sin k)).comp k hquot
  have hsub : HasDerivAt (fun x => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
      (-((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2))) k := by
    simpa using (hasDerivAt_const k (Real.pi / 2)).fun_sub harc
  have hcs : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  have hden_pos : 0 < 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by
    have hcos_le : Real.cos k ≤ 1 := Real.cos_le_one k
    have : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by nlinarith
    have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  have h1p : 1 + ((Real.cos k - ρ) / Real.sin k) ^ 2 =
      (1 - 2 * ρ * Real.cos k + ρ ^ 2) / Real.sin k ^ 2 := by
    field_simp [hsin_ne]
    nlinarith [hcs]
  have hval : -((1 + ((Real.cos k - ρ) / Real.sin k) ^ 2)⁻¹ *
        (((-Real.sin k) * Real.sin k - (Real.cos k - ρ) * Real.cos k) / Real.sin k ^ 2)) =
      (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) := by
    rw [h1p]
    field_simp [hsin_ne, ne_of_gt hden_pos]
    nlinarith [hcs]
  rwa [hval] at hsub

/-- Continuity of `robinPhase ρ` on `[0, π]` for `0 < ρ < 1`. -/
theorem continuousOn_robinPhase {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ContinuousOn (robinPhase ρ) (Set.Icc 0 Real.pi) := by
  intro k hk
  rcases eq_or_lt_of_le hk.1 with rfl | hk0
  · -- Right limit at `k = 0`: `(cos k - ρ) / sin k → +∞` so `π/2 - arctan(...) → 0`
    rw [ContinuousWithinAt, robinPhase_zero]
    have hpos_num : 0 < 1 - ρ := by linarith
    have hquot : Filter.Tendsto (fun x : ℝ => (Real.cos x - ρ) / Real.sin x)
        (nhdsWithin 0 (Set.Ioo 0 Real.pi)) Filter.atTop := by
      have hnum : Filter.Tendsto (fun x : ℝ => Real.cos x - ρ)
          (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds (1 - ρ)) := by
        simpa using ((Real.continuous_cos.tendsto 0).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
      have hden : Filter.Tendsto Real.sin (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      exact Filter.Tendsto.pos_mul_atTop hpos_num hnum (tendsto_inv_nhdsGT_zero.comp hden)
    have harc : Filter.Tendsto (fun x : ℝ => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
        (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds 0) := by
      have ht := Real.tendsto_arctan_atTop.comp hquot
      have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub (ht.mono_right nhdsWithin_le_nhds)
      simpa using hsub
    have hioo : Filter.Tendsto (robinPhase ρ) (nhdsWithin 0 (Set.Ioo 0 Real.pi)) (nhds 0) := by
      refine harc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (robinPhase_eq_of_Ioo hx.1 hx.2).symm
    -- Combine `{0}` with `Ioo 0 π`
    rw [Metric.tendsto_nhdsWithin_nhds] at hioo ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hioo ε hε
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x hx hdist => ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simpa [robinPhase_zero] using hε
    · have hxpi : x < Real.pi := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
        exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hdist' : dist x 0 < δ := lt_of_lt_of_le hdist (min_le_left _ _)
      exact hball ⟨hx0, hxpi⟩ hdist'
  · rcases eq_or_lt_of_le hk.2 with rfl | hkpi
    · -- Left limit at `k = π`: `(cos k - ρ) / sin k → -∞` so `π/2 - arctan(...) → π`
      rw [ContinuousWithinAt, robinPhase_pi]
      have hneg_num : -1 - ρ < 0 := by linarith
      have hquot : Filter.Tendsto (fun x : ℝ => (Real.cos x - ρ) / Real.sin x)
          (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) Filter.atBot := by
        have hnum : Filter.Tendsto (fun x : ℝ => Real.cos x - ρ)
            (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds (-1 - ρ)) := by
          simpa using ((Real.continuous_cos.tendsto Real.pi).sub tendsto_const_nhds).mono_left nhdsWithin_le_nhds
        have hden : Filter.Tendsto Real.sin (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
        exact Filter.Tendsto.neg_mul_atTop hneg_num hnum (tendsto_inv_nhdsGT_zero.comp hden)
      have harc : Filter.Tendsto (fun x : ℝ => Real.pi / 2 - Real.arctan ((Real.cos x - ρ) / Real.sin x))
          (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds Real.pi) := by
        have ht := Real.tendsto_arctan_atBot.comp hquot
        have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub (ht.mono_right nhdsWithin_le_nhds)
        simpa [sub_neg_eq_add, add_halves] using hsub
      have hioo : Filter.Tendsto (robinPhase ρ) (nhdsWithin Real.pi (Set.Ioo 0 Real.pi)) (nhds Real.pi) := by
        refine harc.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (robinPhase_eq_of_Ioo hx.1 hx.2).symm
      rw [Metric.tendsto_nhdsWithin_nhds] at hioo ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := hioo ε hε
      refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun x hx hdist => ?_⟩
      rcases eq_or_lt_of_le hx.2 with rfl | hxpi
      · simpa [robinPhase_pi] using hε
      · have hx0 : 0 < x := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxpi)] at hdist
          have : Real.pi - x < Real.pi := lt_of_lt_of_le (by linarith) (min_le_right _ _)
          linarith
        have hdist' : dist x Real.pi < δ := lt_of_lt_of_le hdist (min_le_left _ _)
        exact hball ⟨hx0, hxpi⟩ hdist'
    · exact (hasDerivAt_robinPhase hρ0 hρ1 hk0 hkpi).continuousAt.continuousWithinAt

/-- **Exact discrete Robin Laplacian eigenvector equation (Lemma 2.2(ii)):**
If `N ≥ 1`, `k ∈ (0, π)`, and `θ₀` satisfies the left and right Robin boundary conditions
`sin k * cos θ₀ = (cos k - ρ₀) * sin θ₀` and
`sin k * cos (k * N + θ₀) = -(cos k - ρ_N) * sin (k * N + θ₀)`,
then `v j := c * sin (k * j + θ₀)` satisfies the exact eigenvalue equation
`(robinLaplacian N (1 - ρ₀) (1 - ρ_N)).mulVec v = (2 * sin (k / 2) ^ 2) • v`. -/
theorem robinLaplacian_mulVec_sin {N : ℕ} (hN : 1 ≤ N) {ρ0 ρN k θ0 c : ℝ}
    (hL0 : Real.sin k * Real.cos θ0 = (Real.cos k - ρ0) * Real.sin θ0)
    (hLN : Real.sin k * Real.cos (k * (N : ℝ) + θ0) =
      -(Real.cos k - ρN) * Real.sin (k * (N : ℝ) + θ0)) :
    let v : Fin (N + 1) → ℝ := fun j => c * Real.sin (k * (j.val : ℝ) + θ0)
    (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec v = (2 * Real.sin (k / 2) ^ 2) • v := by
  intro v
  have h2sin : 2 * Real.sin (k / 2) ^ 2 = 1 - Real.cos k := by
    have hc := Real.cos_two_mul (k / 2)
    have hs := Real.sin_sq_add_cos_sq (k / 2)
    have h2 : 2 * (k / 2) = k := by ring
    rw [h2] at hc
    linarith
  ext i
  rw [Pi.smul_apply, smul_eq_mul, h2sin, Matrix.mulVec, dotProduct]
  -- Evaluate the tridiagonal sum `∑ j, robinLaplacian i j * v j` cleanly by cases on `i`
  have hrow_of_ne : ∀ j : Fin (N + 1), j ≠ i →
      robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
      (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) +
      (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) := by
    intro j hji
    have hij : i ≠ j := Ne.symm hji
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hL_def : robinLaplacian N (1 - ρ0) (1 - ρN) i j =
        if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℝ) else 0 := by
      unfold robinLaplacian
      rw [Matrix.of_apply, if_neg hij]
    rw [hL_def]
    by_cases hup : i.val + 1 = j.val
    · have hiN : i.val < N := by omega
      have hj_eq : j = ⟨i.val + 1, by omega⟩ := Fin.ext hup.symm
      rw [if_pos (Or.inl hup), dif_pos hiN, if_pos hj_eq]
      by_cases h0 : 0 < i.val
      · have hne : j ≠ ⟨i.val - 1, by omega⟩ := fun he => by
          have := congrArg Fin.val he; simp at this; omega
        rw [dif_pos h0, if_neg hne, hj_eq, add_zero]
      · rw [dif_neg h0, hj_eq, add_zero]
    · by_cases hdn : j.val + 1 = i.val
      · have h0 : 0 < i.val := by omega
        have hlt_m : i.val - 1 < N + 1 := by omega
        have hj_eq : j = ⟨i.val - 1, hlt_m⟩ := Fin.ext (by dsimp only; omega)
        rw [if_pos (Or.inr hdn), dif_pos h0, if_pos hj_eq]
        by_cases hiN : i.val < N
        · have hne : j ≠ ⟨i.val + 1, by omega⟩ := fun he => by
            have := congrArg Fin.val he; simp at this; omega
          rw [dif_pos hiN, if_neg hne, hj_eq, zero_add]
        · rw [dif_neg hiN, hj_eq, zero_add]
      · rw [if_neg (by tauto), zero_mul]
        have h1 : (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; exact hup (congrArg Fin.val hb).symm
          · rfl
          · rfl
        have h2 : (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this; omega
          · rfl
          · rfl
        rw [h1, h2, add_zero]
  have hrow : ∑ j : Fin (N + 1), robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
      robinLaplacian N (1 - ρ0) (1 - ρN) i i * v i +
      (if h : i.val < N then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0) +
      (if h : 0 < i.val then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0) := by
    have hsplit : ∀ j : Fin (N + 1),
        robinLaplacian N (1 - ρ0) (1 - ρN) i j * v j =
        (if j = i then robinLaplacian N (1 - ρ0) (1 - ρN) i i * v i else 0) +
        (if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) +
        (if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji
        have h1 : (if h : j.val < N then if j = ⟨j.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨j.val + 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this
          · rfl
          · rfl
        have h2 : (if h : 0 < j.val then if j = ⟨j.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨j.val - 1, by omega⟩ else 0 else 0) = 0 := by
          split_ifs with ha hb
          · exfalso; have := congrArg Fin.val hb; simp at this; omega
          · rfl
          · rfl
        rw [if_pos rfl, h1, h2, add_zero, add_zero]
      · rw [if_neg hji, zero_add]
        exact hrow_of_ne j hji
    rw [Finset.sum_congr rfl fun j _ => hsplit j]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hs1 : (∑ j : Fin (N + 1),
        if h : i.val < N then if j = ⟨i.val + 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 else 0) =
        if h : i.val < N then -(1 / 2 : ℝ) * v ⟨i.val + 1, by omega⟩ else 0 := by
      by_cases hiN : i.val < N
      · simp only [dif_pos hiN, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [dif_neg hiN, Finset.sum_const_zero]
    have hs2 : (∑ j : Fin (N + 1),
        if h : 0 < i.val then if j = ⟨i.val - 1, by omega⟩ then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 else 0) =
        if h : 0 < i.val then -(1 / 2 : ℝ) * v ⟨i.val - 1, by omega⟩ else 0 := by
      by_cases h0 : 0 < i.val
      · simp only [dif_pos h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp only [dif_neg h0, Finset.sum_const_zero]
    rw [hs1, hs2]
  rw [hrow]
  by_cases hi0 : i.val = 0
  · -- Left boundary `i = 0`
    have hiN : i.val < N := by omega
    have hi_ne_N : i.val ≠ N := by omega
    have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 - ρ0 / 2 := by
      unfold robinLaplacian
      rw [Matrix.of_apply, if_pos rfl, if_pos hiN, if_neg (by omega : ¬(0 < i.val)),
        if_pos hi0, if_neg hi_ne_N]
      ring
    rw [hdiag, dif_pos hiN, dif_neg (by omega : ¬(0 < i.val)), add_zero]
    dsimp only [v]
    simp only [hi0, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
    rw [Real.sin_add]
    have hmul := congrArg (c * ·) hL0
    linarith [hmul]
  · by_cases hiN : i.val = N
    · -- Right boundary `i = N`
      have h0i : 0 < i.val := by omega
      have hnotN : ¬(i.val < N) := by omega
      have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 - ρN / 2 := by
        unfold robinLaplacian
        rw [Matrix.of_apply, if_pos rfl, if_neg hnotN, if_pos h0i,
          if_neg hi0, if_pos hiN]
        ring
      rw [hdiag, dif_neg hnotN, add_zero, dif_pos h0i]
      dsimp only [v]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have : N - 1 + 1 = N := by omega
        have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
        linarith
      simp only [hiN, hcast]
      have harg : k * ((N : ℝ) - 1) + θ0 = (k * (N : ℝ) + θ0) - k := by ring
      rw [harg, Real.sin_sub]
      have hmul := congrArg (c * ·) hLN
      linarith [hmul]
    · -- Interior `0 < i < N`
      have h0i : 0 < i.val := by omega
      have hiN' : i.val < N := by omega
      have hdiag : robinLaplacian N (1 - ρ0) (1 - ρN) i i = 1 := by
        unfold robinLaplacian
        rw [Matrix.of_apply, if_pos rfl, if_pos hiN', if_pos h0i,
          if_neg hi0, if_neg hiN]
        ring
      rw [hdiag, dif_pos hiN', dif_pos h0i]
      dsimp only [v]
      have hcast_p : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
      have hcast_m : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
        have : i.val - 1 + 1 = i.val := by omega
        have h1 : ((i.val - 1 : ℕ) : ℝ) + 1 = (i.val : ℝ) := by exact_mod_cast this
        linarith
      have h1 : Real.sin (k * ((i.val + 1 : ℕ) : ℝ) + θ0) =
          Real.sin ((k * (i.val : ℝ) + θ0) + k) := by
        congr 1; rw [hcast_p]; ring
      have h2 : Real.sin (k * ((i.val - 1 : ℕ) : ℝ) + θ0) =
          Real.sin ((k * (i.val : ℝ) + θ0) - k) := by
        congr 1; rw [hcast_m]; ring
      rw [h1, h2, Real.sin_add (k * (i.val : ℝ) + θ0) k, Real.sin_sub (k * (i.val : ℝ) + θ0) k]
      ring

/-- **Full Robin quantization, spacing, and eigenvector bounds (Lemma 2.2(ii)):**
For `N ≥ 3`, `0 < ρ_N < ρ_0 < 1` with `1 / (1 - ρ_0) + 1 / (1 - ρ_N) ≤ N`, `4 ≤ W * R`,
and `|N - 2 W R| ≤ 1`:
there exist strictly increasing quantized momenta `k : ℕ → ℝ` (`1 ≤ m ≤ N + 1`) solving
`k m * N + robinPhase ρ0 (k m) + robinPhase ρN (k m) = m * π` such that:
1. `(m : ℝ) * π / (2 N) ≤ k m ≤ π - π / (2 N)` and `k (m + 1) - k m ≥ π / (2 N)` (proved, not assumed!);
2. For each `m ∈ {1, ..., N + 1}`, there exists a unit-norm vector `v : Fin (N + 1) → ℝ`
   (`∑ j, (v j)^2 = 1`) which is an **exact eigenvector** of `robinLaplacian N (1 - ρ0) (1 - ρN)`
   with eigenvalue `2 * sin (k m / 2) ^ 2` and satisfies `|v j| ≤ 2 / √(W R)` and
   `|v j - v (j - 1)| ≤ 2 * k m / √(W R)`. -/
theorem robin_quantization_and_eigenvector_bounds {N : ℕ} {ρ0 ρN W R : ℝ}
    (hN : 3 ≤ N) (hρN : 0 < ρN) (hρ : ρN < ρ0) (hρ0 : ρ0 < 1)
    (hN_large : 1 / (1 - ρ0) + 1 / (1 - ρN) ≤ (N : ℝ))
    (hWR : 4 ≤ W * R) (hN_approx : |(N : ℝ) - 2 * W * R| ≤ 1) :
    let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
    ∃ k : ℕ → ℝ,
      (∀ m, 1 ≤ m → m ≤ N + 1 →
        0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi ∧
        (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m ∧
        k m ≤ Real.pi - Real.pi / (2 * (N : ℝ))) ∧
      (∀ m, 1 ≤ m → m ≤ N → Real.pi / (2 * (N : ℝ)) ≤ k (m + 1) - k m) ∧
      (∀ m, 1 ≤ m → m ≤ N + 1 →
        ∃ v : Fin (N + 1) → ℝ,
          (∑ j : Fin (N + 1), v j ^ 2 = 1) ∧
          (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec v =
            (2 * Real.sin (k m / 2) ^ 2) • v ∧
          (∀ j : Fin (N + 1), |v j| ≤ 2 / Real.sqrt (W * R)) ∧
          (∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val),
            |v j - v ⟨j.val - 1, by omega⟩| ≤ 2 * k m / Real.sqrt (W * R))) := by
  intro Φ
  have hρ0_pos : 0 < ρ0 := lt_trans hρN hρ
  have hρN_lt1 : ρN < 1 := lt_trans hρ hρ0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    ((continuous_id.mul continuous_const).continuousOn.add
      (continuousOn_robinPhase hρ0_pos hρ0)).add (continuousOn_robinPhase hρN hρN_lt1)
  let Φ' : ℝ → ℝ := fun k =>
    (N : ℝ) +
    (1 - ρ0 * Real.cos k) / (1 - 2 * ρ0 * Real.cos k + ρ0 ^ 2) +
    (1 - ρN * Real.cos k) / (1 - 2 * ρN * Real.cos k + ρN ^ 2)
  have hΦ_deriv : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt Φ (Φ' k) k := fun k hk => by
    have h1 : HasDerivAt (fun x => x * (N : ℝ)) (N : ℝ) k := by
      simpa [one_mul] using (hasDerivAt_id k).mul_const (N : ℝ)
    exact (h1.add (hasDerivAt_robinPhase hρ0_pos hρ0 hk.1 hk.2)).add
      (hasDerivAt_robinPhase hρN hρN_lt1 hk.1 hk.2)
  have hΦ'_pos : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Φ' k := fun k _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0 (k := k)).1
    have bN := (robin_phase_deriv_bounds hρN hρN_lt1 (k := k)).1
    dsimp only [Φ']; linarith
  have hΦ'_le : ∀ k ∈ Set.Ioo (0 : ℝ) Real.pi, Φ' k ≤ 2 * (N : ℝ) := fun k _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0 (k := k)).2
    have bN := (robin_phase_deriv_bounds hρN hρN_lt1 (k := k)).2
    dsimp only [Φ']; linarith
  have hΦ_strict : StrictMonoOn Φ (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hΦ_cont fun x hx => by
      rw [interior_Icc] at hx
      rw [(hΦ_deriv x hx).deriv]
      exact hΦ'_pos x hx
  have hΦ0 : Φ 0 = 0 := by simp [Φ, robinPhase_zero]
  have hΦpi : Φ Real.pi = ((N + 2 : ℕ) : ℝ) * Real.pi := by
    simp [Φ, robinPhase_pi]; push_cast; ring
  have hslope : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi →
      Φ b - Φ a ≤ 2 * (N : ℝ) * (b - a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont_ab : ContinuousOn Φ (Set.Icc a b) :=
        hΦ_cont.mono (Set.Icc_subset_Icc ha hb)
      have hdiff_ab : DifferentiableOn ℝ Φ (Set.Ioo a b) := fun x hx =>
        (hΦ_deriv x ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope Φ hlt hcont_ab hdiff_ab
      have hcd : deriv Φ c = Φ' c :=
        (hΦ_deriv c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩).deriv
      have hle : Φ' c ≤ 2 * (N : ℝ) := hΦ'_le c ⟨lt_of_le_of_lt ha hc.1, lt_of_lt_of_le hc.2 hb⟩
      rw [hcd] at hmc
      have hdiv : (Φ b - Φ a) / (b - a) ≤ 2 * (N : ℝ) := by linarith
      exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hdiv
  have hex : ∀ m : ℕ, 1 ≤ m → m ≤ N + 1 →
      ∃ km ∈ Set.Ioo (0 : ℝ) Real.pi, Φ km = (m : ℝ) * Real.pi := by
    intro m hm1 hm2
    have hmem : (m : ℝ) * Real.pi ∈ Set.Icc (Φ 0) (Φ Real.pi) := by
      rw [hΦ0, hΦpi]
      refine ⟨mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le,
        mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le⟩
      exact_mod_cast (show m ≤ N + 2 by omega)
    obtain ⟨km, hkm_cc, hkm_eq⟩ := intermediate_value_Icc Real.pi_pos.le hΦ_cont hmem
    have hkm0 : 0 < km := by
      rcases eq_or_lt_of_le hkm_cc.1 with rfl | hpos
      · exfalso; rw [hΦ0] at hkm_eq
        have : (0 : ℝ) < (m : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
        linarith
      · exact hpos
    have hkmpi : km < Real.pi := by
      rcases eq_or_lt_of_le hkm_cc.2 with rfl | hlt
      · exfalso; rw [hΦpi] at hkm_eq
        have hltm : ((m : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m < N + 2 by omega)
        have : (m : ℝ) * Real.pi < ((N + 2 : ℕ) : ℝ) * Real.pi :=
          mul_lt_mul_of_pos_right hltm Real.pi_pos
        linarith
      · exact hlt
    exact ⟨km, ⟨hkm0, hkmpi⟩, hkm_eq⟩
  classical
  let k : ℕ → ℝ := fun m =>
    if h : 1 ≤ m ∧ m ≤ N + 1 then (hex m h.1 h.2).choose else 0
  have hk_spec : ∀ m, 1 ≤ m → m ≤ N + 1 →
      0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi := by
    intro m hm1 hm2
    dsimp only [k]
    rw [dif_pos ⟨hm1, hm2⟩]
    have hs := (hex m hm1 hm2).choose_spec
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  have hk_mono : ∀ m, 1 ≤ m → m ≤ N → k m < k (m + 1) := by
    intro m hm1 hmN
    obtain ⟨h1a, h1b, h1e⟩ := hk_spec m hm1 (by omega)
    obtain ⟨h2a, h2b, h2e⟩ := hk_spec (m + 1) (by omega) (by omega)
    by_contra hle
    push Not at hle
    have hΦle := hΦ_strict.monotoneOn ⟨h2a.le, h2b.le⟩ ⟨h1a.le, h1b.le⟩ hle
    rw [h1e, h2e] at hΦle
    push_cast at hΦle
    linarith [Real.pi_pos]
  refine ⟨k, ?_, ?_, ?_⟩
  · intro m hm1 hm2
    obtain ⟨h0, hpi, heq⟩ := hk_spec m hm1 hm2
    have hlow : (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m := by
      have hs := hslope 0 (k m) le_rfl h0.le hpi.le
      rw [hΦ0, heq, sub_zero, sub_zero] at hs
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhigh : Real.pi / (2 * (N : ℝ)) ≤ Real.pi - k m := by
      have hs := hslope (k m) Real.pi h0.le hpi.le le_rfl
      rw [hΦpi, heq] at hs
      have hdiff : Real.pi ≤ ((N + 2 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi := by
        have hle : ((m + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ N + 2 by omega)
        have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hm1_eq] at hle
        nlinarith [Real.pi_pos]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨h0, hpi, heq, hlow, by linarith⟩
  · intro m hm1 hmN
    obtain ⟨h1a, h1b, h1e⟩ := hk_spec m hm1 (by omega)
    obtain ⟨h2a, h2b, h2e⟩ := hk_spec (m + 1) (by omega) (by omega)
    have hlt := hk_mono m hm1 hmN
    have hs := hslope (k m) (k (m + 1)) h1a.le hlt.le h2b.le
    rw [h1e, h2e] at hs
    have hpi_eq : ((m + 1 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi = Real.pi := by
      push_cast; ring
    rw [hpi_eq] at hs
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro m hm1 hm2
    obtain ⟨h0, hpi, heq⟩ := hk_spec m hm1 hm2
    have hlow : Real.pi / (2 * (N : ℝ)) ≤ k m := by
      have hs := hslope 0 (k m) le_rfl h0.le hpi.le
      rw [hΦ0, heq, sub_zero, sub_zero] at hs
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have : Real.pi ≤ (m : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hhigh : k m ≤ Real.pi - Real.pi / (2 * (N : ℝ)) := by
      have hs := hslope (k m) Real.pi h0.le hpi.le le_rfl
      rw [hΦpi, heq] at hs
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ N + 2 by omega)
      have hm1_eq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1_eq] at hle
      have hdiff : Real.pi ≤ ((N + 2 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi := by
        nlinarith [Real.pi_pos]
      have : Real.pi / (2 * (N : ℝ)) ≤ Real.pi - k m :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    set θ0 : ℝ := robinPhase ρ0 (k m)
    set θN : ℝ := robinPhase ρN (k m)
    set S : ℝ := ∑ j ∈ Finset.range (N + 1), Real.sin (k m * (j : ℝ) + θ0) ^ 2
    -- Prove `S > 0` via `lagrange_sin_sq_sum` and `sin_ge_three_div_two_N`
    have hsin_ge : 3 / (2 * (N : ℝ)) ≤ Real.sin (k m) :=
      sin_ge_three_div_two_N hN hlow hhigh
    have hsin_pos : 0 < Real.sin (k m) := lt_of_lt_of_le (by positivity) hsin_ge
    have hS_pos : 0 < S := by
      have hlag := lagrange_sin_sq_sum N (k m) θ0 (ne_of_gt hsin_pos)
      have hcos_le : |Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)| ≤ 1 := by
        rw [abs_mul]
        calc |Real.sin (((N + 1 : ℝ)) * k m)| * |Real.cos ((N : ℝ) * k m + 2 * θ0)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hdiv_le : (Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)) /
          (2 * Real.sin (k m)) ≤ (N : ℝ) / 3 := by
        have h1 : Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0) ≤ 1 :=
          (le_abs_self _).trans hcos_le
        have h2eq : 2 * (3 / (2 * (N : ℝ))) = 3 / (N : ℝ) := by
          field_simp [ne_of_gt hNpos]
        have h2 : 3 / (N : ℝ) ≤ 2 * Real.sin (k m) := by linarith
        calc (Real.sin (((N + 1 : ℝ)) * k m) * Real.cos ((N : ℝ) * k m + 2 * θ0)) / (2 * Real.sin (k m))
            ≤ 1 / (2 * Real.sin (k m)) := div_le_div_of_nonneg_right h1 (by positivity)
          _ ≤ 1 / (3 / (N : ℝ)) := one_div_le_one_div_of_le (by positivity) h2
          _ = (N : ℝ) / 3 := by field_simp [ne_of_gt hNpos]
      dsimp only [S]; linarith
    let c : ℝ := 1 / Real.sqrt S
    have hc_norm : c ^ 2 * S = 1 := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hS_pos.le, one_div_mul_cancel (ne_of_gt hS_pos)]
    let v : Fin (N + 1) → ℝ := fun j => c * Real.sin (k m * (j.val : ℝ) + θ0)
    have hv_norm : ∑ j : Fin (N + 1), v j ^ 2 = 1 := by
      dsimp only [v]
      have hsum_eq : ∑ j : Fin (N + 1), (c * Real.sin (k m * (j.val : ℝ) + θ0)) ^ 2 =
          c ^ 2 * ∑ j : Fin (N + 1), Real.sin (k m * (j.val : ℝ) + θ0) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.sin (k m * (j : ℝ) + θ0) ^ 2)]
      exact hc_norm
    have hL0 : Real.sin (k m) * Real.cos θ0 = (Real.cos (k m) - ρ0) * Real.sin θ0 :=
      sin_mul_cos_robinPhase h0 hpi
    have hLN : Real.sin (k m) * Real.cos (k m * (N : ℝ) + θ0) =
        -(Real.cos (k m) - ρN) * Real.sin (k m * (N : ℝ) + θ0) := by
      have hangle : k m * (N : ℝ) + θ0 = (m : ℝ) * Real.pi - θN := by
        dsimp only [Φ] at heq; linarith
      rw [hangle, Real.cos_sub, Real.sin_sub]
      have hsin_mpi : Real.sin ((m : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi m
      have hcos_mpi : Real.cos ((m : ℝ) * Real.pi) = (-1 : ℝ) ^ m := Real.cos_nat_mul_pi m
      rw [hsin_mpi, hcos_mpi]
      have hθN := sin_mul_cos_robinPhase (ρ := ρN) h0 hpi
      have h1 : Real.sin (k m) * ((-1 : ℝ) ^ m * Real.cos θN + 0 * Real.sin θN) =
          (-1 : ℝ) ^ m * (Real.sin (k m) * Real.cos θN) := by ring
      have h2 : -(Real.cos (k m) - ρN) * (0 * Real.cos θN - (-1 : ℝ) ^ m * Real.sin θN) =
          (-1 : ℝ) ^ m * ((Real.cos (k m) - ρN) * Real.sin θN) := by ring
      rw [h1, h2, hθN]
    have heig := robinLaplacian_mulVec_sin (by omega : 1 ≤ N) (c := c) hL0 hLN
    have hbd := uniform_eigenvector_bounds hN hWR hN_approx hlow hhigh hc_norm
    refine ⟨v, hv_norm, heig, fun j => hbd.2.1 j.val, fun j hj => ?_⟩
    have hdiff := hbd.2.2 j.val hj
    rw [abs_of_pos h0] at hdiff
    exact hdiff

/-! ### Physical `β = β_c + 1 / R` Robin Bounds, Exact `π / (3 W R)` Spacing, Orthonormality & Completeness -/

/-- Symmetry of the tridiagonal Robin Laplacian `robinLaplacian N r0 rN`. -/
theorem robinLaplacian_isSymm (N : ℕ) (r0 rN : ℝ) : (robinLaplacian N r0 rN).IsSymm := by
  ext i j
  unfold robinLaplacian
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hij, if_neg hji]
    by_cases h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · have h2 : j.val + 1 = i.val ∨ i.val + 1 = j.val := h1.symm
      rw [if_pos h1, if_pos h2]
    · have h2 : ¬(j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h => h1 h.symm
      rw [if_neg h1, if_neg h2]

/-- Exact simplification `ρ_N = (cosh(2β) - 1)(cosh(2β^*) - 1) = exp(-2β) * tanh β` for `β > 0`. -/
theorem rhoN_eq_exp_neg_two_mul_tanh {β : ℝ} (hβ : 0 < β) :
    (Real.cosh (2 * β) - 1) * (Real.cosh (2 * betaStar β) - 1) =
      Real.exp (-(2 * β)) * Real.tanh β := by
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have hsh2 : 0 < Real.sinh (2 * β) := Real.sinh_pos_iff.mpr (by linarith)
  have hc_eq : Real.cosh (2 * betaStar β) = Real.cosh (2 * β) / Real.sinh (2 * β) := by
    have hratio : 0 < Real.cosh β / Real.sinh β := div_pos hch hsh
    have hexp : Real.exp (2 * betaStar β) = Real.cosh β / Real.sinh β := by
      unfold betaStar
      rw [show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)) =
        Real.log (Real.cosh β / Real.sinh β) by ring]
      exact Real.exp_log hratio
    rw [Real.cosh_eq, Real.exp_neg, hexp, inv_div, Real.cosh_two_mul, Real.sinh_two_mul]
    field_simp [hsh.ne', hch.ne']
  rw [hc_eq, Real.tanh_eq_sinh_div_cosh]
  have hC1 : Real.cosh (2 * β) - 1 = 2 * Real.sinh β ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq β
    rw [Real.cosh_two_mul]; linarith
  have hS2 : Real.sinh (2 * β) = 2 * Real.sinh β * Real.cosh β := Real.sinh_two_mul β
  have hCS : Real.cosh (2 * β) - Real.sinh (2 * β) = Real.exp (-(2 * β)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  field_simp [hsh2.ne', hch.ne']
  rw [hC1, hS2]
  have hdiff : Real.cosh (2 * β) - 2 * Real.sinh β * Real.cosh β = Real.exp (-(2 * β)) := by
    rw [← hS2]; exact hCS
  rw [hdiff]; ring

/-- Uniform upper bound `1 / (1 - ρ_N) < 2` for every `β > β_c`. -/
theorem inv_rN_lt_two {β : ℝ} (hβ : betaC < β) :
    let ρN := (Real.cosh (2 * β) - 1) * (Real.cosh (2 * betaStar β) - 1)
    1 / (1 - ρN) < 2 := by
  intro ρN
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have hρN_eq : ρN = Real.exp (-(2 * β)) * Real.tanh β := rhoN_eq_exp_neg_two_mul_tanh hβ0
  have hexp_lt : Real.exp (-(2 * β)) < Real.sqrt 2 - 1 := by
    rw [← exp_neg_two_betaC]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
    have h1 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have htanh_lt : Real.tanh β < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos β)]
    rw [Real.sinh_eq, Real.cosh_eq]
    have : 0 < Real.exp (-β) := Real.exp_pos _
    linarith
  have htanh_pos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hβ0) (Real.cosh_pos β)
  have hρN_lt : ρN < 1 / 2 := by
    rw [hρN_eq]
    have hexp_pos : 0 < Real.exp (-(2 * β)) := Real.exp_pos _
    calc Real.exp (-(2 * β)) * Real.tanh β
        < Real.exp (-(2 * β)) * 1 := mul_lt_mul_of_pos_left htanh_lt hexp_pos
      _ = Real.exp (-(2 * β)) := mul_one _
      _ < Real.sqrt 2 - 1 := hexp_lt
      _ < 1 / 2 := by linarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Convexity lower bound on `exp(2β) tanh β` for `β ≥ β_c`:
`exp(2 (β_c + t)) * tanh (β_c + t) ≥ 1 + 4 t` for all `t ≥ 0`, giving
`1 / (1 - ρ_0(β_c + 1/R)) ≤ R / 4 + 1` for EVERY `R > 0`. -/
theorem inv_r0_le_R_div_four_add_one {R : ℝ} (hR : 0 < R) :
    let β := betaR R
    let ρ0 := (Real.cosh (2 * β) + 1) * (Real.cosh (2 * betaStar β) - 1)
    1 / (1 - ρ0) ≤ R / 4 + 1 := by
  intro β ρ0
  have hβ_gt : betaC < β := by unfold β betaR; linarith [one_div_pos.mpr hR]
  have hβ0 : 0 < β := lt_trans betaC_pos hβ_gt
  have hρ0_eq : ρ0 = Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β) :=
    rho0_eq_exp_neg_two_mul_coth hβ0
  have htanh_d : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t => by
    have hfun : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [hfun]
    have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hch).congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq t
    field_simp [hch]
    linarith
  let g : ℝ → ℝ := fun t => Real.exp (2 * t) * Real.tanh t - 1 - 4 * (t - betaC)
  let g' : ℝ → ℝ := fun t => Real.exp (2 * t) * (2 * Real.tanh t + 1 / Real.cosh t ^ 2) - 4
  let g'' : ℝ → ℝ := fun t =>
    2 * Real.exp (2 * t) * (2 * Real.tanh t + (2 - Real.tanh t) / Real.cosh t ^ 2)
  have hg_d : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa [mul_one] using (hasDerivAt_id t).const_mul 2
      refine ((Real.hasDerivAt_exp (2 * t)).comp t h1).congr_deriv ?_; ring
    have hlin : HasDerivAt (fun x : ℝ => 4 * (x - betaC)) 4 t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const betaC).const_mul 4
    refine (((he.mul (htanh_d t)).sub_const 1).sub hlin).congr_deriv ?_
    dsimp only [g']; ring
  have hg'_d : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t => by
    have he : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (2 * Real.exp (2 * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by simpa [mul_one] using (hasDerivAt_id t).const_mul 2
      refine ((Real.hasDerivAt_exp (2 * t)).comp t h1).congr_deriv ?_; ring
    have hch : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hsec : HasDerivAt (fun x : ℝ => 1 / Real.cosh x ^ 2)
        (-(2 * Real.sinh t / Real.cosh t ^ 3)) t := by
      have hsq : HasDerivAt (fun x : ℝ => Real.cosh x ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
        refine ((Real.hasDerivAt_cosh t).pow 2).congr_deriv ?_; ring
      have hinv := (hasDerivAt_const t (1 : ℝ)).div hsq (pow_ne_zero 2 hch)
      refine hinv.congr_deriv ?_
      field_simp [hch]; ring
    have hinner := ((htanh_d t).const_mul 2).add hsec
    refine ((he.mul hinner).sub_const 4).congr_deriv ?_
    dsimp only [g'', Pi.add_apply]
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hch]
    ring
  have hg''_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g'' t := fun t ht => by
    dsimp only [g'']
    have htanh_nn : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
    have htanh_lt1 : Real.tanh t < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos t)]
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    have hch_pos : 0 < Real.cosh t ^ 2 := sq_pos_of_pos (Real.cosh_pos t)
    have h1 : 0 < (2 - Real.tanh t) / Real.cosh t ^ 2 := div_pos (by linarith) hch_pos
    have h2 : 0 < Real.exp (2 * t) := Real.exp_pos _
    positivity
  have hg'_betaC : g' betaC = 0 := by
    dsimp only [g']
    have h2ch : 2 * Real.cosh betaC ^ 2 = Real.exp (2 * betaC) := by
      have h1 := Real.cosh_two_mul betaC
      have h2 := Real.cosh_sq_sub_sinh_sq betaC
      rw [cosh_two_betaC] at h1
      rw [exp_two_betaC]
      linarith
    have hch_ne : Real.cosh betaC ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos betaC).ne'
    have hsec_eq : Real.exp (2 * betaC) * (1 / Real.cosh betaC ^ 2) = 2 := by
      rw [← h2ch]; field_simp [hch_ne]
    calc Real.exp (2 * betaC) * (2 * Real.tanh betaC + 1 / Real.cosh betaC ^ 2) - 4
        = 2 * (Real.exp (2 * betaC) * Real.tanh betaC) +
            Real.exp (2 * betaC) * (1 / Real.cosh betaC ^ 2) - 4 := by ring
      _ = 2 * 1 + 2 - 4 := by rw [exp_two_betaC_mul_tanh, hsec_eq]
      _ = 0 := by norm_num
  have hg'_mono : MonotoneOn g' (Set.Icc betaC β) :=
    monotoneOn_of_deriv_nonneg (convex_Icc betaC β)
      (fun t _ => (hg'_d t).continuousAt.continuousWithinAt)
      (fun t _ => (hg'_d t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hg'_d t).deriv]
        exact hg''_nn t (by linarith [betaC_pos, ht.1]))
  have hg_mono : MonotoneOn g (Set.Icc betaC β) :=
    monotoneOn_of_deriv_nonneg (convex_Icc betaC β)
      (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_d t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hg_d t).deriv]
        have := hg'_mono ⟨le_rfl, hβ_gt.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
        linarith [hg'_betaC])
  have hg_ge : 0 ≤ g β := by
    have h0 : g betaC = 0 := by dsimp only [g]; rw [exp_two_betaC_mul_tanh]; ring
    have := hg_mono ⟨le_rfl, hβ_gt.le⟩ ⟨hβ_gt.le, le_rfl⟩ hβ_gt.le
    linarith
  have hf_ge : 1 + 4 / R ≤ Real.exp (2 * β) * Real.tanh β := by
    dsimp only [g] at hg_ge
    have hsub : β - betaC = 1 / R := by dsimp only [β, betaR]; ring
    have h4 : 4 * (1 / R) = 4 / R := by ring
    rw [hsub, h4] at hg_ge
    linarith
  have hprod_eq : Real.exp (2 * β) * Real.tanh β * ρ0 = 1 := by
    rw [hρ0_eq, Real.tanh_eq_sinh_div_cosh]
    have hsh : Real.sinh β ≠ 0 := (Real.sinh_pos_iff.mpr hβ0).ne'
    have hch : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
    have hexp : Real.exp (2 * β) * Real.exp (-(2 * β)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (2 * β) * (Real.sinh β / Real.cosh β) *
          (Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β))
        = (Real.exp (2 * β) * Real.exp (-(2 * β))) *
          ((Real.sinh β / Real.cosh β) * (Real.cosh β / Real.sinh β)) := by ring
      _ = 1 * 1 := by rw [hexp]; field_simp [hsh, hch]
      _ = 1 := one_mul 1
  have h1mρ0 : 0 < 1 - ρ0 := by
    have hb := robin_boundary_params_pos hβ_gt
    linarith [hb.2.2]
  have hρ0_pos : 0 < ρ0 := by
    have hb := robin_boundary_params_pos hβ_gt
    linarith [hb.1, hb.2.1]
  have h1_le : (1 + 4 / R) * ρ0 ≤ 1 := by
    calc (1 + 4 / R) * ρ0
        ≤ (Real.exp (2 * β) * Real.tanh β) * ρ0 := mul_le_mul_of_nonneg_right hf_ge hρ0_pos.le
      _ = 1 := hprod_eq
  rw [div_le_iff₀ h1mρ0]
  have hmul : (R + 4) * ρ0 ≤ R := by
    have := mul_le_mul_of_nonneg_left h1_le hR.le
    have hlhs : R * ((1 + 4 / R) * ρ0) = (R + 4) * ρ0 := by field_simp [hR.ne']
    linarith
  nlinarith

/-- **Full Lemma 2.2(ii) physical specialization:**
For ALL `W ≥ 1`, ALL `R ≥ 6`, and ALL `N : ℕ` with `|(N : ℝ) - 2 W R| ≤ 1`, at `β = β_c + 1 / R`:
1. Exact printed spacing `k (m + 1) - k m ≥ π / (3 W R)` (and `k 1 ≥ π / (2 N)`, `π - k (N + 1) ≥ π / (2 N)`);
2. Exact orthonormal basis `w : Fin (N + 1) → Fin (N + 1) → ℝ` of `robinLaplacian N (1 - ρ0) (1 - ρN)`
   with eigenvalues `2 sin²(k_{m+1} / 2)` (`dotProduct (w m) (w m') = δ_{m,m'}`, completeness
   `v = ∑ m, (w m ⬝ᵥ v) • w m`), and uniform bounds `|w m j| ≤ 2 / √(W R)` and
   `|w m j - w m (j - 1)| ≤ 2 k_{m+1} / √(W R)`. -/
theorem robin_physical_exact_spacing_and_basis {N : ℕ} {W R : ℝ}
    (hW : 1 ≤ W) (hR : 6 ≤ R) (hN_approx : |(N : ℝ) - 2 * W * R| ≤ 1) :
    let β := betaR R
    let C := Real.cosh (2 * β)
    let c := Real.cosh (2 * betaStar β)
    let ρ0 := (C + 1) * (c - 1)
    let ρN := (C - 1) * (c - 1)
    let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
    ∃ (k : ℕ → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
      (∀ m, 1 ≤ m → m ≤ N + 1 →
        0 < k m ∧ k m < Real.pi ∧ Φ (k m) = (m : ℝ) * Real.pi ∧
        (m : ℝ) * Real.pi / (2 * (N : ℝ)) ≤ k m ∧
        k m ≤ Real.pi - Real.pi / (2 * (N : ℝ))) ∧
      (∀ m, 1 ≤ m → m ≤ N → Real.pi / (3 * W * R) ≤ k (m + 1) - k m) ∧
      (∀ m : Fin (N + 1),
        (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
          (2 * Real.sin (k (m.val + 1) / 2) ^ 2) • w m) ∧
      (∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0) ∧
      (∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m) ∧
      (∀ (m j : Fin (N + 1)), |w m j| ≤ 2 / Real.sqrt (W * R)) ∧
      (∀ (m j : Fin (N + 1)) (hj : 1 ≤ j.val),
        |w m j - w m ⟨j.val - 1, by omega⟩| ≤ 2 * k (m.val + 1) / Real.sqrt (W * R)) := by
  intro β C c ρ0 ρN Φ
  have hRpos : 0 < R := by linarith
  have hβ_gt : betaC < β := by unfold β betaR; linarith [one_div_pos.mpr hRpos]
  have hWR : 4 ≤ W * R := by nlinarith
  have hN_ge_real : 2 * W * R - 1 ≤ (N : ℝ) := by linarith [(abs_le.mp hN_approx).1]
  have hN_le_real : (N : ℝ) ≤ 2 * W * R + 1 := by linarith [(abs_le.mp hN_approx).2]
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨hρN_pos, hρ_lt, hρ0_lt1⟩ := robin_boundary_params_pos hβ_gt
  have hρ0_pos : 0 < ρ0 := lt_trans hρN_pos hρ_lt
  have hρN_lt1 : ρN < 1 := lt_trans hρ_lt hρ0_lt1
  have hr0_ub : 1 / (1 - ρ0) ≤ R / 4 + 1 := inv_r0_le_R_div_four_add_one hRpos
  have hrN_ub : 1 / (1 - ρN) < 2 := inv_rN_lt_two hβ_gt
  have hN_large : 1 / (1 - ρ0) + 1 / (1 - ρN) ≤ (N : ℝ) := by nlinarith
  have hΦ_slope_3WR : (N : ℝ) + 1 / (1 - ρ0) + 1 / (1 - ρN) ≤ 3 * W * R := by nlinarith
  obtain ⟨k, hk_spec, hk_sp2N, hv_ex⟩ :=
    robin_quantization_and_eigenvector_bounds hN3 hρN_pos hρ_lt hρ0_lt1 hN_large hWR hN_approx
  -- Stronger `3 W R` slope bound on `Φ`
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    ((continuous_id.mul continuous_const).continuousOn.add
      (continuousOn_robinPhase hρ0_pos hρ0_lt1)).add (continuousOn_robinPhase hρN_pos hρN_lt1)
  let Φ' : ℝ → ℝ := fun x =>
    (N : ℝ) +
    (1 - ρ0 * Real.cos x) / (1 - 2 * ρ0 * Real.cos x + ρ0 ^ 2) +
    (1 - ρN * Real.cos x) / (1 - 2 * ρN * Real.cos x + ρN ^ 2)
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt Φ (Φ' x) x := fun x hx => by
    have h1 : HasDerivAt (fun t => t * (N : ℝ)) (N : ℝ) x := by
      simpa [one_mul] using (hasDerivAt_id x).mul_const (N : ℝ)
    exact (h1.add (hasDerivAt_robinPhase hρ0_pos hρ0_lt1 hx.1 hx.2)).add
      (hasDerivAt_robinPhase hρN_pos hρN_lt1 hx.1 hx.2)
  have hΦ'_le : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, Φ' x ≤ 3 * W * R := fun x _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0_lt1 (k := x)).2
    have bN := (robin_phase_deriv_bounds hρN_pos hρN_lt1 (k := x)).2
    dsimp only [Φ']; linarith
  have hk_sp3WR : ∀ m, 1 ≤ m → m ≤ N → Real.pi / (3 * W * R) ≤ k (m + 1) - k m := by
    intro m hm1 hmN
    obtain ⟨h1a, h1b, h1e, _, _⟩ := hk_spec m hm1 (by omega)
    obtain ⟨h2a, h2b, h2e, _, _⟩ := hk_spec (m + 1) (by omega) (by omega)
    have hlt : k m < k (m + 1) := by
      have hsp := hk_sp2N m hm1 hmN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
      linarith
    have hcont_ab : ContinuousOn Φ (Set.Icc (k m) (k (m + 1))) :=
      hΦ_cont.mono (Set.Icc_subset_Icc h1a.le h2b.le)
    have hdiff_ab : DifferentiableOn ℝ Φ (Set.Ioo (k m) (k (m + 1))) := fun x hx =>
      (hΦ_deriv x ⟨lt_trans h1a hx.1, lt_trans hx.2 h2b⟩).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hmc⟩ := exists_deriv_eq_slope Φ hlt hcont_ab hdiff_ab
    have hξd : deriv Φ ξ = Φ' ξ :=
      (hΦ_deriv ξ ⟨lt_trans h1a hξ.1, lt_trans hξ.2 h2b⟩).deriv
    have hle : Φ' ξ ≤ 3 * W * R := hΦ'_le ξ ⟨lt_trans h1a hξ.1, lt_trans hξ.2 h2b⟩
    have h1e' : Φ (k m) = (m : ℝ) * Real.pi := h1e
    have h2e' : Φ (k (m + 1)) = ((m + 1 : ℕ) : ℝ) * Real.pi := h2e
    rw [hξd, h1e', h2e'] at hmc
    have hpi_eq : ((m + 1 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi = Real.pi := by push_cast; ring
    rw [hpi_eq] at hmc
    have hdiff_pos : 0 < k (m + 1) - k m := sub_pos.mpr hlt
    have h3WR_pos : 0 < 3 * W * R := by nlinarith
    have hle2 : Real.pi / (k (m + 1) - k m) ≤ 3 * W * R := by linarith
    have hmul : Real.pi ≤ (3 * W * R) * (k (m + 1) - k m) := (div_le_iff₀ hdiff_pos).mp hle2
    exact (div_le_iff₀ h3WR_pos).mpr (by linarith)
  -- Assemble the `N + 1` eigenvectors `w : Fin (N + 1) → Fin (N + 1) → ℝ`
  classical
  let w : Fin (N + 1) → Fin (N + 1) → ℝ := fun m =>
    (hv_ex (m.val + 1) (by omega) (by omega)).choose
  have hw_spec : ∀ m : Fin (N + 1),
      (∑ j : Fin (N + 1), w m j ^ 2 = 1) ∧
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k (m.val + 1) / 2) ^ 2) • w m ∧
      (∀ j : Fin (N + 1), |w m j| ≤ 2 / Real.sqrt (W * R)) ∧
      (∀ (j : Fin (N + 1)) (hj : 1 ≤ j.val),
        |w m j - w m ⟨j.val - 1, by omega⟩| ≤ 2 * k (m.val + 1) / Real.sqrt (W * R)) :=
    fun m => (hv_ex (m.val + 1) (by omega) (by omega)).choose_spec
  -- Distinctness of eigenvalues `2 sin²(k_{m+1}/2)`
  have hk_strict : ∀ m m' : Fin (N + 1), m.val < m'.val → k (m.val + 1) < k (m'.val + 1) := by
    intro m m' hlt
    have hstep : ∀ d : ℕ, m.val + 1 + d ≤ N + 1 → k (m.val + 1) ≤ k (m.val + 1 + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ d' ih =>
        have h1 := ih (by omega)
        have h2 := hk_sp2N (m.val + 1 + d') (by omega) (by omega)
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
        have hrew : m.val + 1 + (d' + 1) = (m.val + 1 + d') + 1 := by omega
        rw [hrew]; linarith
    have hd_pos : 1 ≤ m'.val - m.val := by omega
    have h1 := hk_sp2N (m.val + 1) (by omega) (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
    have h2 : k (m.val + 1 + 1) ≤ k (m'.val + 1) := by
      have h := hstep (m'.val - m.val) (by omega)
      -- Instead step from `m.val + 2`
      have hrec : ∀ d : ℕ, m.val + 2 + d ≤ N + 1 → k (m.val + 2) ≤ k (m.val + 2 + d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d' ih =>
          have ha := ih (by omega)
          have hb := hk_sp2N (m.val + 2 + d') (by omega) (by omega)
          have hr : m.val + 2 + (d' + 1) = (m.val + 2 + d') + 1 := by omega
          rw [hr]; linarith
      have hr2 : m'.val + 1 = m.val + 2 + (m'.val - m.val - 1) := by omega
      rw [hr2]; exact hrec (m'.val - m.val - 1) (by omega)
    linarith
  have heig_inj : ∀ m m' : Fin (N + 1), m ≠ m' →
      2 * Real.sin (k (m.val + 1) / 2) ^ 2 ≠ 2 * Real.sin (k (m'.val + 1) / 2) ^ 2 := by
    intro m m' hne
    have hlt_or : m.val < m'.val ∨ m'.val < m.val :=
      lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hsin_strict : ∀ a b : ℝ, 0 < a → a < b → b < Real.pi →
        2 * Real.sin (a / 2) ^ 2 < 2 * Real.sin (b / 2) ^ 2 := by
      intro a b ha hab hb
      have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsb : Real.sin (a / 2) < Real.sin (b / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rcases hlt_or with hlt | hgt
    · have h1 := hk_spec (m.val + 1) (by omega) (by omega)
      have h2 := hk_spec (m'.val + 1) (by omega) (by omega)
      exact ne_of_lt (hsin_strict _ _ h1.1 (hk_strict m m' hlt) h2.2.1)
    · have h1 := hk_spec (m'.val + 1) (by omega) (by omega)
      have h2 := hk_spec (m.val + 1) (by omega) (by omega)
      exact ne_of_gt (hsin_strict _ _ h1.1 (hk_strict m' m hgt) h2.2.1)
  -- Orthonormality via symmetry of `robinLaplacian`
  have hortho : ∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0 := by
    intro m m'
    by_cases h : m = m'
    · subst h; rw [if_pos rfl]
      have hn := (hw_spec m).1
      rw [dotProduct]
      refine (Finset.sum_congr rfl fun j _ => (sq (w m j)).symm).trans hn
    · rw [if_neg h]
      set L := robinLaplacian N (1 - ρ0) (1 - ρN)
      have hsym : L.transpose = L := robinLaplacian_isSymm N (1 - ρ0) (1 - ρN)
      set ev1 := 2 * Real.sin (k (m.val + 1) / 2) ^ 2
      set ev2 := 2 * Real.sin (k (m'.val + 1) / 2) ^ 2
      have he1 : L.mulVec (w m) = ev1 • w m := (hw_spec m).2.1
      have he2 : L.mulVec (w m') = ev2 • w m' := (hw_spec m').2.1
      have hleft : dotProduct (L.mulVec (w m)) (w m') = ev1 * dotProduct (w m) (w m') := by
        rw [he1, smul_dotProduct, smul_eq_mul]
      have hright : dotProduct (w m) (L.mulVec (w m')) = ev2 * dotProduct (w m) (w m') := by
        rw [he2, dotProduct_smul, smul_eq_mul]
      have hsym_eq : dotProduct (L.mulVec (w m)) (w m') = dotProduct (w m) (L.mulVec (w m')) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
      have hdiff : (ev1 - ev2) * dotProduct (w m) (w m') = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (heig_inj m m' h))
  -- Completeness: orthogonal matrix `U` with rows `w m` satisfies `U * Uᵀ = 1`, hence `Uᵀ * U = 1`!
  have hcomplete : ∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m := by
    let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun m j => w m j
    have hUUt : U * U.transpose = 1 := by
      ext m m'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [U, dotProduct] using hortho m m'
    have hUtU : U.transpose * U = 1 := mul_eq_one_comm.mp hUUt
    intro v
    have h1 : (U.transpose * U).mulVec v = v := by rw [hUtU, Matrix.one_mulVec]
    ext j
    have hj := congrFun h1 j
    rw [← Matrix.mulVec_mulVec] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply] at hj
    rw [← hj]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  refine ⟨k, w, hk_spec, hk_sp3WR, fun m => (hw_spec m).2.1, hortho, hcomplete,
    fun m j => (hw_spec m).2.2.1 j, fun m j hj => (hw_spec m).2.2.2 j hj⟩

/-- **General finite-`N` Robin Laplacian orthonormal eigenbasis (for EVERY `N ≥ 1`, `0 < ρN, ρ0 < 1`):**
Constructs strictly increasing quantized momenta `0 < k_0 < ... < k_N < π` and a complete
orthonormal eigenbasis `w : Fin (N + 1) → Fin (N + 1) → ℝ` of `robinLaplacian N (1 - ρ0) (1 - ρN)`
with eigenvalues `2 sin²(k_m / 2)`, with NO asymptotic `R ≥ 6` or `N ≥ 3` restriction. -/
theorem robin_general_orthonormal_basis {N : ℕ} (hN : 1 ≤ N) {ρ0 ρN : ℝ}
    (hρ0_pos : 0 < ρ0) (hρ0_lt1 : ρ0 < 1) (hρN_pos : 0 < ρN) (hρN_lt1 : ρN < 1) :
    let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
    ∃ (k : Fin (N + 1) → ℝ) (w : Fin (N + 1) → Fin (N + 1) → ℝ),
      (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi ∧ Φ (k m) = ((m.val + 1 : ℕ) : ℝ) * Real.pi) ∧
      StrictMono k ∧
      (∀ m : Fin (N + 1),
        (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
          (2 * Real.sin (k m / 2) ^ 2) • w m) ∧
      (∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0) ∧
      (∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m) := by
  intro Φ
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 Real.pi) :=
    ((continuous_id.mul continuous_const).continuousOn.add
      (continuousOn_robinPhase hρ0_pos hρ0_lt1)).add (continuousOn_robinPhase hρN_pos hρN_lt1)
  let Φ' : ℝ → ℝ := fun x =>
    (N : ℝ) +
    (1 - ρ0 * Real.cos x) / (1 - 2 * ρ0 * Real.cos x + ρ0 ^ 2) +
    (1 - ρN * Real.cos x) / (1 - 2 * ρN * Real.cos x + ρN ^ 2)
  have hΦ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt Φ (Φ' x) x := fun x hx => by
    have h1 : HasDerivAt (fun t => t * (N : ℝ)) (N : ℝ) x := by
      simpa [one_mul] using (hasDerivAt_id x).mul_const (N : ℝ)
    exact (h1.add (hasDerivAt_robinPhase hρ0_pos hρ0_lt1 hx.1 hx.2)).add
      (hasDerivAt_robinPhase hρN_pos hρN_lt1 hx.1 hx.2)
  have hΦ'_pos : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Φ' x := fun x _ => by
    have b0 := (robin_phase_deriv_bounds hρ0_pos hρ0_lt1 (k := x)).1
    have bN := (robin_phase_deriv_bounds hρN_pos hρN_lt1 (k := x)).1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Φ']; linarith
  have hΦ_strict : StrictMonoOn Φ (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) hΦ_cont fun x hx => by
      rw [interior_Icc] at hx
      rw [(hΦ_deriv x hx).deriv]
      exact hΦ'_pos x hx
  have hΦ0 : Φ 0 = 0 := by simp [Φ, robinPhase_zero]
  have hΦpi : Φ Real.pi = ((N + 2 : ℕ) : ℝ) * Real.pi := by
    simp [Φ, robinPhase_pi]; push_cast; ring
  have hex : ∀ m : Fin (N + 1),
      ∃ km ∈ Set.Ioo (0 : ℝ) Real.pi, Φ km = ((m.val + 1 : ℕ) : ℝ) * Real.pi := by
    intro m
    have hmem : ((m.val + 1 : ℕ) : ℝ) * Real.pi ∈ Set.Icc (Φ 0) (Φ Real.pi) := by
      rw [hΦ0, hΦpi]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le,
        mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le⟩
      exact_mod_cast (show m.val + 1 ≤ N + 2 by omega)
    obtain ⟨km, hkm_cc, hkm_eq⟩ := intermediate_value_Icc Real.pi_pos.le hΦ_cont hmem
    have hkm0 : 0 < km := by
      rcases eq_or_lt_of_le hkm_cc.1 with rfl | hpos
      · exfalso; rw [hΦ0] at hkm_eq
        have : (0 : ℝ) < ((m.val + 1 : ℕ) : ℝ) * Real.pi :=
          mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos
        linarith
      · exact hpos
    have hkmpi : km < Real.pi := by
      rcases eq_or_lt_of_le hkm_cc.2 with rfl | hlt
      · exfalso; rw [hΦpi] at hkm_eq
        have hltm : ((m.val + 1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m.val + 1 < N + 2 by omega)
        have : ((m.val + 1 : ℕ) : ℝ) * Real.pi < ((N + 2 : ℕ) : ℝ) * Real.pi :=
          mul_lt_mul_of_pos_right hltm Real.pi_pos
        linarith
      · exact hlt
    exact ⟨km, ⟨hkm0, hkmpi⟩, hkm_eq⟩
  classical
  let k : Fin (N + 1) → ℝ := fun m => (hex m).choose
  have hk_spec : ∀ m : Fin (N + 1),
      0 < k m ∧ k m < Real.pi ∧ Φ (k m) = ((m.val + 1 : ℕ) : ℝ) * Real.pi :=
    fun m => ⟨(hex m).choose_spec.1.1, (hex m).choose_spec.1.2, (hex m).choose_spec.2⟩
  have hk_strict : StrictMono k := by
    intro m m' hlt
    obtain ⟨h1a, h1b, h1e⟩ := hk_spec m
    obtain ⟨h2a, h2b, h2e⟩ := hk_spec m'
    by_contra hle
    push Not at hle
    have hΦle := hΦ_strict.monotoneOn ⟨h2a.le, h2b.le⟩ ⟨h1a.le, h1b.le⟩ hle
    rw [h1e, h2e] at hΦle
    have hlt_cast : ((m.val + 1 : ℕ) : ℝ) < ((m'.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m.val + 1 < m'.val + 1 by exact Nat.add_lt_add_right hlt 1)
    nlinarith [Real.pi_pos]
  let rawV : Fin (N + 1) → Fin (N + 1) → ℝ := fun m j =>
    Real.sin (k m * (j.val : ℝ) + robinPhase ρ0 (k m))
  have hS_pos : ∀ m : Fin (N + 1), 0 < ∑ j : Fin (N + 1), rawV m j ^ 2 := by
    intro m
    obtain ⟨h0, hpi, _⟩ := hk_spec m
    have hsin0_ne : rawV m ⟨0, Nat.zero_lt_succ N⟩ ≠ 0 := by
      intro hzero
      dsimp only [rawV] at hzero
      simp only [Nat.cast_zero, mul_zero, zero_add] at hzero
      have hbc := sin_mul_cos_robinPhase (ρ := ρ0) h0 hpi
      rw [hzero, mul_zero] at hbc
      have hsin_pos : 0 < Real.sin (k m) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
      have hcos0 : Real.cos (robinPhase ρ0 (k m)) = 0 :=
        (mul_eq_zero.mp hbc).resolve_left hsin_pos.ne'
      have hsq := Real.sin_sq_add_cos_sq (robinPhase ρ0 (k m))
      rw [hzero, hcos0] at hsq
      norm_num at hsq
    have hterm_pos : 0 < rawV m ⟨0, Nat.zero_lt_succ N⟩ ^ 2 := sq_pos_of_ne_zero hsin0_ne
    have hle : rawV m ⟨0, Nat.zero_lt_succ N⟩ ^ 2 ≤ ∑ j : Fin (N + 1), rawV m j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (rawV m j)) (Finset.mem_univ _)
    linarith
  let w : Fin (N + 1) → Fin (N + 1) → ℝ := fun m j =>
    (1 / Real.sqrt (∑ i : Fin (N + 1), rawV m i ^ 2)) * rawV m j
  have hw_norm : ∀ m : Fin (N + 1), ∑ j : Fin (N + 1), w m j ^ 2 = 1 := by
    intro m
    have hSp := hS_pos m
    dsimp only [w]
    have hfac : ∑ j : Fin (N + 1), ((1 / Real.sqrt (∑ i, rawV m i ^ 2)) * rawV m j) ^ 2 =
        (1 / Real.sqrt (∑ i, rawV m i ^ 2)) ^ 2 * ∑ j, rawV m j ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, div_pow, one_pow, Real.sq_sqrt hSp.le, one_div_mul_cancel hSp.ne']
  have hw_eig : ∀ m : Fin (N + 1),
      (robinLaplacian N (1 - ρ0) (1 - ρN)).mulVec (w m) =
        (2 * Real.sin (k m / 2) ^ 2) • w m := by
    intro m
    obtain ⟨h0, hpi, heq⟩ := hk_spec m
    set θ0 : ℝ := robinPhase ρ0 (k m)
    set θN : ℝ := robinPhase ρN (k m)
    have hL0 : Real.sin (k m) * Real.cos θ0 = (Real.cos (k m) - ρ0) * Real.sin θ0 :=
      sin_mul_cos_robinPhase h0 hpi
    have hLN : Real.sin (k m) * Real.cos (k m * (N : ℝ) + θ0) =
        -(Real.cos (k m) - ρN) * Real.sin (k m * (N : ℝ) + θ0) := by
      have hangle : k m * (N : ℝ) + θ0 = ((m.val + 1 : ℕ) : ℝ) * Real.pi - θN := by
        dsimp only [Φ] at heq; linarith
      rw [hangle, Real.cos_sub, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      have hθN := sin_mul_cos_robinPhase (ρ := ρN) h0 hpi
      have h1 : Real.sin (k m) * ((-1 : ℝ) ^ (m.val + 1) * Real.cos θN + 0 * Real.sin θN) =
          (-1 : ℝ) ^ (m.val + 1) * (Real.sin (k m) * Real.cos θN) := by ring
      have h2 : -(Real.cos (k m) - ρN) * (0 * Real.cos θN - (-1 : ℝ) ^ (m.val + 1) * Real.sin θN) =
          (-1 : ℝ) ^ (m.val + 1) * ((Real.cos (k m) - ρN) * Real.sin θN) := by ring
      rw [h1, h2, hθN]
    exact robinLaplacian_mulVec_sin hN (c := 1 / Real.sqrt (∑ i, rawV m i ^ 2)) hL0 hLN
  have heig_inj : ∀ m m' : Fin (N + 1), m ≠ m' →
      2 * Real.sin (k m / 2) ^ 2 ≠ 2 * Real.sin (k m' / 2) ^ 2 := by
    intro m m' hne
    have hsin_strict : ∀ a b : ℝ, 0 < a → a < b → b < Real.pi →
        2 * Real.sin (a / 2) ^ 2 < 2 * Real.sin (b / 2) ^ 2 := by
      intro a b ha hab hb
      have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsb : Real.sin (a / 2) < Real.sin (b / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hsin_strict _ _ (hk_spec m).1 (hk_strict hlt) (hk_spec m').2.1)
    · exact ne_of_gt (hsin_strict _ _ (hk_spec m').1 (hk_strict hgt) (hk_spec m).2.1)
  have hortho : ∀ m m' : Fin (N + 1), dotProduct (w m) (w m') = if m = m' then 1 else 0 := by
    intro m m'
    by_cases h : m = m'
    · subst h; simp only [↓reduceIte]
      rw [dotProduct]
      exact (Finset.sum_congr rfl fun j _ => (sq (w m j)).symm).trans (hw_norm m)
    · simp only [h, ↓reduceIte]
      set L := robinLaplacian N (1 - ρ0) (1 - ρN)
      have hsym : L.transpose = L := robinLaplacian_isSymm N (1 - ρ0) (1 - ρN)
      set ev1 := 2 * Real.sin (k m / 2) ^ 2
      set ev2 := 2 * Real.sin (k m' / 2) ^ 2
      have hleft : dotProduct (L.mulVec (w m)) (w m') = ev1 * dotProduct (w m) (w m') := by
        rw [hw_eig m, smul_dotProduct, smul_eq_mul]
      have hright : dotProduct (w m) (L.mulVec (w m')) = ev2 * dotProduct (w m) (w m') := by
        rw [hw_eig m', dotProduct_smul, smul_eq_mul]
      have hsym_eq : dotProduct (L.mulVec (w m)) (w m') = dotProduct (w m) (L.mulVec (w m')) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
      have hdiff : (ev1 - ev2) * dotProduct (w m) (w m') = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (heig_inj m m' h))
  have hcomplete : ∀ v : Fin (N + 1) → ℝ, v = ∑ m : Fin (N + 1), (dotProduct (w m) v) • w m := by
    let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of fun m j => w m j
    have hUUt : U * U.transpose = 1 := by
      ext m m'
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [U, dotProduct] using hortho m m'
    have hUtU : U.transpose * U = 1 := mul_eq_one_comm.mp hUUt
    intro v
    have h1 : (U.transpose * U).mulVec v = v := by rw [hUtU, Matrix.one_mulVec]
    ext j
    have hj := congrFun h1 j
    rw [← Matrix.mulVec_mulVec] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, Matrix.of_apply] at hj
    rw [← hj]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  exact ⟨k, w, hk_spec, hk_strict, hw_eig, hortho, hcomplete⟩

end IsingParticleCounting.Proofs
