-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# An energy inequality of Picone type with nodes

For a Lipschitz function `f` on `[A, B]` and a quotient `p / z` that satisfies the Riccati
inequality `(p / z)' + (p / z)² ≤ -W` away from the zeros of `z`, the energy `∫ f'²` is at least
`∫ W f²` plus boundary terms, provided that `f` vanishes at the zeros of `z` and these are simple.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- A Lipschitz function that vanishes at the zeros of `z`, all of them simple, is bounded by a
multiple of `|z|` on a compact interval. -/
theorem exists_abs_le_mul_of_simple_zeros {A B : ℝ} {f z z' : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f (Icc A B)) (hz : ∀ x ∈ Icc A B, HasDerivAt z (z' x) x)
    (hnode : ∀ x ∈ Icc A B, z x = 0 → f x = 0 ∧ z' x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc A B, |f x| ≤ C * |z x| := by
  have key : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc A B, x ∈ Icc A B → |f x| ≤ C * |z x| := by
    refine isCompact_Icc.induction_on (p := fun s => ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ s, x ∈ Icc A B → |f x| ≤ C * |z x|) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC0, hC⟩
      exact ⟨C, hC0, fun x hx hx' => hC x (hst hx) hx'⟩
    · rintro s t ⟨C, hC0, hC⟩ ⟨D, hD0, hD⟩
      refine ⟨max C D, le_max_of_le_left hC0, fun x hx hx' => ?_⟩
      rcases hx with hx | hx
      · exact (hC x hx hx').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      · exact (hD x hx hx').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    · intro x₀ hx₀
      by_cases h0 : z x₀ = 0
      · obtain ⟨hf0, hz'0⟩ := hnode x₀ hx₀ h0
        have ho := (hasDerivAt_iff_isLittleO.mp (hz x₀ hx₀)).def
          (show 0 < |z' x₀| / 2 by positivity)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds ho, 2 * K / |z' x₀|, by positivity, ?_⟩
        intro x hx hxI
        simp only [Set.mem_ofPred_eq, h0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hx
        have h1 : |f x| ≤ K * |x - x₀| := by
          have := hf.dist_le_mul x hxI x₀ hx₀
          rwa [Real.dist_eq, Real.dist_eq, hf0, sub_zero] at this
        have h2 : |x - x₀| * |z' x₀| - |z x| ≤ |z x - (x - x₀) * z' x₀| := by
          rw [← abs_mul, abs_sub_comm]
          exact abs_sub_abs_le_abs_sub _ _
        have hp : 0 < |z' x₀| := abs_pos.mpr hz'0
        have h3 : |x - x₀| ≤ 2 / |z' x₀| * |z x| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hp]
          linarith
        calc |f x| ≤ K * |x - x₀| := h1
          _ ≤ K * (2 / |z' x₀| * |z x|) := by gcongr
          _ = 2 * K / |z' x₀| * |z x| := by ring
      · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ hx₀)
        have hp : 0 < |z x₀| := abs_pos.mpr h0
        have hev : ∀ᶠ x in 𝓝 x₀, |z x₀| / 2 < |z x| :=
          (hz x₀ hx₀).continuousAt.abs.eventually (lt_mem_nhds (half_lt_self hp))
        refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, 2 * M / |z x₀|, by positivity, ?_⟩
        intro x hx hxI
        have hx : |z x₀| / 2 < |z x| := hx
        calc |f x| ≤ M := hM x hxI
          _ = 2 * M / |z x₀| * (|z x₀| / 2) := by field_simp
          _ ≤ 2 * M / |z x₀| * |z x| := by gcongr
  obtain ⟨C, hC0, hC⟩ := key
  exact ⟨C, hC0, fun x hx => hC x hx hx⟩

/-- The square of the derivative of a Lipschitz function is integrable on an interval. -/
theorem LipschitzOnWith.intervalIntegrable_deriv_sq {A B : ℝ} (hAB : A ≤ B) {f : ℝ → ℝ}
    {K : NNReal} (hf : LipschitzOnWith K f (Icc A B)) :
    IntervalIntegrable (fun x => deriv f x ^ 2) volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hAB]
  refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) (by simp)
    ((measurable_deriv f).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h := norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hx.1 hx.2) hf
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs, abs_pow]
  gcongr

/-- **Energy inequality with nodes.** Let `f` be Lipschitz on `[A, B]` and let `z`, `p` be
continuously differentiable with `p' z - p z' + p² ≤ -W z²`. If `f` vanishes at the zeros of `z`
and these zeros are simple, then
`∫ W f² + f(B)² p(B) / z(B) - f(A)² p(A) / z(A) ≤ ∫ f'²`. -/
theorem riccati_picone {A B : ℝ} (hAB : A ≤ B) {f z p z' p' W : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzOnWith K f (Icc A B))
    (hz : ∀ x ∈ Icc A B, HasDerivAt z (z' x) x) (hp : ∀ x ∈ Icc A B, HasDerivAt p (p' x) x)
    (hz'c : ContinuousOn z' (Icc A B)) (hp'c : ContinuousOn p' (Icc A B))
    (hW : ContinuousOn W (Icc A B))
    (hric : ∀ x ∈ Icc A B, p' x * z x - p x * z' x + p x ^ 2 ≤ -(W x * z x ^ 2))
    (hnode : ∀ x ∈ Icc A B, z x = 0 → f x = 0 ∧ z' x ≠ 0) :
    (∫ x in A..B, W x * f x ^ 2) + (f B ^ 2 * (p B / z B) - f A ^ 2 * (p A / z A))
      ≤ ∫ x in A..B, deriv f x ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_mul_of_simple_zeros hf hz hnode
  have hu : uIcc A B = Icc A B := uIcc_of_le hAB
  have hzc : ContinuousOn z (Icc A B) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hpc : ContinuousOn p (Icc A B) := fun x hx => (hp x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc A B) := hf.continuousOn
  have hfAC : AbsolutelyContinuousOnInterval f A B :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := K) (by rwa [hu])
  -- the regularized quotient and its derivative
  let ρ : ℝ → ℝ → ℝ := fun δ x => p x * z x / (z x ^ 2 + δ ^ 2)
  let ρ' : ℝ → ℝ → ℝ := fun δ x =>
    ((p' x * z x + p x * z' x) * (z x ^ 2 + δ ^ 2) - p x * z x * (2 * z x * z' x)) /
      (z x ^ 2 + δ ^ 2) ^ 2
  let I : ℝ → ℝ → ℝ := fun δ x =>
    f x ^ 2 * ((W x * z x ^ 4 - δ ^ 2 * (p' x * z x + p x * z' x)) / (z x ^ 2 + δ ^ 2) ^ 2)
  have hden : ∀ δ : ℝ, 0 < δ → ∀ x, 0 < z x ^ 2 + δ ^ 2 := fun δ hδ x => by positivity
  have hρ : ∀ δ : ℝ, 0 < δ → ∀ x ∈ Icc A B, HasDerivAt (ρ δ) (ρ' δ x) x := by
    intro δ hδ x hx
    have h1 := (hp x hx).mul (hz x hx)
    have h2 := ((hz x hx).pow 2).add_const (δ ^ 2)
    refine (h1.div h2 (hden δ hδ x).ne').congr_deriv ?_
    simp [ρ']
  have hρ'c : ∀ δ : ℝ, 0 < δ → ContinuousOn (ρ' δ) (Icc A B) := by
    intro δ hδ
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ => (pow_pos (hden δ hδ x) 2).ne'
  have hIc : ∀ δ : ℝ, 0 < δ → ContinuousOn (I δ) (Icc A B) := by
    intro δ hδ
    refine (hfc.pow 2).mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun x _ => (pow_pos (hden δ hδ x) 2).ne')
  have hstep : ∀ δ : ℝ, 0 < δ →
      (∫ x in A..B, I δ x) + (f B ^ 2 * ρ δ B - f A ^ 2 * ρ δ A) ≤ ∫ x in A..B, deriv f x ^ 2 := by
    intro δ hδ
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hρ'c δ hδ)
    have hρL : LipschitzOnWith (Real.toNNReal M) (ρ δ) (Icc A B) := by
      refine (convex_Icc A B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x hx => (hρ δ hδ x hx).hasDerivWithinAt) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM x hx).trans (Real.le_coe_toNNReal M)
    have hρAC : AbsolutelyContinuousOnInterval (ρ δ) A B :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal M) (by rwa [hu])
    have hgAC := (hfAC.fun_mul hfAC).fun_mul hρAC
    have hFTC := hgAC.integral_deriv_eq_sub
    have hbd : f B * f B * ρ δ B - f A * f A * ρ δ A = f B ^ 2 * ρ δ B - f A ^ 2 * ρ δ A := by ring
    rw [← hbd, ← hFTC, ← intervalIntegral.integral_add
      ((hIc δ hδ).intervalIntegrable_of_Icc hAB) hgAC.intervalIntegrable_deriv]
    refine intervalIntegral.integral_mono_ae_restrict hAB
      (((hIc δ hδ).intervalIntegrable_of_Icc hAB).add hgAC.intervalIntegrable_deriv)
      (LipschitzOnWith.intervalIntegrable_deriv_sq hAB hf) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hfAC.ae_differentiableAt] with x hx hxI
    have hfd := (hx (by rwa [hu])).hasDerivAt
    have hgd := (hfd.mul hfd).mul (hρ δ hδ x hxI)
    have hgd' : deriv (fun x => f x * f x * ρ δ x) x =
        (deriv f x * f x + f x * deriv f x) * ρ δ x + f x * f x * ρ' δ x := hgd.deriv
    rw [hgd']
    have hd := hden δ hδ x
    have hr := hric x hxI
    have hkey : I δ x + f x ^ 2 * (ρ' δ x + ρ δ x ^ 2) ≤ 0 := by
      have heq : I δ x + f x ^ 2 * (ρ' δ x + ρ δ x ^ 2) =
          f x ^ 2 * (z x ^ 2 * (W x * z x ^ 2 + (p' x * z x - p x * z' x + p x ^ 2)) /
            (z x ^ 2 + δ ^ 2) ^ 2) := by
        simp only [I, ρ, ρ']
        field_simp
        ring
      rw [heq]
      refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (sq_nonneg _))
    nlinarith [sq_nonneg (deriv f x - f x * ρ δ x)]
  -- the limit `δ → 0`
  have hlimI : Tendsto (fun δ => ∫ x in A..B, I δ x) (𝓝[>] 0) (𝓝 (∫ x in A..B, W x * f x ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => f x ^ 2 * |W x| + C ^ 2 * |p' x * z x + p x * z' x|) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [uIoc_of_le hAB]
      exact ((hIc δ hδ).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hAB] at hx
      have hxI := Ioc_subset_Icc_self hx
      have hd := hden δ hδ x
      have hd2 : 0 < (z x ^ 2 + δ ^ 2) ^ 2 := pow_pos hd 2
      have hfz : f x ^ 2 ≤ C ^ 2 * z x ^ 2 := by
        have := hC x hxI
        have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        rwa [sq_abs, mul_pow, sq_abs] at h2
      set Q := p' x * z x + p x * z' x with hQ
      have h1 : f x ^ 2 * (|W x| * z x ^ 4) ≤ f x ^ 2 * |W x| * (z x ^ 2 + δ ^ 2) ^ 2 := by
        have : z x ^ 4 ≤ (z x ^ 2 + δ ^ 2) ^ 2 := by nlinarith [sq_nonneg (z x), sq_nonneg δ]
        calc f x ^ 2 * (|W x| * z x ^ 4) = f x ^ 2 * |W x| * z x ^ 4 := by ring
          _ ≤ _ := by gcongr
      have h2 : f x ^ 2 * (δ ^ 2 * |Q|) ≤ C ^ 2 * |Q| * (z x ^ 2 + δ ^ 2) ^ 2 := by
        have h3 : z x ^ 2 * δ ^ 2 ≤ (z x ^ 2 + δ ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (z x ^ 2), sq_nonneg (δ ^ 2), mul_nonneg (sq_nonneg (z x)) (sq_nonneg δ)]
        calc f x ^ 2 * (δ ^ 2 * |Q|) ≤ C ^ 2 * z x ^ 2 * (δ ^ 2 * |Q|) := by gcongr
          _ = C ^ 2 * |Q| * (z x ^ 2 * δ ^ 2) := by ring
          _ ≤ _ := by gcongr
      simp only [I, Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg (sq_nonneg (f x)), abs_div, abs_of_pos hd2, mul_div_assoc',
        div_le_iff₀ hd2]
      have h4 : |W x * z x ^ 4 - δ ^ 2 * Q| ≤ |W x| * z x ^ 4 + δ ^ 2 * |Q| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_nonneg (by positivity : 0 ≤ z x ^ 4)]
      calc f x ^ 2 * |W x * z x ^ 4 - δ ^ 2 * Q| ≤ f x ^ 2 * (|W x| * z x ^ 4 + δ ^ 2 * |Q|) := by
            gcongr
        _ = f x ^ 2 * (|W x| * z x ^ 4) + f x ^ 2 * (δ ^ 2 * |Q|) := by ring
        _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
    · refine ContinuousOn.intervalIntegrable_of_Icc hAB ?_
      exact ((hfc.pow 2).mul hW.abs).add (continuousOn_const.mul
        ((hp'c.mul hzc).add (hpc.mul hz'c)).abs)
    · refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hAB] at hx
      have hxI := Ioc_subset_Icc_self hx
      by_cases h0 : z x = 0
      · have : f x = 0 := (hnode x hxI h0).1
        simp [I, this]
      · have hc : ContinuousAt (fun δ => I δ x) 0 := by
          refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
          simp [h0]
        have h0' : I 0 x = W x * f x ^ 2 := by
          simp only [I]
          field_simp
          ring
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [h0'] at this
  have hlimb : ∀ x ∈ Icc A B, Tendsto (fun δ => f x ^ 2 * ρ δ x) (𝓝[>] 0)
      (𝓝 (f x ^ 2 * (p x / z x))) := by
    intro x hxI
    by_cases h0 : z x = 0
    · have : f x = 0 := (hnode x hxI h0).1
      simp [this]
    · have hc : ContinuousAt (fun δ => f x ^ 2 * ρ δ x) 0 := by
        refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
        simp [h0]
      have h0' : f x ^ 2 * ρ 0 x = f x ^ 2 * (p x / z x) := by
        simp only [ρ]
        field_simp
        ring
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [h0'] at this
  refine le_of_tendsto (hlimI.add ((hlimb B (right_mem_Icc.mpr hAB)).sub
    (hlimb A (left_mem_Icc.mpr hAB)))) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ using hstep δ hδ

end IsingParticleCounting
