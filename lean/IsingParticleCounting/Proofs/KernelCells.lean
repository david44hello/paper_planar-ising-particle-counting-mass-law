-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.RowLow

@[expose] public section

/-!
# The indicators of the assignments on a finite set of a row

`cellOne u R I ξ` is the indicator of the assignment `ξ` on `I` as a vector of the Hilbert space of a row, without normalization, and
`cellPr u R I ξ` is its probability. Scalar products of two of them, read in two rows, are joint probabilities.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The probability of the assignment `ξ` on `I` in a row. -/
noncomputable def cellPr (u : ℝ) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : ℝ := (rowLaw u R).real (cyl I ξ)

theorem cellPr_pos (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : 0 < cellPr u R I ξ := rowLaw_cyl_pos hu R I ξ

theorem cellPr_eq (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    cellPr u R I ξ = (law u R).real (rowAt n ⁻¹' cyl I ξ) := by
  rw [cellPr, measureReal_def, measureReal_def,
    (measurePreserving_rowAt hu R n).measure_preimage (measurableSet_cyl I ξ).nullMeasurableSet]

theorem cellPr_congr {I : Finset ℤ} {ξ η : ℤ → Bool} (h : ∀ x ∈ I, ξ x = η x) : cellPr u R I ξ = cellPr u R I η := by
  rw [cellPr, cellPr, cyl_congr h]

/-- The indicator of the assignment `ξ` on `I`. -/
noncomputable def cellOne (u : ℝ) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : RowSpace u R :=
  ((cellNorm u R I ξ : ℝ) : ℂ)⁻¹ • cellVec u R I ξ

theorem cellNorm_ne_zero (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : ((cellNorm u R I ξ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (cellNorm_pos hu R I ξ).ne'

theorem cellVec_eq_smul (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    cellVec u R I ξ = ((cellNorm u R I ξ : ℝ) : ℂ) • cellOne u R I ξ := by
  rw [cellOne, smul_inv_smul₀ (cellNorm_ne_zero hu R I ξ)]

theorem coeFn_cellOne (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    cellOne u R I ξ =ᵐ[rowLaw u R] (cyl I ξ).indicator fun _ => 1 := by
  have := isProbabilityMeasure_rowLaw hu R
  have h1 : cellVec u R I ξ =ᵐ[rowLaw u R] (cyl I ξ).indicator fun _ => ((cellNorm u R I ξ : ℝ) : ℂ) := by
    rw [cellVec_eq hu]
    exact indicatorConstLp_coeFn
  filter_upwards [h1, Lp.coeFn_smul (((cellNorm u R I ξ : ℝ) : ℂ)⁻¹) (cellVec u R I ξ)] with x h2 h3
  rw [cellOne, h3, Pi.smul_apply, h2]
  by_cases hx : x ∈ cyl I ξ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, inv_mul_cancel₀ (cellNorm_ne_zero hu R I ξ)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]

theorem inner_cellOne (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) (f : RowSpace u R) :
    ⟪cellOne u R I ξ, f⟫_ℂ = ∫ x in cyl I ξ, f x ∂(rowLaw u R) := by
  rw [cellOne, inner_smul_left, inner_cellVec hu, map_inv₀, Complex.conj_ofReal, inv_mul_cancel_left₀ (cellNorm_ne_zero hu R I ξ)]

theorem coeFn_readRow_cellOne (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    readRow u R n (cellOne u R I ξ) =ᵐ[law u R] (rowAt n ⁻¹' cyl I ξ).indicator fun _ => 1 := by
  filter_upwards [coeFn_readRow hu R n (cellOne u R I ξ), (measurePreserving_rowAt hu R n).quasiMeasurePreserving.ae (coeFn_cellOne hu R I ξ)]
    with σ h1 h2
  rw [h1, h2]
  rfl

/-- The mean of a function of the row at the time `n` on a cell of the row at the time `m`. -/
theorem inner_readRow_cellOne (hu : 0 ≤ u) (R : ℕ) (m n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) (f : RowSpace u R) :
    ⟪readRow u R m (cellOne u R I ξ), readRow u R n f⟫_ℂ = ∫ σ in rowAt m ⁻¹' cyl I ξ, f (rowAt n σ) ∂(law u R) := by
  have hm : MeasurableSet (rowAt m ⁻¹' cyl I ξ) := measurable_rowAt m (measurableSet_cyl I ξ)
  rw [L2.inner_def, ← integral_indicator hm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow_cellOne hu R m I ξ, coeFn_readRow hu R n f] with σ h1 h2
  rw [h1, h2]
  by_cases hσ : σ ∈ rowAt m ⁻¹' cyl I ξ
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]; simp
  · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ]; simp

theorem inner_readRow_cellOne_cellOne (hu : 0 ≤ u) (R : ℕ) (m n : ℤ) (I J : Finset ℤ) (ξ η : ℤ → Bool) :
    ⟪readRow u R m (cellOne u R I ξ), readRow u R n (cellOne u R J η)⟫_ℂ =
      (((law u R).real (rowAt m ⁻¹' cyl I ξ ∩ rowAt n ⁻¹' cyl J η) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_law hu R
  have hm : MeasurableSet (rowAt m ⁻¹' cyl I ξ) := measurable_rowAt m (measurableSet_cyl I ξ)
  have hn : MeasurableSet (rowAt n ⁻¹' cyl J η) := measurable_rowAt n (measurableSet_cyl J η)
  rw [inner_readRow_cellOne hu]
  have h1 : ∫ σ in rowAt m ⁻¹' cyl I ξ, cellOne u R J η (rowAt n σ) ∂(law u R) =
      ∫ σ in rowAt m ⁻¹' cyl I ξ, (rowAt n ⁻¹' cyl J η).indicator (fun _ => (1 : ℂ)) σ ∂(law u R) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [(measurePreserving_rowAt hu R n).quasiMeasurePreserving.ae (coeFn_cellOne hu R J η)] with σ h1
    rw [h1]
    rfl
  rw [h1, setIntegral_indicator hn, setIntegral_const, Complex.real_smul, mul_one]

theorem inner_cellOne_cellOne (hu : 0 ≤ u) (R : ℕ) (I J : Finset ℤ) (ξ η : ℤ → Bool) :
    ⟪cellOne u R I ξ, cellOne u R J η⟫_ℂ = (((rowLaw u R).real (cyl I ξ ∩ cyl J η) : ℝ) : ℂ) := by
  rw [← inner_readRow hu R 0, inner_readRow_cellOne_cellOne hu, ← Set.preimage_inter, measureReal_def, measureReal_def,
    (measurePreserving_rowAt hu R 0).measure_preimage ((measurableSet_cyl I ξ).inter (measurableSet_cyl J η)).nullMeasurableSet]

theorem norm_cellOne_sq (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : ‖cellOne u R I ξ‖ ^ 2 = cellPr u R I ξ := by
  have h1 := inner_cellOne_cellOne hu R I I ξ ξ
  have h2 : ((‖cellOne u R I ξ‖ ^ 2 : ℝ) : ℂ) = ⟪cellOne u R I ξ, cellOne u R I ξ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [Set.inter_self] at h1
  exact Complex.ofReal_injective (h2.trans h1)

/-- The conditional expectation in terms of the means on the cells. -/
theorem rowExp_eq_sum_cellOne (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (f : RowSpace u R) :
    rowExp u R I f = ∑ η : I → Bool, (⟪cellOne u R I (extendOff I η), f⟫_ℂ / (cellPr u R I (extendOff I η) : ℂ)) •
      cellOne u R I (extendOff I η) := by
  rw [rowExp_eq_sum hu]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [cellVec_eq_smul hu, inner_smul_left, Complex.conj_ofReal, smul_smul]
  congr 1
  have h1 := cellNorm_sq hu R I (extendOff I η)
  rw [div_eq_mul_inv, cellPr, ← Complex.ofReal_inv, ← h1]
  push_cast
  ring

theorem hsSq_eq_cellOne (hu : 0 ≤ u) (R : ℕ) (T : RowSpace u R →L[ℂ] RowSpace u R) (I : Finset ℤ) :
    hsSq u R T I = ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ * ‖T (cellOne u R I (extendOff I η))‖ ^ 2 := by
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [cellVec_eq_smul hu, map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (cellNorm_pos hu R I _).le, pow_two,
    cellNorm_sq hu]
  rfl

theorem sum_cellPr (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) : ∑ η : I → Bool, cellPr u R I (extendOff I η) = 1 := sum_rowLaw_cells hu R I

/-! ### The kernel of the semigroup at a cell -/

/-- For every event `A` of the row at time zero and every assignment `ξ` on `I` at the time `n`, the joint probability is at most twice
the product of the probabilities. -/
def PairBound (u : ℝ) (R n : ℕ) (I : Finset ℤ) : Prop :=
  ∀ (ξ : ℤ → Bool) (A : Set (ℤ → Bool)), MeasurableSet A →
    (law u R).real (rowAt 0 ⁻¹' A ∩ rowAt n ⁻¹' cyl I ξ) ≤ 2 * cellPr u R I ξ * (rowLaw u R).real A

theorem setIntegral_transfer_cellOne (hu : 0 ≤ u) (R n : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) {A : Set (ℤ → Bool)} (hA : MeasurableSet A) :
    ∫ x in A, transfer u R n (cellOne u R I ξ) x ∂(rowLaw u R) =
      (((law u R).real (rowAt 0 ⁻¹' A ∩ rowAt n ⁻¹' cyl I ξ) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  have := isProbabilityMeasure_law hu R
  have h1 := L2.inner_indicatorConstLp_one (𝕜 := ℂ) hA (measure_ne_top (rowLaw u R) A) (transfer u R n (cellOne u R I ξ))
  rw [← h1, inner_transfer, L2.inner_def]
  have hA' : MeasurableSet (rowAt 0 ⁻¹' A) := measurable_rowAt 0 hA
  have hn : MeasurableSet (rowAt n ⁻¹' cyl I ξ) := measurable_rowAt n (measurableSet_cyl I ξ)
  have h2 : ∀ᵐ σ ∂(law u R), readRow u R 0 (indicatorConstLp 2 hA (measure_ne_top (rowLaw u R) A) (1 : ℂ)) σ =
      (rowAt 0 ⁻¹' A).indicator (fun _ => 1) σ := by
    filter_upwards [coeFn_readRow hu R 0 (indicatorConstLp 2 hA (measure_ne_top (rowLaw u R) A) (1 : ℂ)),
      (measurePreserving_rowAt hu R 0).quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hA)
        (hμs := measure_ne_top (rowLaw u R) A) (c := (1 : ℂ)))] with σ h1 h2
    rw [h1, h2]
    rfl
  have h3 : ∫ σ, ((rowAt 0 ⁻¹' A ∩ rowAt n ⁻¹' cyl I ξ).indicator (fun _ => (1 : ℂ)) σ) ∂(law u R) =
      (((law u R).real (rowAt 0 ⁻¹' A ∩ rowAt n ⁻¹' cyl I ξ) : ℝ) : ℂ) := by
    rw [integral_indicator_const _ (hA'.inter hn), Complex.real_smul, mul_one]
  rw [← h3]
  refine integral_congr_ae ?_
  filter_upwards [h2, coeFn_readRow_cellOne hu R n I ξ] with σ h4 h5
  rw [h4, h5]
  by_cases hσ : σ ∈ rowAt 0 ⁻¹' A <;> by_cases hσ' : σ ∈ rowAt n ⁻¹' cyl I ξ <;> simp [Set.indicator, hσ, hσ', Set.mem_inter_iff]

/-- The density of the row at time zero, given the assignment `ξ` on `I` at the time `n`, has a version between `0` and `2`. -/
theorem exists_cellKernel (hu : 0 ≤ u) (R n : ℕ) (I : Finset ℤ) (hP : PairBound u R n I) (ξ : ℤ → Bool) :
    ∃ k : (ℤ → Bool) → ℝ, Measurable k ∧ (∀ x, 0 ≤ k x ∧ k x ≤ 2) ∧
      ∀ᵐ x ∂(rowLaw u R), transfer u R n (cellOne u R I ξ) x = ((cellPr u R I ξ * k x : ℝ) : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  set g := transfer u R n (cellOne u R I ξ) with hg
  have hp := cellPr_pos hu R I ξ
  have hgm : Measurable (g : (ℤ → Bool) → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hint : Integrable (fun x => g x) (rowLaw u R) := (Lp.memLp g).integrable one_le_two
  have hre : Integrable (fun x => (g x).re) (rowLaw u R) := hint.re
  have him : Integrable (fun x => (g x).im) (rowLaw u R) := hint.im
  have hset : ∀ A, MeasurableSet A → ∫ x in A, (g x).re ∂(rowLaw u R) = (law u R).real (rowAt 0 ⁻¹' A ∩ rowAt n ⁻¹' cyl I ξ) ∧
      ∫ x in A, (g x).im ∂(rowLaw u R) = 0 := fun A hA => by
    have h1 := setIntegral_transfer_cellOne hu R n I ξ hA
    have h2 := integral_re_add_im (𝕜 := ℂ) (hint.integrableOn (s := A))
    rw [h1] at h2
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp at h3 h4
    exact ⟨h3, h4⟩
  have h0 : ∀ᵐ x ∂(rowLaw u R), 0 ≤ (g x).re :=
    ae_nonneg_of_forall_setIntegral_nonneg hre fun A hA _ => by rw [(hset A hA).1]; exact measureReal_nonneg
  have h1 : ∀ᵐ x ∂(rowLaw u R), (g x).re ≤ 2 * cellPr u R I ξ :=
    ae_le_of_forall_setIntegral_le hre (integrable_const _) fun A hA _ => by
      rw [(hset A hA).1, setIntegral_const, smul_eq_mul, mul_comm]
      exact hP ξ A hA
  have h2 : ∀ᵐ x ∂(rowLaw u R), (g x).im = 0 :=
    him.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => (hset A hA).2
  refine ⟨fun x => max 0 (min 2 ((g x).re / cellPr u R I ξ)), ?_, fun x => ⟨le_max_left _ _, max_le zero_le_two (min_le_left _ _)⟩, ?_⟩
  · exact measurable_const.max (measurable_const.min ((Complex.measurable_re.comp hgm).div_const _))
  · filter_upwards [h0, h1, h2] with x a0 a1 a2
    rw [min_eq_right ((div_le_iff₀ hp).2 a1), max_eq_right (div_nonneg a0 hp.le), mul_div_cancel₀ _ hp.ne']
    exact Complex.ext (by simp) (by simp [a2])

end IsingParticleCounting
