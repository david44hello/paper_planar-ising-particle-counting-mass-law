-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.RowLimit

@[expose] public section

/-!
# The Hilbert space of a row

Reading a function of a row at the time `n` is an isometry, and the normalized indicators of the assignments on a finite set `I` of a row
are an orthonormal basis of the functions of the spins on `I`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

theorem betaR_nonneg (R : ℕ) : 0 ≤ betaR R := by
  unfold betaR
  have := betaC_pos
  positivity

theorem field_nonneg (hu : 0 ≤ u) (R : ℕ) : 0 ≤ u * (R : ℝ) ^ (-(15 / 8 : ℝ)) := by positivity

theorem exists_law (hu : 0 ≤ u) (R : ℕ) : ∃ μ : ProbabilityMeasure Config,
    LatticeGibbs.IsLimit (nnCoupling (betaR R)) .plus (fun _ => u * (R : ℝ) ^ (-(15 / 8 : ℝ))) μ ∧ law u R = (μ : Measure Config) :=
  isLimit_plusLaw (betaR_nonneg R) (field_nonneg hu R)

theorem law_fkg (hu : 0 ≤ u) (R : ℕ) : FKGLaw (law u R) := by
  obtain ⟨μ, hμ, h⟩ := exists_law hu R
  rw [h]
  exact fkgLaw_of_isLimit (betaR_nonneg R) (field_nonneg hu R) hμ

theorem law_markov (hu : 0 ≤ u) (R : ℕ) : MarkovLaw (law u R) := by
  obtain ⟨μ, hμ, h⟩ := exists_law hu R
  rw [h]
  exact markovLaw_of_isLimit hμ

theorem law_symm (hu : 0 ≤ u) (R : ℕ) (e : Site ≃ Site) (he : ∀ x y, Adj (e x) (e y) ↔ Adj x y) :
    MeasurePreserving (fun (σ : Config) x => σ (e x)) (law u R) (law u R) := by
  obtain ⟨μ, hμ, h⟩ := exists_law hu R
  rw [h]
  exact measurePreserving_of_isLimit hμ e he

/-- The translation of the time by `n`. -/
def timeShift (n : ℤ) : Site ≃ Site := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight n)

/-- The translation of the space by `n`. -/
def spaceShift (n : ℤ) : Site ≃ Site := Equiv.prodCongr (Equiv.addRight n) (Equiv.refl ℤ)

/-- The reflection of the time. -/
def timeFlip : Site ≃ Site := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)

theorem adj_timeShift (n : ℤ) (x y : Site) : Adj (timeShift n x) (timeShift n y) ↔ Adj x y := by
  simp [Adj, timeShift]

theorem adj_spaceShift (n : ℤ) (x y : Site) : Adj (spaceShift n x) (spaceShift n y) ↔ Adj x y := by
  simp [Adj, spaceShift]

theorem adj_timeFlip (x y : Site) : Adj (timeFlip x) (timeFlip y) ↔ Adj x y := by
  have : |-x.2 - -y.2| = |x.2 - y.2| := by rw [← abs_neg]; congr 1; ring
  change |x.1 - y.1| + |-x.2 - -y.2| = 1 ↔ _
  rw [this]
  rfl

theorem measurable_rowAt (n : ℤ) : Measurable (rowAt n) := measurable_pi_iff.2 fun i => measurable_pi_apply (i, n)

/-- Every row has the law `π_R`. -/
theorem measurePreserving_rowAt (hu : 0 ≤ u) (R : ℕ) (n : ℤ) : MeasurePreserving (rowAt n) (law u R) (rowLaw u R) := by
  have h0 : MeasurePreserving (rowAt 0) (law u R) (rowLaw u R) := ⟨measurable_rowAt 0, rfl⟩
  have h1 := h0.comp (law_symm hu R (timeShift n) (adj_timeShift n))
  have : rowAt 0 ∘ (fun (σ : Config) x => σ (timeShift n x)) = rowAt n := by
    funext σ i
    simp [rowAt, timeShift]
  rwa [this] at h1

theorem isProbabilityMeasure_law (hu : 0 ≤ u) (R : ℕ) : IsProbabilityMeasure (law u R) := (law_fkg hu R).prob

theorem isProbabilityMeasure_rowLaw (hu : 0 ≤ u) (R : ℕ) : IsProbabilityMeasure (rowLaw u R) := by
  have := isProbabilityMeasure_law hu R
  refine ⟨?_⟩
  rw [← (measurePreserving_rowAt hu R 0).map_eq, Measure.map_apply (measurable_rowAt 0) MeasurableSet.univ]
  simp

theorem readRow_eq (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (f : RowSpace u R) :
    readRow u R n f = Lp.compMeasurePreserving (rowAt n) (measurePreserving_rowAt hu R n) f := by
  unfold readRow
  rw [dite_eq_left (measurePreserving_rowAt hu R n)]
  rfl

theorem coeFn_readRow (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (f : RowSpace u R) :
    readRow u R n f =ᵐ[law u R] fun σ => f (rowAt n σ) := by
  rw [readRow_eq hu R n f]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_rowAt hu R n)

theorem inner_readRow (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (f g : RowSpace u R) :
    ⟪readRow u R n f, readRow u R n g⟫_ℂ = ⟪f, g⟫_ℂ := by
  unfold readRow
  rw [dite_eq_left (measurePreserving_rowAt hu R n)]
  exact (Lp.compMeasurePreservingₗᵢ ℂ (rowAt n) (measurePreserving_rowAt hu R n)).inner_map_map f g

/-- Scalar products of two rows do not change under a translation of the time. -/
theorem inner_readRow_shift (hu : 0 ≤ u) (R : ℕ) (m n k : ℤ) (f g : RowSpace u R) :
    ⟪readRow u R (m + k) f, readRow u R (n + k) g⟫_ℂ = ⟪readRow u R m f, readRow u R n g⟫_ℂ := by
  have hs := law_symm hu R (timeShift k) (adj_timeShift k)
  have hrow : ∀ n, rowAt n ∘ (fun (σ : Config) x => σ (timeShift k x)) = rowAt (n + k) := fun n => by
    funext σ i
    simp [rowAt, timeShift]
  have hread : ∀ n (f : RowSpace u R), readRow u R (n + k) f = Lp.compMeasurePreserving _ hs (readRow u R n f) := fun n f => by
    rw [readRow_eq hu, readRow_eq hu]
    refine Eq.trans ?_ (Lp.compMeasurePreserving_comp_apply f (measurePreserving_rowAt hu R n) hs)
    congr 1
  rw [hread, hread]
  exact LinearIsometry.inner_map_map (𝕜 := ℂ) (E := Lp ℂ 2 (law u R)) (E' := Lp ℂ 2 (law u R))
    (Lp.compMeasurePreservingₗᵢ ℂ _ hs) _ _

/-- Scalar products of two rows do not change under the reflection of the time. -/
theorem inner_readRow_flip (hu : 0 ≤ u) (R : ℕ) (m n : ℤ) (f g : RowSpace u R) :
    ⟪readRow u R (-m) f, readRow u R (-n) g⟫_ℂ = ⟪readRow u R m f, readRow u R n g⟫_ℂ := by
  have hs := law_symm hu R timeFlip adj_timeFlip
  have hrow : ∀ n, rowAt n ∘ (fun (σ : Config) x => σ (timeFlip x)) = rowAt (-n) := fun n => by
    funext σ i
    simp [rowAt, timeFlip]
  have hread : ∀ n (f : RowSpace u R), readRow u R (-n) f = Lp.compMeasurePreserving _ hs (readRow u R n f) := fun n f => by
    rw [readRow_eq hu, readRow_eq hu]
    refine Eq.trans ?_ (Lp.compMeasurePreserving_comp_apply f (measurePreserving_rowAt hu R n) hs)
    congr 1
  rw [hread, hread]
  exact LinearIsometry.inner_map_map (𝕜 := ℂ) (E := Lp ℂ 2 (law u R)) (E' := Lp ℂ 2 (law u R))
    (Lp.compMeasurePreservingₗᵢ ℂ _ hs) _ _

theorem inner_transfer (n : ℕ) (f g : RowSpace u R) :
    ⟪f, transfer u R n g⟫_ℂ = ⟪readRow u R 0 f, readRow u R n g⟫_ℂ := by
  unfold transfer
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

/-- The transfer operators are symmetric. -/
theorem inner_transfer_symm (hu : 0 ≤ u) (R n : ℕ) (f g : RowSpace u R) :
    ⟪transfer u R n f, g⟫_ℂ = ⟪f, transfer u R n g⟫_ℂ := by
  rw [← inner_conj_symm, inner_transfer, inner_transfer, inner_conj_symm]
  have h1 := inner_readRow_shift hu R (-n) 0 n f g
  have h2 := inner_readRow_flip hu R n 0 f g
  rw [neg_add_cancel, zero_add] at h1
  rw [neg_zero] at h2
  rw [h1, h2]

theorem transfer_isSelfAdjoint (hu : 0 ≤ u) (R n : ℕ) : IsSelfAdjoint (transfer u R n) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => inner_transfer_symm hu R n f g

theorem transfer_zero (hu : 0 ≤ u) (R : ℕ) : transfer u R 0 = 1 := by
  refine ContinuousLinearMap.ext fun g => ext_inner_left ℂ fun f => ?_
  rw [inner_transfer]
  exact inner_readRow hu R 0 f g

theorem norm_readRow (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (f : RowSpace u R) : ‖readRow u R n f‖ = ‖f‖ := by
  rw [readRow_eq hu]
  exact Lp.norm_compMeasurePreserving f _

theorem norm_transfer_le (hu : 0 ≤ u) (R n : ℕ) (f : RowSpace u R) : ‖transfer u R n f‖ ≤ ‖f‖ := by
  have h1 : ‖transfer u R n f‖ ^ 2 ≤ ‖transfer u R n f‖ * ‖f‖ := by
    have h2 := inner_transfer (u := u) (R := R) n (transfer u R n f) f
    have h3 : ‖transfer u R n f‖ ^ 2 = ‖⟪transfer u R n f, transfer u R n f⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h3, h2]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [norm_readRow hu, norm_readRow hu]
  rcases (norm_nonneg (transfer u R n f)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg f
  · nlinarith

end IsingParticleCounting
