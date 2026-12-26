-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.RowBasis
public import IsingParticleCounting.Proofs.GlobalMarkov
public import IsingParticleCounting.Proofs.Spectral

@[expose] public section

/-!
# The semigroup of the rows

By the Markov property of the rows `transfer (m + n) = transfer m ∘ transfer n`, so `transfer n = (transfer 1) ^ n`. The constant function
is invariant.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

theorem law_plusState (hu : 0 ≤ u) (R : ℕ) : PlusState (law u R) := by
  obtain ⟨μ, hμ, h⟩ := exists_law hu R
  rw [h]
  exact plusState_of_isLimit (betaR_nonneg R) (field_nonneg hu R) hμ

/-- The sites of `I` in the row at the time `n`. -/
def rowSites (n : ℤ) (I : Finset ℤ) : Finset Site := I.map ⟨fun i => ((i, n) : Site), fun _ _ h => (Prod.mk.inj h).1⟩

theorem mem_rowSites {n : ℤ} {I : Finset ℤ} {x : Site} : x ∈ rowSites n I ↔ x.1 ∈ I ∧ x.2 = n := by
  simp only [rowSites, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨x.1, h1, rfl⟩

/-- The configuration that has the row `ξ` at all times. -/
def allRows (ξ : ℤ → Bool) : Config := fun x => ξ x.1

theorem rowAt_preimage_cyl (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) : rowAt n ⁻¹' cyl I ξ = cyl (rowSites n I) (allRows ξ) := by
  ext σ
  simp only [Set.mem_preimage, mem_cyl, mem_rowSites, rowAt, allRows]
  constructor
  · rintro h ⟨i, j⟩ ⟨hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h (i, n) ⟨hi, rfl⟩

/-- The indicator of an assignment on `I` in the row at the time `n`. -/
noncomputable def cellInd (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) : Config → ℝ :=
  (cyl (rowSites n I) (allRows ξ)).indicator fun _ => 1

theorem dependsOn_cellInd (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) : DependsOn (cellInd n I ξ) (rowSites n I : Set Site) :=
  dependsOn_indicator_cyl _ _

theorem cellInd_nonneg (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) (σ : Config) : 0 ≤ cellInd n I ξ σ :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) σ

theorem cellInd_le_one (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) (σ : Config) : cellInd n I ξ σ ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) σ

theorem coeFn_readRow_cellVec (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    readRow u R n (cellVec u R I ξ) =ᵐ[law u R] fun σ => ((cellNorm u R I ξ * cellInd n I ξ σ : ℝ) : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  have h1 : cellVec u R I ξ =ᵐ[rowLaw u R] (cyl I ξ).indicator fun _ => ((cellNorm u R I ξ : ℝ) : ℂ) := by
    rw [cellVec_eq hu]
    exact indicatorConstLp_coeFn
  filter_upwards [coeFn_readRow hu R n (cellVec u R I ξ), (measurePreserving_rowAt hu R n).quasiMeasurePreserving.ae h1] with σ h2 h3
  rw [h2, h3, cellInd, ← rowAt_preimage_cyl]
  by_cases hσ : rowAt n σ ∈ cyl I ξ
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (show σ ∈ rowAt n ⁻¹' cyl I ξ from hσ), mul_one]
  · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem (show σ ∉ rowAt n ⁻¹' cyl I ξ from hσ), mul_zero, Complex.ofReal_zero]

theorem inner_readRow_cellVec (hu : 0 ≤ u) (R : ℕ) (m n : ℤ) (I J : Finset ℤ) (ξ η : ℤ → Bool) :
    ⟪readRow u R m (cellVec u R I ξ), readRow u R n (cellVec u R J η)⟫_ℂ =
      ((cellNorm u R I ξ * cellNorm u R J η * ∫ σ, cellInd m I ξ σ * cellInd n J η σ ∂(law u R) : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow_cellVec hu R m I ξ, coeFn_readRow_cellVec hu R n J η] with σ h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, Complex.conj_ofReal]
  push_cast
  ring

/-- The assignments on `N` in the row at time zero divide the space of configurations. -/
theorem sum_setIntegral_cells (hu : 0 ≤ u) (R : ℕ) (N : Finset ℤ) {φ : Config → ℝ} (hφ : Integrable φ (law u R)) :
    ∑ ζ : N → Bool, ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), φ σ ∂(law u R) = ∫ σ, φ σ ∂(law u R) := by
  have hU : (⋃ ζ : N → Bool, cyl (rowSites 0 N) (allRows (extendOff N ζ))) = Set.univ := by
    refine Set.eq_univ_of_forall fun σ => Set.mem_iUnion.2 ⟨fun i => σ (i, 0), ?_⟩
    rw [← rowAt_preimage_cyl]
    exact mem_cyl_extendOff.2 rfl
  have hd : Pairwise (Function.onFun Disjoint fun ζ : N → Bool => cyl (rowSites 0 N) (allRows (extendOff N ζ))) := by
    intro ζ ζ' hne
    refine Set.disjoint_left.2 fun σ h1 h2 => hne ?_
    change σ ∈ cyl (rowSites 0 N) _ at h1 h2
    rw [← rowAt_preimage_cyl] at h1 h2
    exact (mem_cyl_extendOff.1 h1).symm.trans (mem_cyl_extendOff.1 h2)
  have h1 := integral_iUnion (f := φ) (μ := law u R) (fun ζ : N → Bool => measurableSet_cyl (rowSites 0 N) (allRows (extendOff N ζ))) hd
    hφ.integrableOn
  rw [hU, setIntegral_univ, tsum_fintype] at h1
  exact h1.symm

theorem rowLaw_cyl_eq (hu : 0 ≤ u) (R : ℕ) (N : Finset ℤ) (ζ : ℤ → Bool) :
    (rowLaw u R).real (cyl N ζ) = pr (law u R) (rowSites 0 N) (allRows ζ) := by
  rw [pr, ← rowAt_preimage_cyl, measureReal_def, measureReal_def,
    (measurePreserving_rowAt hu R 0).measure_preimage (measurableSet_cyl N ζ).nullMeasurableSet]

/-- The scalar product of the parts of two cell vectors in the functions of the spins on `N` at time zero. -/
theorem inner_rowExp_cells (hu : 0 ≤ u) (R : ℕ) (m n : ℤ) (I J N : Finset ℤ) (ξ η : ℤ → Bool) :
    ⟪rowExp u R N ((ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R m (cellVec u R I ξ))),
        (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R n (cellVec u R J η))⟫_ℂ =
      ((cellNorm u R I ξ * cellNorm u R J η * ∫ σ, cex (law u R) (rowSites 0 N) σ (cellInd m I ξ) *
        cex (law u R) (rowSites 0 N) σ (cellInd n J η) ∂(law u R) : ℝ) : ℂ) := by
  classical
  have hfkg := law_fkg hu R
  have := hfkg.prob
  have hset : ∀ (k : ℤ) (K : Finset ℤ) (χ ζ : ℤ → Bool), ∫ σ, cellInd 0 N ζ σ * cellInd k K χ σ ∂(law u R) =
      ∫ σ in cyl (rowSites 0 N) (allRows ζ), cellInd k K χ σ ∂(law u R) := by
    intro k K χ ζ
    rw [← integral_indicator (measurableSet_cyl _ _)]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    by_cases hσ : σ ∈ cyl (rowSites 0 N) (allRows ζ) <;> simp [cellInd, hσ]
  have hin : ∀ (k : ℤ) (K : Finset ℤ) (χ ζ : ℤ → Bool),
      ⟪cellVec u R N ζ, (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R k (cellVec u R K χ))⟫_ℂ =
        ((cellNorm u R N ζ * cellNorm u R K χ * ∫ σ in cyl (rowSites 0 N) (allRows ζ), cellInd k K χ σ ∂(law u R) : ℝ) : ℂ) := by
    intro k K χ ζ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_readRow_cellVec hu, hset]
  have hint : Integrable (fun σ => cex (law u R) (rowSites 0 N) σ (cellInd m I ξ) * cex (law u R) (rowSites 0 N) σ (cellInd n J η)) (law u R) :=
    integrable_of_dependsOn (law u R) (A := rowSites 0 N) (dependsOn_op₂ (· * ·) (dependsOn_cex _ _ _) (dependsOn_cex _ _ _))
  rw [rowExp_eq_sum hu, sum_inner, ← sum_setIntegral_cells hu R N hint, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [inner_smul_left, hin, hin, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  have h1 : ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cex (law u R) (rowSites 0 N) σ (cellInd m I ξ) *
      cex (law u R) (rowSites 0 N) σ (cellInd n J η) ∂(law u R) =
      ∫ _σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cex (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) (cellInd m I ξ) *
      cex (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) (cellInd n J η) ∂(law u R) :=
    setIntegral_congr_fun (measurableSet_cyl _ _) fun σ hσ => by
      rw [cex_congr_left _ (fun x hx => hσ x hx), cex_congr_left _ (fun x hx => hσ x hx)]
  have h2 := cellNorm_sq hu R N (extendOff N ζ)
  rw [rowLaw_cyl_eq hu] at h2
  have h3 := hfkg.pr_ne_zero (rowSites 0 N) (allRows (extendOff N ζ))
  rw [h1, setIntegral_const, smul_eq_mul]
  change _ = _ * (pr (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) * _)
  simp only [cex]
  generalize ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cellInd m I ξ σ ∂(law u R) = a
  generalize ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cellInd n J η σ ∂(law u R) = b
  generalize pr (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) = p at h2 h3 ⊢
  generalize cellNorm u R N (extendOff N ζ) = c at h2 ⊢
  calc c * cellNorm u R I ξ * a * (c * cellNorm u R J η * b) = c * c * (cellNorm u R I ξ * cellNorm u R J η * a * b) := by ring
    _ = _ := by rw [h2]; field_simp

/-- A row before the time zero and one after it are independent given the row at time zero. -/
theorem inner_readRow_markov (hu : 0 ≤ u) (R : ℕ) {m : ℤ} (hm : m < 0) (n : ℕ) (I J : Finset ℤ) (ξ η : ℤ → Bool) :
    ⟪readRow u R m (cellVec u R I ξ), readRow u R n (cellVec u R J η)⟫_ℂ =
      ⟪(ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R m (cellVec u R I ξ)),
        (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R n (cellVec u R J η))⟫_ℂ := by
  classical
  have h1 := tendsto_integral_cex_mul_cex_of_local (D := {x : Site | x.2 < 0}) (S := {x : Site | x.2 = 0}) (law_fkg hu R)
    (law_markov hu R) (law_plusState hu R) (fun x y hadj hx hy => Or.inr (by
      unfold Adj at hadj
      simp only [Set.mem_ofPred_eq, not_lt] at hx hy ⊢
      have h3 := le_abs_self (y.2 - x.2)
      rw [abs_sub_comm] at h3
      have h4 := abs_nonneg (x.1 - y.1)
      omega))
    (fun x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; omega) (dependsOn_cellInd m I ξ)
    (fun x hx => by rw [mem_rowSites] at hx; simp only [Set.mem_ofPred_eq]; omega) (V := rowSites n J)
    (fun x hx => by rw [mem_rowSites] at hx; simp only [Set.mem_ofPred_eq]; omega) (dependsOn_cellInd n J η) (cellInd_nonneg n J η)
    (cellInd_le_one n J η)
  let N : Finset Site → Finset ℤ := fun Λ => (sep {x : Site | x.2 = 0} Λ).image Prod.fst
  have hN : ∀ Λ, sep {x : Site | x.2 = 0} Λ = rowSites 0 (N Λ) := fun Λ => by
    ext x
    simp only [mem_rowSites, N, Finset.mem_image, mem_sep, Set.mem_ofPred_eq]
    constructor
    · exact fun hx => ⟨⟨x, hx, rfl⟩, hx.2⟩
    · rintro ⟨⟨y, ⟨hy, hy0⟩, hyx⟩, hx0⟩
      have : y = x := Prod.ext hyx (hy0.trans hx0.symm)
      rw [← this]
      exact ⟨hy, hy0⟩
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun A => by
    filter_upwards [eventually_ge_atTop (rowSites 0 A)] with Λ hΛ i hi
    exact Finset.mem_image.2 ⟨(i, 0), mem_sep.2 ⟨hΛ (mem_rowSites.2 ⟨hi, rfl⟩), rfl⟩, rfl⟩
  have h2 := ((tendsto_rowExp hu R ((ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R m (cellVec u R I ξ)))).comp hNt).inner
    (tendsto_const_nhds (x := (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R n (cellVec u R J η)))) (𝕜 := ℂ)
  refine tendsto_nhds_unique ?_ h2
  rw [inner_readRow_cellVec hu]
  refine ((Complex.continuous_ofReal.tendsto _).comp (h1.const_mul (cellNorm u R I ξ * cellNorm u R J η))).congr fun Λ => ?_
  simp only [Function.comp_apply]
  rw [inner_rowExp_cells hu, hN Λ]

theorem transfer_eq_neg (hu : 0 ≤ u) (R n : ℕ) (f : RowSpace u R) :
    transfer u R n f = (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R (-n) f) := by
  refine ext_inner_left ℂ fun g => ?_
  rw [inner_transfer, ContinuousLinearMap.adjoint_inner_right]
  have := inner_readRow_flip hu R 0 n g f
  rw [neg_zero] at this
  exact this.symm

/-- **The semigroup property** of the rows. -/
theorem transfer_add (hu : 0 ≤ u) (R m n : ℕ) : transfer u R (m + n) = (transfer u R m).comp (transfer u R n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [transfer_zero hu, zero_add]
    rfl
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_span_cellVec hu R)) ?_
  rintro _ ⟨J, η, rfl⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_cellVec hu R fun I ξ => ?_
  rw [inner_sub_right, sub_eq_zero, ContinuousLinearMap.comp_apply, ← inner_transfer_symm hu R m, inner_transfer, transfer_eq_neg hu R m]
  have h1 := inner_readRow_shift hu R (-m) n m (cellVec u R I ξ) (cellVec u R J η)
  rw [neg_add_cancel, add_comm] at h1
  have h2 := inner_readRow_markov hu R (m := -m) (by omega) n I J ξ η
  rw [Nat.cast_add, h1, h2]
  rfl

theorem transfer_eq_pow (hu : 0 ≤ u) (R n : ℕ) : transfer u R n = transfer u R 1 ^ n := by
  induction n with
  | zero => rw [transfer_zero hu, pow_zero]
  | succ n ih => rw [transfer_add hu, ih, pow_succ]; rfl

/-! ### The vacuum -/

theorem rowVac_eq (hu : 0 ≤ u) (R : ℕ) :
    haveI := isProbabilityMeasure_rowLaw hu R
    rowVac u R = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (rowLaw u R) _) 1 := by
  have := isProbabilityMeasure_rowLaw hu R
  unfold rowVac
  rw [dite_eq_left (measure_ne_top (rowLaw u R) _)]

theorem coeFn_rowVac (hu : 0 ≤ u) (R : ℕ) : rowVac u R =ᵐ[rowLaw u R] fun _ => 1 := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [rowVac_eq hu]
  refine indicatorConstLp_coeFn.trans (Eventually.of_forall fun σ => ?_)
  simp

theorem norm_rowVac (hu : 0 ≤ u) (R : ℕ) : ‖rowVac u R‖ = 1 := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [rowVac_eq hu, norm_indicatorConstLp (by simp) (by simp)]
  simp

theorem inner_rowVac (hu : 0 ≤ u) (R : ℕ) (f : RowSpace u R) : ⟪rowVac u R, f⟫_ℂ = ∫ x, f x ∂(rowLaw u R) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rowVac hu R] with σ h1
  rw [h1]
  simp

theorem transfer_rowVac (hu : 0 ≤ u) (R n : ℕ) : transfer u R n (rowVac u R) = rowVac u R := by
  have hread : ∀ k : ℤ, readRow u R k (rowVac u R) =ᵐ[law u R] fun _ => 1 := fun k => by
    filter_upwards [coeFn_readRow hu R k (rowVac u R), (measurePreserving_rowAt hu R k).quasiMeasurePreserving.ae (coeFn_rowVac hu R)]
      with σ h1 h2
    rw [h1, h2]
  have h1 : readRow u R n (rowVac u R) = readRow u R 0 (rowVac u R) := Lp.ext ((hread n).trans (hread 0).symm)
  refine ext_inner_left ℂ fun g => ?_
  rw [inner_transfer, h1, inner_readRow hu]

end IsingParticleCounting
