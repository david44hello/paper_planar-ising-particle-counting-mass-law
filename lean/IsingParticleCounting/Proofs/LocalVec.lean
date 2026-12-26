-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.RowLow

@[expose] public section

/-!
# Local functions as vectors of a row

A function `G` of finitely many spins of the plane gives the vector `latVec G = E[G | row 0]` of the Hilbert space of the row. For
functions at positive times scalar products of these vectors are expectations with a reflection, the semigroup is the translation of the
time, and translations of the space act as they should.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The indicator of an assignment on a finite set of sites. -/
noncomputable def cylInd (A : Finset Site) (ξ : Config) : Config → ℝ := (cyl A ξ).indicator fun _ => 1

theorem dependsOn_cylInd (A : Finset Site) (ξ : Config) : DependsOn (cylInd A ξ) (A : Set Site) := dependsOn_indicator_cyl A ξ

theorem cylInd_nonneg (A : Finset Site) (ξ σ : Config) : 0 ≤ cylInd A ξ σ := Set.indicator_nonneg (fun _ _ => zero_le_one) σ

theorem cylInd_le_one (A : Finset Site) (ξ σ : Config) : cylInd A ξ σ ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) σ

/-- A complex function of finitely many spins is a finite sum of indicators. -/
theorem eq_sum_cylInd {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    G = fun σ => ∑ ξ ∈ asg A, G ξ * (cylInd A ξ σ : ℂ) := by
  classical
  funext σ
  rw [Finset.sum_eq_single_of_mem _ (piecewise_mem_asg A σ)]
  · rw [cylInd, Set.indicator_of_mem (mem_cyl_piecewise A σ), Complex.ofReal_one, mul_one]
    exact hG fun x hx => mem_cyl_piecewise A σ x hx
  · intro η hη hne
    rw [cylInd, Set.indicator_of_notMem fun h => hne (eq_of_mem_cyl hη (piecewise_mem_asg A σ) h (mem_cyl_piecewise A σ)),
      Complex.ofReal_zero, mul_zero]

theorem memLp_cylInd (μ : Measure Config) [IsFiniteMeasure μ] (A : Finset Site) (ξ : Config) :
    MemLp (fun σ => (cylInd A ξ σ : ℂ)) 2 μ := by
  have h : (fun σ => (cylInd A ξ σ : ℂ)) = (cyl A ξ).indicator fun _ => (1 : ℂ) := by
    funext σ
    by_cases hσ : σ ∈ cyl A ξ <;> simp [cylInd, hσ]
  rw [h]
  exact memLp_indicator_const 2 (measurableSet_cyl A ξ).nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))

/-- A function of finitely many spins is square integrable. -/
theorem memLp_of_dependsOn (μ : Measure Config) [IsFiniteMeasure μ] {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    MemLp G 2 μ := by
  rw [eq_sum_cylInd hG]
  exact memLp_finsetSum _ fun ξ _ => (memLp_cylInd μ A ξ).const_mul (G ξ)

open Classical in
/-- `E[G | row 0]` as a vector of the Hilbert space of the row. -/
noncomputable def latVec (u : ℝ) (R : ℕ) (G : Config → ℂ) : RowSpace u R :=
  if h : MemLp G 2 (law u R) then (ContinuousLinearMap.adjoint (readRow u R 0)) (h.toLp G) else 0

theorem latVec_eq {G : Config → ℂ} (h : MemLp G 2 (law u R)) :
    latVec u R G = (ContinuousLinearMap.adjoint (readRow u R 0)) (h.toLp G) := by
  unfold latVec
  exact dite_eq_left h

theorem inner_latVec (hu : 0 ≤ u) {G : Config → ℂ} (h : MemLp G 2 (law u R)) (g : RowSpace u R) :
    ⟪g, latVec u R G⟫_ℂ = ∫ σ, star (g (rowAt 0 σ)) * G σ ∂(law u R) := by
  rw [latVec_eq h, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow hu R 0 g, h.coeFn_toLp] with σ h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  rfl

theorem norm_latVec_sq_le (hu : 0 ≤ u) {G : Config → ℂ} (h : MemLp G 2 (law u R)) :
    ‖latVec u R G‖ ^ 2 ≤ ∫ σ, ‖G σ‖ ^ 2 ∂(law u R) := by
  have h1 : ‖latVec u R G‖ ≤ ‖h.toLp G‖ := by
    have h2 : ‖latVec u R G‖ ^ 2 ≤ ‖latVec u R G‖ * ‖h.toLp G‖ := by
      have h3 : ‖latVec u R G‖ ^ 2 = ‖⟪latVec u R G, latVec u R G⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [h3]
      conv_lhs => rw [latVec_eq h, ContinuousLinearMap.adjoint_inner_right, ← latVec_eq h]
      refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_readRow hu]
    rcases (norm_nonneg (latVec u R G)).eq_or_lt with h0 | h0
    · rw [← h0]; exact norm_nonneg _
    · nlinarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  have h4 : ((‖h.toLp G‖ ^ 2 : ℝ) : ℂ) = ((∫ σ, ‖G σ‖ ^ 2 ∂(law u R) : ℝ) : ℂ) := by
    have h5 : ((‖h.toLp G‖ ^ 2 : ℝ) : ℂ) = ⟪h.toLp G, h.toLp G⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h5, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with σ h2
    rw [h2, inner_self_eq_norm_sq_to_K]
    simp
  exact Complex.ofReal_injective h4

theorem latVec_add {F G : Config → ℂ} (hF : MemLp F 2 (law u R)) (hG : MemLp G 2 (law u R)) :
    latVec u R (fun σ => F σ + G σ) = latVec u R F + latVec u R G := by
  rw [latVec_eq hF, latVec_eq hG, ← map_add, ← MemLp.toLp_add hF hG]
  exact latVec_eq (hF.add hG)

theorem latVec_const_mul (c : ℂ) {G : Config → ℂ} (hG : MemLp G 2 (law u R)) :
    latVec u R (fun σ => c * G σ) = c • latVec u R G := by
  rw [latVec_eq hG, ← map_smul, ← MemLp.toLp_const_smul c hG]
  exact latVec_eq (hG.const_smul c)

section Linear
variable (hu : 0 ≤ u)
include hu

omit hu in
theorem latVec_sum {ι : Type*} (s : Finset ι) {G : ι → Config → ℂ} (hG : ∀ i ∈ s, MemLp (G i) 2 (law u R)) :
    latVec u R (fun σ => ∑ i ∈ s, G i σ) = ∑ i ∈ s, latVec u R (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := latVec_const_mul (u := u) (R := R) 0 (G := fun _ => 0) MemLp.zero
    simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [latVec_add (hG i (Finset.mem_insert_self i s)) (memLp_finsetSum s fun j hj => hG j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hG j (Finset.mem_insert_of_mem hj)]

/-- The vector of a local function as a sum over the assignments. -/
theorem latVec_eq_sum {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    latVec u R G = ∑ ξ ∈ asg A, G ξ • latVec u R fun σ => (cylInd A ξ σ : ℂ) := by
  have := isProbabilityMeasure_law hu R
  conv_lhs => rw [eq_sum_cylInd hG]
  rw [latVec_sum _ fun ξ _ => (memLp_cylInd (law u R) A ξ).const_mul (G ξ)]
  exact Finset.sum_congr rfl fun ξ _ => latVec_const_mul _ (memLp_cylInd (law u R) A ξ)

end Linear

/-! ### The conditional expectations on the row -/

theorem inner_cellVec_latVec (hu : 0 ≤ u) (R : ℕ) (N : Finset ℤ) (ζ : ℤ → Bool) {φ : Config → ℝ} {A : Finset Site}
    (hφ : DependsOn φ (A : Set Site)) :
    ⟪cellVec u R N ζ, latVec u R fun σ => (φ σ : ℂ)⟫_ℂ =
      ((cellNorm u R N ζ * ∫ σ in cyl (rowSites 0 N) (allRows ζ), φ σ ∂(law u R) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_law hu R
  have hφ' : DependsOn (fun σ => (φ σ : ℂ)) (A : Set Site) := fun _ _ h => congrArg _ (hφ h)
  rw [latVec_eq (memLp_of_dependsOn _ hφ'), ContinuousLinearMap.adjoint_inner_right, L2.inner_def, ← integral_const_mul,
    ← integral_complex_ofReal, ← integral_indicator (measurableSet_cyl _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow_cellVec hu R 0 N ζ, (memLp_of_dependsOn (law u R) hφ').coeFn_toLp] with σ h1 h2
  rw [h1, h2]
  by_cases hσ : σ ∈ cyl (rowSites 0 N) (allRows ζ)
  · simp [cellInd, hσ, mul_comm]
  · simp [cellInd, hσ]

/-- The scalar product of the parts of two local functions in the functions of the spins on `N` at time zero. -/
theorem inner_rowExp_latVec (hu : 0 ≤ u) (R : ℕ) (N : Finset ℤ) {φ ψ : Config → ℝ} {A B : Finset Site} (hφ : DependsOn φ (A : Set Site))
    (hψ : DependsOn ψ (B : Set Site)) :
    ⟪rowExp u R N (latVec u R fun σ => (φ σ : ℂ)), latVec u R fun σ => (ψ σ : ℂ)⟫_ℂ =
      ((∫ σ, cex (law u R) (rowSites 0 N) σ φ * cex (law u R) (rowSites 0 N) σ ψ ∂(law u R) : ℝ) : ℂ) := by
  classical
  have hfkg := law_fkg hu R
  have := hfkg.prob
  have hint : Integrable (fun σ => cex (law u R) (rowSites 0 N) σ φ * cex (law u R) (rowSites 0 N) σ ψ) (law u R) :=
    integrable_of_dependsOn (law u R) (A := rowSites 0 N) (dependsOn_op₂ (· * ·) (dependsOn_cex _ _ _) (dependsOn_cex _ _ _))
  rw [rowExp_eq_sum hu, sum_inner, ← sum_setIntegral_cells hu R N hint, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [inner_smul_left, inner_cellVec_latVec hu R N _ hφ, inner_cellVec_latVec hu R N _ hψ, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  have h1 : ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cex (law u R) (rowSites 0 N) σ φ *
      cex (law u R) (rowSites 0 N) σ ψ ∂(law u R) =
      ∫ _σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), cex (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) φ *
      cex (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) ψ ∂(law u R) :=
    setIntegral_congr_fun (measurableSet_cyl _ _) fun σ hσ => by
      rw [cex_congr_left _ (fun x hx => hσ x hx), cex_congr_left _ (fun x hx => hσ x hx)]
  have h2 := cellNorm_sq hu R N (extendOff N ζ)
  rw [rowLaw_cyl_eq hu] at h2
  have h3 := hfkg.pr_ne_zero (rowSites 0 N) (allRows (extendOff N ζ))
  rw [h1, setIntegral_const, smul_eq_mul]
  change _ = pr (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) * _
  simp only [cex]
  generalize ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), φ σ ∂(law u R) = a
  generalize ∫ σ in cyl (rowSites 0 N) (allRows (extendOff N ζ)), ψ σ ∂(law u R) = b
  generalize pr (law u R) (rowSites 0 N) (allRows (extendOff N ζ)) = p at h2 h3 ⊢
  generalize cellNorm u R N (extendOff N ζ) = c at h2 ⊢
  calc c * a * (c * b) = c * c * (a * b) := by ring
    _ = _ := by rw [h2]; field_simp

/-! ### The Markov property -/

theorem inner_latVec_cylInd (hu : 0 ≤ u) (R : ℕ) {A B : Finset Site} (hA : ∀ x ∈ A, x.2 < 0) (hB : ∀ x ∈ B, 0 ≤ x.2) (ξ η : Config) :
    ⟪latVec u R fun σ => (cylInd A ξ σ : ℂ), latVec u R fun σ => (cylInd B η σ : ℂ)⟫_ℂ =
      ((∫ σ, cylInd A ξ σ * cylInd B η σ ∂(law u R) : ℝ) : ℂ) := by
  classical
  have h1 := tendsto_integral_cex_mul_cex_of_local (D := {x : Site | x.2 < 0}) (S := {x : Site | x.2 = 0}) (law_fkg hu R)
    (law_markov hu R) (law_plusState hu R) (fun x y hadj hx hy => Or.inr (by
      unfold Adj at hadj
      simp only [Set.mem_ofPred_eq, not_lt] at hx hy ⊢
      have h3 := le_abs_self (y.2 - x.2)
      rw [abs_sub_comm] at h3
      have h4 := abs_nonneg (x.1 - y.1)
      omega))
    (fun x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; omega) (dependsOn_cylInd A ξ)
    (fun x hx => hA x hx) (V := B)
    (fun x hx => by have := hB x hx; simp only [Set.mem_ofPred_eq]; omega) (dependsOn_cylInd B η) (cylInd_nonneg B η)
    (cylInd_le_one B η)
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
  have hNt : Tendsto N atTop atTop := tendsto_atTop.2 fun K => by
    filter_upwards [eventually_ge_atTop (rowSites 0 K)] with Λ hΛ i hi
    exact Finset.mem_image.2 ⟨(i, 0), mem_sep.2 ⟨hΛ (mem_rowSites.2 ⟨hi, rfl⟩), rfl⟩, rfl⟩
  have h2 := ((tendsto_rowExp hu R (latVec u R fun σ => (cylInd A ξ σ : ℂ))).comp hNt).inner
    (tendsto_const_nhds (x := latVec u R fun σ => (cylInd B η σ : ℂ))) (𝕜 := ℂ)
  refine tendsto_nhds_unique h2 ?_
  refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr fun Λ => ?_
  simp only [Function.comp_apply]
  rw [inner_rowExp_latVec hu R _ (dependsOn_cylInd A ξ) (dependsOn_cylInd B η), hN Λ]

/-- Local functions before the time zero and from the time zero on are independent given the row at time zero. -/
theorem inner_latVec_markov (hu : 0 ≤ u) (R : ℕ) {A B : Finset Site} (hA : ∀ x ∈ A, x.2 < 0) (hB : ∀ x ∈ B, 0 ≤ x.2) {F G : Config → ℂ}
    (hF : DependsOn F (A : Set Site)) (hG : DependsOn G (B : Set Site)) :
    ⟪latVec u R F, latVec u R G⟫_ℂ = ∫ σ, star (F σ) * G σ ∂(law u R) := by
  have := isProbabilityMeasure_law hu R
  have h1 : (fun σ => star (F σ) * G σ) = fun σ => ∑ ξ ∈ asg A, ∑ η ∈ asg B,
      (star (F ξ) * G η) * ((cylInd A ξ σ * cylInd B η σ : ℝ) : ℂ) := by
    funext σ
    conv_lhs => rw [eq_sum_cylInd hF, eq_sum_cylInd hG]
    simp only
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun η _ => ?_
    rw [star_mul', show star (cylInd A ξ σ : ℂ) = (cylInd A ξ σ : ℂ) from Complex.conj_ofReal _]
    push_cast
    ring
  have hint : ∀ ξ η, Integrable (fun σ => (star (F ξ) * G η) * ((cylInd A ξ σ * cylInd B η σ : ℝ) : ℂ)) (law u R) := fun ξ η =>
    ((integrable_of_dependsOn (law u R) (A := A ∪ B) (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left (dependsOn_cylInd A ξ))
      (dependsOn_mono Finset.subset_union_right (dependsOn_cylInd B η)))).ofReal).const_mul _
  rw [h1, integral_finsetSum _ fun ξ _ => integrable_finsetSum _ fun η _ => hint ξ η, latVec_eq_sum hu hF, latVec_eq_sum hu hG, sum_inner]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [integral_finsetSum _ fun η _ => hint ξ η, inner_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [inner_smul_left, inner_smul_right, inner_latVec_cylInd hu R hA hB, integral_const_mul, integral_complex_ofReal, mul_assoc]
  rfl

end IsingParticleCounting
