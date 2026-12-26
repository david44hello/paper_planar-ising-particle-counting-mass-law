-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.LocalVec

@[expose] public section

/-!
# Reflections and translations of local functions, and functions of the lattice field

`latVec` does not change under the reflection of the time. For functions at times at least zero the semigroup is the translation of the
time. Then the same for functions of the lattice field with tests at positive times.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The configuration read through a map of the sites. -/
def pull (e : Site ≃ Site) (σ : Config) : Config := fun x => σ (e x)

theorem integral_pull (hu : 0 ≤ u) (R : ℕ) {e : Site ≃ Site} (he : ∀ x y, Adj (e x) (e y) ↔ Adj x y) {F : Config → ℂ}
    (hF : AEStronglyMeasurable F (law u R)) : ∫ σ, F (pull e σ) ∂(law u R) = ∫ σ, F σ ∂(law u R) := by
  have h : MeasurePreserving (pull e) (law u R) (law u R) := law_symm hu R e he
  have h1 := integral_map (μ := law u R) h.measurable.aemeasurable (f := F) (by rw [h.map_eq]; exact hF)
  rw [h.map_eq] at h1
  exact h1.symm

theorem dependsOn_pull (e : Site ≃ Site) {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    DependsOn (fun σ => G (pull e σ)) ((A.map e.toEmbedding : Finset Site) : Set Site) := fun _ _ h =>
  hG fun x hx => h (e x) (Finset.mem_coe.2 (Finset.mem_map.2 ⟨x, hx, rfl⟩))

theorem aestronglyMeasurable_mul_row (hu : 0 ≤ u) (R : ℕ) (g : RowSpace u R) {G : Config → ℂ} (hG : MemLp G 2 (law u R)) :
    AEStronglyMeasurable (fun σ => star (g (rowAt 0 σ)) * G σ) (law u R) :=
  (continuous_star.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable g).comp_measurePreserving (measurePreserving_rowAt hu R 0))).mul hG.aestronglyMeasurable

/-- The reflection of the time does not change the conditional expectation on the row at time zero. -/
theorem latVec_flip (hu : 0 ≤ u) (R : ℕ) {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    latVec u R (fun σ => G (pull timeFlip σ)) = latVec u R G := by
  have := isProbabilityMeasure_law hu R
  refine ext_inner_left ℂ fun g => ?_
  rw [inner_latVec hu (memLp_of_dependsOn _ (dependsOn_pull timeFlip hG)), inner_latVec hu (memLp_of_dependsOn _ hG),
    ← integral_pull hu R adj_timeFlip (aestronglyMeasurable_mul_row hu R g (memLp_of_dependsOn _ hG))]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h1 : rowAt 0 (pull timeFlip σ) = rowAt 0 σ := by
    funext i
    simp [rowAt, pull, timeFlip]
  simp only [h1]

/-- Translations of the space. -/
theorem shiftOp_latVec (hu : 0 ≤ u) (R : ℕ) (k : ℤ) {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site)) :
    shiftOp hu R k (latVec u R G) = latVec u R fun σ => G (pull (spaceShift k) σ) := by
  have := isProbabilityMeasure_law hu R
  refine ext_inner_left ℂ fun g => ?_
  rw [← shiftOp_shiftOp_neg hu R k g, LinearIsometry.inner_map_map]
  set g' := shiftOp hu R (-k) g
  rw [inner_latVec hu (memLp_of_dependsOn _ (dependsOn_pull (spaceShift k) hG)), inner_latVec hu (memLp_of_dependsOn _ hG),
    ← integral_pull hu R (adj_spaceShift k) (aestronglyMeasurable_mul_row hu R g' (memLp_of_dependsOn _ hG))]
  refine integral_congr_ae ?_
  filter_upwards [(measurePreserving_rowAt hu R 0).quasiMeasurePreserving.ae (coeFn_shiftOp hu R k g')] with σ h1
  have h2 : rowAt 0 (pull (spaceShift k) σ) = shiftRow k (rowAt 0 σ) := by
    funext i
    simp [rowAt, pull, spaceShift, shiftRow]
  rw [h1, h2]

theorem readRow_cellVec_eq (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    (ContinuousLinearMap.adjoint (readRow u R 0)) (readRow u R n (cellVec u R I ξ)) =
      latVec u R fun σ => ((cellNorm u R I ξ * cellInd n I ξ σ : ℝ) : ℂ) := by
  have := isProbabilityMeasure_law hu R
  have hd : DependsOn (fun σ => ((cellNorm u R I ξ * cellInd n I ξ σ : ℝ) : ℂ)) (rowSites n I : Set Site) := fun σ τ h => by
    simp only [dependsOn_cellInd n I ξ h]
  rw [latVec_eq (memLp_of_dependsOn _ hd)]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_readRow_cellVec hu R n I ξ, (memLp_of_dependsOn (law u R) hd).coeFn_toLp] with σ h1 h2
  rw [h1, h2]

/-- The semigroup of the rows is the translation of the time, on functions at times at least zero. -/
theorem transfer_latVec (hu : 0 ≤ u) (R n : ℕ) {G : Config → ℂ} {A : Finset Site} (hG : DependsOn G (A : Set Site))
    (hA : ∀ x ∈ A, 0 ≤ x.2) : transfer u R n (latVec u R G) = latVec u R fun σ => G (pull (timeShift n) σ) := by
  have := isProbabilityMeasure_law hu R
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [transfer_zero hu]
    have : (fun σ => G (pull (timeShift (0 : ℕ)) σ)) = G := by
      funext σ
      congr 1
      funext x
      simp [pull, timeShift]
    rw [this]
    rfl
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_cellVec hu R fun I ξ => ?_
  rw [inner_sub_right, sub_eq_zero, ← inner_transfer_symm hu, transfer_eq_neg hu, readRow_cellVec_eq hu]
  have hd : DependsOn (fun σ => ((cellNorm u R I ξ * cellInd (-n) I ξ σ : ℝ) : ℂ)) (rowSites (-n) I : Set Site) := fun σ τ h => by
    simp only [dependsOn_cellInd (-n) I ξ h]
  rw [inner_latVec_markov hu R (A := rowSites (-n) I) (fun x hx => by rw [mem_rowSites] at hx; omega) hA hd hG,
    inner_latVec hu (memLp_of_dependsOn _ (dependsOn_pull (timeShift n) hG)),
    ← integral_pull hu R (adj_timeShift n) (F := fun σ => star ((cellNorm u R I ξ * cellInd (-n) I ξ σ : ℝ) : ℂ) * G σ)
      ((continuous_star.comp_aestronglyMeasurable
      (memLp_of_dependsOn (law u R) hd).aestronglyMeasurable).mul (memLp_of_dependsOn (law u R) hG).aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow_cellVec hu R 0 I ξ, coeFn_readRow hu R 0 (cellVec u R I ξ)] with σ h1 h2
  rw [← h2, h1]
  have h3 : cellInd (-n) I ξ (pull (timeShift n) σ) = cellInd 0 I ξ σ := by
    have h4 : pull (timeShift n) σ ∈ cyl (rowSites (-n) I) (allRows ξ) ↔ σ ∈ cyl (rowSites 0 I) (allRows ξ) := by
      rw [← rowAt_preimage_cyl, ← rowAt_preimage_cyl]
      have : rowAt (-n) (pull (timeShift n) σ) = rowAt 0 σ := by
        funext i
        simp [rowAt, pull, timeShift]
      simp only [Set.mem_preimage, this]
    unfold cellInd
    by_cases h : σ ∈ cyl (rowSites 0 I) (allRows ξ)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h4.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hh => h (h4.1 hh)]
  simp only [h3]

/-! ### The lattice field -/

theorem latticeField_pull (R : ℕ) (f : Vec → ℝ) (e : Site ≃ Site) (σ : Config) :
    latticeField R f (pull e σ) = (R : ℝ) ^ (-(15 / 8 : ℝ)) *
      ∑ᶠ x : Site, f (((e.symm x).1 : ℝ) / R, ((e.symm x).2 : ℝ) / R) * LatticeGibbs.spin (σ x) := by
  unfold latticeField
  rw [← finsum_comp_equiv e (f := fun x : Site => f (((e.symm x).1 : ℝ) / R, ((e.symm x).2 : ℝ) / R) * LatticeGibbs.spin (σ x))]
  simp only [pull, Equiv.symm_apply_apply]

theorem latticeField_flip (R : ℕ) (f : Vec → ℝ) (σ : Config) :
    latticeField R f (pull timeFlip σ) = latticeField R (fun x => f (reflectTime x)) σ := by
  rw [latticeField_pull]
  unfold latticeField
  congr 2
  funext x
  simp [timeFlip, reflectTime, neg_div]

theorem latticeField_timeShift (R : ℕ) (f : Vec → ℝ) (n : ℤ) {t : ℝ} (ht : (n : ℝ) / R = t) (σ : Config) :
    latticeField R f (pull (timeShift n) σ) = latticeField R (translate (0, t) f) σ := by
  rw [latticeField_pull]
  unfold latticeField
  congr 2
  funext x
  simp [timeShift, translate, ← ht, sub_eq_add_neg, add_div, neg_div]

theorem latticeField_spaceShift (R : ℕ) (f : Vec → ℝ) (n : ℤ) {t : ℝ} (ht : (n : ℝ) / R = t) (σ : Config) :
    latticeField R f (pull (spaceShift n) σ) = latticeField R (translate (t, 0) f) σ := by
  rw [latticeField_pull]
  unfold latticeField
  congr 2
  funext x
  simp [spaceShift, translate, ← ht, sub_eq_add_neg, add_div, neg_div]

/-- The sites at the scaled positions `[-ρ, ρ] × (0, ρ]`. -/
def upBox (R ρ : ℕ) : Finset Site := Finset.Icc (-((ρ * R : ℕ) : ℤ)) ((ρ * R : ℕ) : ℤ) ×ˢ Finset.Icc 1 ((ρ * R : ℕ) : ℤ)

/-- The tests vanish off `[-ρ, ρ] × (0, ρ]`. -/
def InBox {d : ℕ} (ρ : ℕ) (f : Fin d → Vec → ℝ) : Prop := ∀ i x, f i x ≠ 0 → |x.1| ≤ ρ ∧ 0 < x.2 ∧ x.2 ≤ ρ

theorem exists_inBox {d : ℕ} {f : Fin d → Vec → ℝ} (hf : ∀ i, IsPosTest (f i)) : ∃ ρ : ℕ, InBox ρ f := by
  have h1 : ∀ i, ∃ C : ℝ, ∀ x ∈ tsupport (f i), ‖x‖ ≤ C := fun i => (hf i).1.2.isCompact.isBounded.exists_norm_le
  choose C hC using h1
  obtain ⟨ρ, hρ⟩ := exists_nat_ge (∑ i, |C i|)
  refine ⟨ρ, fun i x hx => ?_⟩
  have h2 := subset_tsupport (f i) hx
  have h3 : ‖x‖ ≤ ρ := (hC i x h2).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hρ))
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h3
  exact ⟨h3.1, (hf i).2 h2, (le_abs_self _).trans h3.2⟩

theorem latticeField_eq_sum {d : ℕ} {ρ : ℕ} {f : Fin d → Vec → ℝ} (hf : InBox ρ f) (hR : 1 ≤ R) (i : Fin d) (σ : Config) :
    latticeField R (f i) σ =
      (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ upBox R ρ, f i ((x.1 : ℝ) / R, (x.2 : ℝ) / R) * LatticeGibbs.spin (σ x) := by
  unfold latticeField
  rw [finsum_eq_sum_of_support_subset]
  intro x hx
  have h1 : f i ((x.1 : ℝ) / R, (x.2 : ℝ) / R) ≠ 0 := left_ne_zero_of_mul hx
  obtain ⟨h2, h3, h4⟩ := hf i _ h1
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  simp only at h2 h3 h4
  rw [abs_div, abs_of_pos hR', div_le_iff₀ hR', abs_le] at h2
  rw [div_le_iff₀ hR'] at h4
  have h5 : (0 : ℝ) < x.2 := (div_pos_iff_of_pos_right hR').1 h3
  simp only [upBox, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := h2.1; exact_mod_cast this
  · have := h2.2; exact_mod_cast this
  · exact_mod_cast h5
  · exact_mod_cast h4

/-- The function `F(X_R(f₁), …, X_R(f_d))` of the lattice field. -/
noncomputable def fieldFun (R : ℕ) {d : ℕ} (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ) (σ : Config) : ℂ :=
  F fun i => latticeField R (f i) σ

theorem dependsOn_fieldFun {d ρ : ℕ} {f : Fin d → Vec → ℝ} (hf : InBox ρ f) (hR : 1 ≤ R) (F : (Fin d → ℝ) → ℂ) :
    DependsOn (fieldFun R f F) (upBox R ρ : Set Site) := fun σ τ h => by
  unfold fieldFun
  congr 1
  funext i
  rw [latticeField_eq_sum hf hR, latticeField_eq_sum hf hR]
  congr 1
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

/-- The representative of `F(X(f₁), …, X(f_d)) Ω` in the row. -/
noncomputable def rowLoc (u : ℝ) {d : ℕ} (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ) (R : ℕ) : RowSpace u R := latVec u R (fieldFun R f F)

theorem mem_upBox {R ρ : ℕ} {x : Site} (hx : x ∈ upBox R ρ) : |x.1| ≤ ((ρ * R : ℕ) : ℤ) ∧ 1 ≤ x.2 ∧ x.2 ≤ ((ρ * R : ℕ) : ℤ) := by
  simp only [upBox, Finset.mem_product, Finset.mem_Icc] at hx
  exact ⟨abs_le.2 hx.1, hx.2⟩

/-- Scalar products of the representatives are expectations with a reflection. -/
theorem inner_rowLoc (hu : 0 ≤ u) (hR : 1 ≤ R) {d d' : ℕ} {f : Fin d → Vec → ℝ} {f' : Fin d' → Vec → ℝ} (hf : ∀ i, IsPosTest (f i))
    (hf' : ∀ i, IsPosTest (f' i)) (F : (Fin d → ℝ) → ℂ) (F' : (Fin d' → ℝ) → ℂ) :
    ⟪rowLoc u f F R, rowLoc u f' F' R⟫_ℂ = ∫ σ, star (F fun i => latticeField R (fun x => f i (reflectTime x)) σ) *
      F' (fun i => latticeField R (f' i) σ) ∂(law u R) := by
  obtain ⟨ρ, hρ⟩ := exists_inBox hf
  obtain ⟨ρ', hρ'⟩ := exists_inBox hf'
  have h1 := dependsOn_fieldFun hρ hR F
  have h2 := dependsOn_fieldFun hρ' hR F'
  unfold rowLoc
  rw [← latVec_flip hu R h1, inner_latVec_markov hu R (A := (upBox R ρ).map timeFlip.toEmbedding) ?_ (fun x hx => ?_)
    (dependsOn_pull timeFlip h1) h2]
  · simp only [fieldFun, latticeField_flip]
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    have := (mem_upBox hy).2.1
    simp only [Equiv.coe_toEmbedding, timeFlip, Equiv.prodCongr_apply, Prod.map_snd, Equiv.neg_apply]
    omega
  · have := (mem_upBox hx).2.1; omega

theorem transfer_rowLoc (hu : 0 ≤ u) (hR : 1 ≤ R) {d : ℕ} {f : Fin d → Vec → ℝ} (hf : ∀ i, IsPosTest (f i)) (F : (Fin d → ℝ) → ℂ) (n : ℕ) :
    transfer u R (n * R) (rowLoc u f F R) = rowLoc u (fun i => translate (0, (n : ℝ)) (f i)) F R := by
  obtain ⟨ρ, hρ⟩ := exists_inBox hf
  have hR' : (R : ℝ) ≠ 0 := by positivity
  unfold rowLoc
  rw [transfer_latVec hu R _ (dependsOn_fieldFun hρ hR F) fun x hx => by have := (mem_upBox hx).2.1; omega]
  congr 1
  funext σ
  unfold fieldFun
  congr 1
  funext i
  exact latticeField_timeShift R (f i) _ (by push_cast; field_simp) σ

theorem shiftOp_rowLoc (hu : 0 ≤ u) (hR : 1 ≤ R) {d : ℕ} {f : Fin d → Vec → ℝ} (hf : ∀ i, IsPosTest (f i)) (F : (Fin d → ℝ) → ℂ) {k : ℤ}
    {t : ℝ} (hk : (k : ℝ) = t * R) : shiftOp hu R k (rowLoc u f F R) = rowLoc u (fun i => translate (t, 0) (f i)) F R := by
  obtain ⟨ρ, hρ⟩ := exists_inBox hf
  have hR' : (R : ℝ) ≠ 0 := by positivity
  unfold rowLoc
  rw [shiftOp_latVec hu R _ (dependsOn_fieldFun hρ hR F)]
  congr 1
  funext σ
  unfold fieldFun
  congr 1
  funext i
  exact latticeField_spaceShift R (f i) _ (by rw [hk]; field_simp) σ

theorem IsPosTest.translate {f : Vec → ℝ} (hf : IsPosTest f) {a : Vec} (ha : 0 ≤ a.2) : IsPosTest (translate a f) := by
  have h1 : IsingParticleCounting.translate a f = f ∘ (Homeomorph.subRight a) := rfl
  refine ⟨⟨hf.1.1.comp (contDiff_id.sub contDiff_const), ?_⟩, fun x hx => ?_⟩
  · rw [h1]
    exact hf.1.2.comp_homeomorph _
  · rw [h1, tsupport_comp_eq_preimage] at hx
    have h2 : 0 < (x - a).2 := hf.2 hx
    simp only [Prod.snd_sub] at h2
    simp only [Set.mem_ofPred_eq]
    linarith

end IsingParticleCounting
