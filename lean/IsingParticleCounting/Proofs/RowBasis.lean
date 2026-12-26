-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.RowSpace

@[expose] public section

/-!
# The functions of finitely many spins of a row

The vectors `cellVec u R I η` are an orthonormal basis of the functions of the spins on a finite set `I`, the operators `rowExp u R I` are
the orthogonal projections on the functions of the spins on `I`, and they tend strongly to the identity as `I` grows.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

section Cylinders
variable {S : Type*}

theorem extendOff_apply [DecidableEq S] (I : Finset S) (η : I → Bool) (x : I) : extendOff I η x = η x := by
  simp [extendOff]

theorem mem_cyl_extendOff [DecidableEq S] {I : Finset S} {η : I → Bool} {σ : S → Bool} :
    σ ∈ cyl I (extendOff I η) ↔ (fun x : I => σ x) = η := by
  constructor
  · intro h
    funext x
    rw [h x x.2, extendOff_apply]
  · rintro rfl x hx
    exact (extendOff_apply I (fun x : I => σ x) ⟨x, hx⟩).symm

/-- A function that is measurable for the spins on `A` depends on these spins only. -/
theorem dependsOn_of_measurable {A : Set S} {g : (S → Bool) → ℂ} (hg : Measurable[spinAlg A] g) : DependsOn g A := by
  have hle : spinAlg A ≤ MeasurableSpace.comap (fun (σ : S → Bool) (x : A) => σ x) ⊤ := by
    refine iSup₂_le fun x hx => ?_
    rintro _ ⟨s, _, rfl⟩
    exact ⟨{η | η ⟨x, hx⟩ ∈ s}, trivial, rfl⟩
  intro σ τ hs
  obtain ⟨B, _, hB⟩ := hle _ (hg (measurableSet_singleton (g σ)))
  have h1 : σ ∈ g ⁻¹' {g σ} := rfl
  rw [← hB] at h1
  have h2 : τ ∈ g ⁻¹' {g σ} := by
    rw [← hB]
    have : (fun x : A => τ x) = fun x : A => σ x := funext fun x => (hs x x.2).symm
    rw [Set.mem_preimage, this]
    exact h1
  exact h2.symm

theorem measurableSet_spinAlg_cyl {A : Set S} {I : Finset S} (hI : ∀ x ∈ I, x ∈ A) (ξ : S → Bool) :
    MeasurableSet[spinAlg A] (cyl I ξ) := by
  have h : cyl I ξ = ⋂ x ∈ I, (fun σ : S → Bool => σ x) ⁻¹' {ξ x} := by
    ext σ; simp [cyl]
  rw [h]
  refine Finset.measurableSet_biInter I fun x hx => ?_
  exact (le_iSup₂ (f := fun x (_ : x ∈ A) => MeasurableSpace.comap (fun σ : S → Bool => σ x) ⊤) x (hI x hx)) _ ⟨{ξ x}, trivial, rfl⟩

theorem spinAlg_mono {A B : Set S} (h : A ⊆ B) : spinAlg A ≤ spinAlg B :=
  iSup₂_le fun x hx => le_iSup₂ (f := fun x (_ : x ∈ B) => MeasurableSpace.comap (fun σ : S → Bool => σ x) ⊤) x (h hx)

end Cylinders

/-! ### The cell vectors -/

theorem rowLaw_cyl_pos (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : 0 < (rowLaw u R).real (cyl I ξ) := by
  have h1 := (law_fkg hu R).pos (I.map ⟨fun i => ((i, 0) : Site), fun i j h => (Prod.mk.inj h).1⟩) fun x => ξ x.1
  have h2 : rowAt 0 ⁻¹' cyl I ξ = cyl (I.map ⟨fun i => ((i, 0) : Site), fun i j h => (Prod.mk.inj h).1⟩) fun x => ξ x.1 := by
    ext σ
    simp only [Set.mem_preimage, mem_cyl, Finset.mem_map, rowAt]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      exact h i hi
    · intro h i hi
      exact h _ ⟨i, hi, rfl⟩
  rw [pr, ← h2] at h1
  rw [measureReal_def, rowLaw, Measure.map_apply (measurable_rowAt 0) (measurableSet_cyl I ξ)]
  exact h1

/-- The factor `π_R(η)^(-1/2)`. -/
noncomputable def cellNorm (u : ℝ) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : ℝ := (Real.sqrt ((rowLaw u R).real (cyl I ξ)))⁻¹

theorem cellNorm_pos (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) : 0 < cellNorm u R I ξ :=
  inv_pos.2 (Real.sqrt_pos.2 (rowLaw_cyl_pos hu R I ξ))

theorem cellNorm_sq (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    cellNorm u R I ξ * cellNorm u R I ξ = ((rowLaw u R).real (cyl I ξ))⁻¹ := by
  rw [cellNorm, ← mul_inv, Real.mul_self_sqrt (rowLaw_cyl_pos hu R I ξ).le]

theorem cellVec_eq (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    haveI := isProbabilityMeasure_rowLaw hu R
    cellVec u R I ξ = indicatorConstLp 2 (measurableSet_cyl I ξ) (measure_ne_top (rowLaw u R) _) ((cellNorm u R I ξ : ℝ) : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  unfold cellVec
  rw [dite_eq_left ⟨measurableSet_cyl I ξ, measure_ne_top (rowLaw u R) _⟩]
  rfl

theorem inner_cellVec (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) (f : RowSpace u R) :
    ⟪cellVec u R I ξ, f⟫_ℂ = (cellNorm u R I ξ : ℂ) * ∫ x in cyl I ξ, f x ∂(rowLaw u R) := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [cellVec_eq hu, L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ (measurableSet_cyl I ξ) _ _ f]
  simp [mul_comm]

/-- The cell vectors are orthonormal. -/
theorem orthonormal_cellVec (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) :
    Orthonormal ℂ fun η : I → Bool => cellVec u R I (extendOff I η) := by
  classical
  have := isProbabilityMeasure_rowLaw hu R
  rw [orthonormal_iff_ite]
  intro η ζ
  rw [inner_cellVec hu]
  have h1 : ∫ x in cyl I (extendOff I η), cellVec u R I (extendOff I ζ) x ∂(rowLaw u R) =
      ∫ x in cyl I (extendOff I η), (cyl I (extendOff I ζ)).indicator (fun _ => ((cellNorm u R I (extendOff I ζ) : ℝ) : ℂ)) x ∂(rowLaw u R) := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    rw [cellVec_eq hu]
    exact indicatorConstLp_coeFn
  rw [h1, setIntegral_indicator (measurableSet_cyl _ _), setIntegral_const]
  by_cases h : η = ζ
  · subst h
    rw [Set.inter_self, ite_eq_left rfl, Complex.real_smul]
    have h2 := cellNorm_sq hu R I (extendOff I η)
    have h3 := (rowLaw_cyl_pos hu R I (extendOff I η)).ne'
    have h4 : cellNorm u R I (extendOff I η) * ((rowLaw u R).real (cyl I (extendOff I η)) * cellNorm u R I (extendOff I η)) = 1 := by
      rw [mul_left_comm, h2, mul_inv_cancel₀ h3]
    exact_mod_cast h4
  · have h2 : cyl I (extendOff I η) ∩ cyl I (extendOff I ζ) = ∅ := by
      ext σ
      simp only [Set.mem_inter_iff, mem_cyl_extendOff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => h (h1.symm.trans h2)
    rw [h2, ite_eq_right h]
    simp

/-! ### The conditional expectations -/

theorem rowExp_apply_mem (I : Set ℤ) (f : RowSpace u R) : rowExp u R I f ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R) := by
  unfold rowExp
  exact Submodule.coe_mem _

/-- `f - E_I f` is orthogonal to the functions of the spins on `I`. -/
theorem inner_sub_rowExp (I : Set ℤ) (f : RowSpace u R) {g : RowSpace u R} (hg : g ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R)) :
    ⟪g, f - rowExp u R I f⟫_ℂ = 0 := by
  rw [inner_sub_right, sub_eq_zero, ← inner_conj_symm, ← inner_conj_symm g]
  congr 1
  exact (inner_condExpL2_eq_inner_fun (𝕜 := ℂ) (spinAlg_le I) f g (mem_lpMeas_iff_aestronglyMeasurable.1 hg)).symm

theorem rowExp_eq_of_mem {I : Set ℤ} {f g : RowSpace u R} (hg : g ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R))
    (h : ∀ w ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R), ⟪w, f - g⟫_ℂ = 0) : rowExp u R I f = g := by
  have hmem : rowExp u R I f - g ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R) := sub_mem (rowExp_apply_mem I f) hg
  have h1 := h _ hmem
  have h2 := inner_sub_rowExp I f hmem
  have h3 : ⟪rowExp u R I f - g, (f - g) - (f - rowExp u R I f)⟫_ℂ = 0 := by rw [inner_sub_right, h1, h2, sub_zero]
  rw [show (f - g) - (f - rowExp u R I f) = rowExp u R I f - g by abel, inner_self_eq_zero] at h3
  exact sub_eq_zero.1 h3

theorem rowExp_of_mem {I : Set ℤ} {f : RowSpace u R} (hf : f ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R)) : rowExp u R I f = f :=
  rowExp_eq_of_mem hf fun w _ => by rw [sub_self, inner_zero_right]

theorem inner_rowExp_left (I : Set ℤ) (f g : RowSpace u R) : ⟪rowExp u R I f, g⟫_ℂ = ⟪f, rowExp u R I g⟫_ℂ :=
  inner_condExpL2_left_eq_right (𝕜 := ℂ) (spinAlg_le I)

theorem lpMeas_spinAlg_mono {I I' : Set ℤ} (h : I ⊆ I') :
    lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R) ≤ lpMeas ℂ ℂ (spinAlg I') 2 (rowLaw u R) := fun _ hf =>
  mem_lpMeas_iff_aestronglyMeasurable.2 ((mem_lpMeas_iff_aestronglyMeasurable.1 hf).mono (spinAlg_mono h))

theorem rowExp_rowExp_of_subset {I I' : Set ℤ} (h : I ⊆ I') (f : RowSpace u R) : rowExp u R I' (rowExp u R I f) = rowExp u R I f :=
  rowExp_of_mem (lpMeas_spinAlg_mono h (rowExp_apply_mem I f))

theorem rowExp_rowExp_of_subset' {I I' : Set ℤ} (h : I ⊆ I') (f : RowSpace u R) : rowExp u R I (rowExp u R I' f) = rowExp u R I f := by
  refine ext_inner_left ℂ fun g => ?_
  rw [← inner_rowExp_left, ← inner_rowExp_left, rowExp_rowExp_of_subset h, inner_rowExp_left]

theorem norm_rowExp_le (I : Set ℤ) (f : RowSpace u R) : ‖rowExp u R I f‖ ≤ ‖f‖ := norm_condExpL2_coe_le (𝕜 := ℂ) (spinAlg_le I) f

theorem cellVec_mem (hu : 0 ≤ u) (R : ℕ) {I : Finset ℤ} {A : Set ℤ} (hI : ∀ x ∈ I, x ∈ A) (ξ : ℤ → Bool) :
    cellVec u R I ξ ∈ lpMeas ℂ ℂ (spinAlg A) 2 (rowLaw u R) := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [cellVec_eq hu]
  exact mem_lpMeas_indicatorConstLp (spinAlg_le A) (measurableSet_spinAlg_cyl hI ξ) _

/-- A function of the spins on `I` that is orthogonal to all cell vectors is zero. -/
theorem eq_zero_of_inner_cellVec (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) {f : RowSpace u R}
    (hf : f ∈ lpMeas ℂ ℂ (spinAlg (I : Set ℤ)) 2 (rowLaw u R)) (h : ∀ η : I → Bool, ⟪cellVec u R I (extendOff I η), f⟫_ℂ = 0) : f = 0 := by
  have := isProbabilityMeasure_rowLaw hu R
  obtain ⟨g, hg, hfg⟩ := mem_lpMeas_iff_aestronglyMeasurable.1 hf
  have hd : DependsOn g (I : Set ℤ) := dependsOn_of_measurable hg.measurable
  have hzero : ∀ σ, g σ = 0 := fun σ => by
    have h1 := h fun x => σ x
    rw [inner_cellVec hu, mul_eq_zero] at h1
    have h2 := h1.resolve_left (by exact_mod_cast (cellNorm_pos hu R I _).ne')
    have h3 : ∫ x in cyl I (extendOff I fun x : I => σ x), f x ∂(rowLaw u R) =
        ∫ _x in cyl I (extendOff I fun x : I => σ x), g σ ∂(rowLaw u R) := by
      refine (integral_congr_ae (ae_restrict_of_ae hfg)).trans (setIntegral_congr_fun (measurableSet_cyl _ _) fun τ hτ => ?_)
      refine hd fun x hx => ?_
      exact congrFun (mem_cyl_extendOff.1 hτ) ⟨x, hx⟩
    rw [h3, setIntegral_const, smul_eq_zero] at h2
    exact h2.resolve_left (rowLaw_cyl_pos hu R I _).ne'
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [hfg] with σ hσ
  rw [hσ, hzero σ]
  rfl

/-- The conditional expectation given the spins on a finite set, in the basis of the cell vectors. -/
theorem rowExp_eq_sum (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (f : RowSpace u R) :
    rowExp u R I f = ∑ η : I → Bool, ⟪cellVec u R I (extendOff I η), f⟫_ℂ • cellVec u R I (extendOff I η) := by
  classical
  have hmem : ∀ η : I → Bool, cellVec u R I (extendOff I η) ∈ lpMeas ℂ ℂ (spinAlg (I : Set ℤ)) 2 (rowLaw u R) :=
    fun η => cellVec_mem hu R (fun _ hx => hx) _
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_cellVec hu R I (sub_mem (rowExp_apply_mem _ f)
    (Submodule.sum_mem _ fun η _ => Submodule.smul_mem _ _ (hmem η))) fun η => ?_
  rw [inner_sub_right, (orthonormal_cellVec hu R I).inner_right_fintype, sub_eq_zero, ← inner_rowExp_left, rowExp_of_mem (hmem η)]

/-! ### The functions of finitely many spins are dense -/

/-- A vector that is orthogonal to all cell vectors is zero. -/
theorem eq_zero_of_forall_inner_cellVec (hu : 0 ≤ u) (R : ℕ) {f : RowSpace u R}
    (h : ∀ (I : Finset ℤ) (ξ : ℤ → Bool), ⟪cellVec u R I ξ, f⟫_ℂ = 0) : f = 0 := by
  classical
  have := isProbabilityMeasure_rowLaw hu R
  have hint : Integrable f (rowLaw u R) := (Lp.memLp f).integrable one_le_two
  let C : Set (Set (ℤ → Bool)) := {A | A = ∅ ∨ ∃ (I : Finset ℤ) (ξ : ℤ → Bool), A = cyl I ξ}
  have hgen : (inferInstance : MeasurableSpace (ℤ → Bool)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun i => ?_
      rintro _ ⟨s, _, rfl⟩
      have hs : (fun σ : ℤ → Bool => σ i) ⁻¹' s = ⋃ b ∈ s, cyl {i} fun _ => b := by
        ext σ; simp [cyl]
      rw [hs]
      exact MeasurableSet.biUnion s.to_countable fun b _ => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, _, rfl⟩)
    · rintro _ (rfl | ⟨I, ξ, rfl⟩)
      exacts [MeasurableSet.empty, measurableSet_cyl I ξ]
  have hpi : IsPiSystem C := by
    rintro _ hA _ hB hne
    rcases hA with rfl | ⟨I, ξ, rfl⟩
    · simp at hne
    rcases hB with rfl | ⟨J, η, rfl⟩
    · simp at hne
    obtain ⟨σ, hσ⟩ := hne
    refine Or.inr ⟨I ∪ J, σ, ?_⟩
    ext τ
    simp only [Set.mem_inter_iff, mem_cyl, Finset.mem_union]
    refine ⟨fun hh x hx => ?_, fun hh => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
    · rcases hx with hx | hx
      · rw [hh.1 x hx, hσ.1 x hx]
      · rw [hh.2 x hx, hσ.2 x hx]
    · rw [hh x (Or.inl hx), hσ.1 x hx]
    · rw [hh x (Or.inr hx), hσ.2 x hx]
  have hcyl : ∀ (I : Finset ℤ) (ξ : ℤ → Bool), ∫ x in cyl I ξ, f x ∂(rowLaw u R) = 0 := fun I ξ => by
    have h1 := h I ξ
    rw [inner_cellVec hu, mul_eq_zero] at h1
    exact h1.resolve_left (by exact_mod_cast (cellNorm_pos hu R I _).ne')
  have huniv : ∫ x, f x ∂(rowLaw u R) = 0 := by
    have := hcyl ∅ fun _ => true
    simpa [cyl] using this
  have hall : ∀ A, MeasurableSet A → ∫ x in A, f x ∂(rowLaw u R) = 0 := by
    intro A hA
    induction A, hA using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic A hA =>
      rcases hA with rfl | ⟨I, ξ, rfl⟩
      exacts [by simp, hcyl I ξ]
    | compl A hA ih =>
      have := integral_add_compl hA hint
      rw [ih, zero_add, huniv] at this
      exact this
    | iUnion A hd hA ih =>
      rw [integral_iUnion hA hd hint.integrableOn]
      simp [ih]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (hint.ae_eq_zero_of_forall_setIntegral_eq_zero fun A hA _ => hall A hA)

theorem dense_span_cellVec (hu : 0 ≤ u) (R : ℕ) :
    (Submodule.span ℂ {f : RowSpace u R | ∃ (I : Finset ℤ) (ξ : ℤ → Bool), f = cellVec u R I ξ}).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  refine fun f hf => eq_zero_of_forall_inner_cellVec hu R fun I ξ => ?_
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (show cellVec u R I ξ ∈ {f : RowSpace u R | ∃ (I : Finset ℤ) (ξ : ℤ → Bool), f = cellVec u R I ξ} from ⟨I, ξ, rfl⟩)) hf

/-- The conditional expectations tend strongly to the identity. -/
theorem tendsto_rowExp (hu : 0 ≤ u) (R : ℕ) (f : RowSpace u R) :
    Tendsto (fun I : Finset ℤ => rowExp u R (I : Set ℤ) f) atTop (𝓝 f) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf : f ∈ (Submodule.span ℂ {f : RowSpace u R | ∃ (I : Finset ℤ) (ξ : ℤ → Bool), f = cellVec u R I ξ}).topologicalClosure := by
    rw [dense_span_cellVec hu R]; exact Submodule.mem_top
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 2) (half_pos hε)
  have hloc : ∃ I : Finset ℤ, g ∈ lpMeas ℂ ℂ (spinAlg (I : Set ℤ)) 2 (rowLaw u R) := by
    clear hfg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨I, ξ, rfl⟩ := hx
      exact ⟨I, cellVec_mem hu R (fun _ hx => hx) ξ⟩
    | zero => exact ⟨∅, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨I, hI⟩ := hx
      obtain ⟨J, hJ⟩ := hy
      exact ⟨I ∪ J, add_mem (lpMeas_spinAlg_mono (by simp) hI) (lpMeas_spinAlg_mono (by simp) hJ)⟩
    | smul c x _ hx =>
      obtain ⟨I, hI⟩ := hx
      exact ⟨I, Submodule.smul_mem _ _ hI⟩
  obtain ⟨I, hI⟩ := hloc
  filter_upwards [eventually_ge_atTop I] with J hJ
  have h1 : rowExp u R (J : Set ℤ) g = g := rowExp_of_mem (lpMeas_spinAlg_mono (by exact_mod_cast hJ) hI)
  have h2 : rowExp u R (J : Set ℤ) f - f = rowExp u R (J : Set ℤ) (f - g) + (g - f) := by
    rw [map_sub, h1]; abel
  rw [dist_eq_norm, h2]
  rw [dist_eq_norm] at hfg
  calc _ ≤ ‖f - g‖ + ‖g - f‖ := (norm_add_le _ _).trans (add_le_add_left (norm_rowExp_le _ _) _)
    _ < ε := by rw [norm_sub_rev g f]; linarith

end IsingParticleCounting
