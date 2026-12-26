-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.LocalMix
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

/-!
# From finitely many spins to all events of an infinite set of spins

If an event `E` is independent, up to a relative error `ε`, of every assignment on a finite subset of `V`, the same bound holds for
every event that depends on the spins of `V` (`ratio_of_finite`).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*}

/-- The events that depend on finitely many spins of `V`. -/
def finEvents (V : Set S) : Set (Set (S → Bool)) :=
  {A | ∃ V' : Finset S, (V' : Set S) ⊆ V ∧ ∀ σ τ : S → Bool, (∀ x ∈ V', σ x = τ x) → (σ ∈ A ↔ τ ∈ A)}

theorem isSetAlgebra_finEvents (V : Set S) : IsSetAlgebra (finEvents V) where
  empty_mem := ⟨∅, by simp, fun _ _ _ => by simp⟩
  compl_mem := by
    rintro A ⟨V', hV, hA⟩
    exact ⟨V', hV, fun σ τ h => not_congr (hA σ τ h)⟩
  union_mem := by
    classical
    rintro A B ⟨V₁, hV₁, hA⟩ ⟨V₂, hV₂, hB⟩
    refine ⟨V₁ ∪ V₂, by simp [hV₁, hV₂], fun σ τ h => ?_⟩
    exact or_congr (hA σ τ fun x hx => h x (Finset.mem_union_left _ hx))
      (hB σ τ fun x hx => h x (Finset.mem_union_right _ hx))

/-- An event that depends on the spins of a finite set is a finite union of cylinders. -/
theorem eq_biUnion_cyl [DecidableEq S] {V' : Finset S} {A : Set (S → Bool)}
    (hA : ∀ σ τ : S → Bool, (∀ x ∈ V', σ x = τ x) → (σ ∈ A ↔ τ ∈ A)) [DecidablePred (· ∈ A)] :
    A = ⋃ ζ ∈ (asg V').filter (· ∈ A), cyl V' ζ := by
  ext σ
  simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
  constructor
  · intro hσ
    exact ⟨_, ⟨piecewise_mem_asg V' σ, (hA _ _ (mem_cyl_piecewise V' σ)).1 hσ⟩, mem_cyl_piecewise V' σ⟩
  · rintro ⟨ζ, ⟨-, hζ⟩, hσ⟩
    exact (hA σ ζ hσ).2 hζ

theorem measurableSet_spinAlg_cyl_finset {V : Set S} {V' : Finset S} (hV : (V' : Set S) ⊆ V) (ζ : S → Bool) :
    MeasurableSet[spinAlg V] (cyl V' ζ) := by
  have h : cyl V' ζ = ⋂ x ∈ V', (fun σ : S → Bool => σ x) ⁻¹' {ζ x} := by
    ext σ; simp [cyl]
  rw [h]
  refine @Finset.measurableSet_biInter _ _ (spinAlg V) _ V' fun x hx => ?_
  exact (le_iSup₂_of_le x (hV hx) le_rfl : MeasurableSpace.comap (fun σ : S → Bool => σ x) ⊤ ≤ spinAlg V) _
    ⟨{ζ x}, trivial, rfl⟩

theorem spinAlg_eq_generateFrom (V : Set S) : spinAlg V = MeasurableSpace.generateFrom (finEvents V) := by
  classical
  refine le_antisymm (iSup₂_le fun x hx => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨B, -, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨{x}, by simpa using hx, fun σ τ h => ?_⟩
    simp [h x (Finset.mem_singleton_self x)]
  · rintro A ⟨V', hV, hA⟩
    rw [eq_biUnion_cyl hA]
    exact @Finset.measurableSet_biUnion _ _ (spinAlg V) _ _ fun ζ _ => measurableSet_spinAlg_cyl_finset hV ζ

/-- **From finite to infinite sets of spins.** If the joint probability of `E` and an assignment on a finite subset of `V` is the
product of the probabilities up to the relative error `ε`, the same holds for `E` and every event of the spins on `V`. -/
theorem ratio_of_finite [DecidableEq S] {μ : Measure (S → Bool)} [IsFiniteMeasure μ] {E : Set (S → Bool)}
    (hE : MeasurableSet E) (V : Set S) {ε : ℝ}
    (hfin : ∀ V' : Finset S, (V' : Set S) ⊆ V → ∀ ζ : S → Bool,
      |μ.real (E ∩ cyl V' ζ) - μ.real E * μ.real (cyl V' ζ)| ≤ ε * (μ.real E * μ.real (cyl V' ζ)))
    {A : Set (S → Bool)} (hA : MeasurableSet[spinAlg V] A) :
    |μ.real (E ∩ A) - μ.real E * μ.real A| ≤ ε * (μ.real E * μ.real A) := by
  classical
  -- events of finitely many spins
  have hstep : ∀ B ∈ finEvents V, |μ.real (E ∩ B) - μ.real E * μ.real B| ≤ ε * (μ.real E * μ.real B) := by
    rintro B ⟨V', hV, hB⟩
    have hdis : ((asg V').filter (· ∈ B) : Set (S → Bool)).PairwiseDisjoint fun ζ => cyl V' ζ := by
      intro ζ hζ η hη hne
      refine Set.disjoint_left.2 fun σ h1 h2 => hne ?_
      exact eq_of_mem_cyl (Finset.mem_filter.1 (Finset.mem_coe.1 hζ)).1 (Finset.mem_filter.1 (Finset.mem_coe.1 hη)).1 h1 h2
    have e1 : μ.real B = ∑ ζ ∈ (asg V').filter (· ∈ B), μ.real (cyl V' ζ) := by
      conv_lhs => rw [eq_biUnion_cyl hB]
      exact measureReal_biUnion_finset hdis fun ζ _ => measurableSet_cyl V' ζ
    have e2 : μ.real (E ∩ B) = ∑ ζ ∈ (asg V').filter (· ∈ B), μ.real (E ∩ cyl V' ζ) := by
      conv_lhs => rw [eq_biUnion_cyl hB, Set.inter_iUnion₂]
      exact measureReal_biUnion_finset
        (fun ζ hζ η hη hne => (hdis hζ hη hne).mono Set.inter_subset_right Set.inter_subset_right)
        fun ζ _ => hE.inter (measurableSet_cyl V' ζ)
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ζ _ => hfin V' hV ζ)
  -- approximation by these events
  have hle := spinAlg_le V
  have hdense := @Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite (S → Bool) (spinAlg V) (μ.trim hle) (finEvents V) _
    (isSetAlgebra_finEvents V) (spinAlg_eq_generateFrom V)
  have happrox : ∀ δ : ℝ, 0 < δ → ∃ B ∈ finEvents V, |μ.real A - μ.real B| ≤ δ ∧ |μ.real (E ∩ A) - μ.real (E ∩ B)| ≤ δ := by
    intro δ hδ
    obtain ⟨B, hB, hAB⟩ := @Measure.MeasureDense.approx _ (spinAlg V) _ _ hdense A hA
      (@measure_ne_top _ (spinAlg V) (μ.trim hle) (isFiniteMeasure_trim hle) A) δ hδ
    have hBm : MeasurableSet[spinAlg V] B := @Measure.MeasureDense.measurable _ (spinAlg V) _ _ hdense B hB
    have hsym : MeasurableSet[spinAlg V] (symmDiff A B) := @MeasurableSet.symmDiff _ (spinAlg V) _ _ hA hBm
    rw [trim_measurableSet_eq hle hsym] at hAB
    have hAB' : μ.real (symmDiff A B) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hAB.le
    refine ⟨B, hB, (abs_measureReal_sub_le_measureReal_symmDiff (hle _ hA).nullMeasurableSet
      (hle _ hBm).nullMeasurableSet).trans hAB', ?_⟩
    refine (abs_measureReal_sub_le_measureReal_symmDiff (hE.inter (hle _ hA)).nullMeasurableSet
      (hE.inter (hle _ hBm)).nullMeasurableSet).trans
      ((measureReal_mono ?_).trans hAB')
    rw [← Set.inter_symmDiff_distrib_left]
    exact Set.inter_subset_right
  -- the limit
  set m := μ.real E with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hc : 0 < 1 + m + |ε| * m := by positivity
  obtain ⟨B, hB, h1, h2⟩ := happrox (η / (1 + m + |ε| * m)) (div_pos hη hc)
  set δ := η / (1 + m + |ε| * m) with hδ
  have hδ' : δ * (1 + m + |ε| * m) = η := div_mul_cancel₀ _ hc.ne'
  have h3 := hstep B hB
  have h4 : |m * (μ.real A - μ.real B)| ≤ m * δ := by
    rw [abs_mul, abs_of_nonneg hm0]; exact mul_le_mul_of_nonneg_left h1 hm0
  have h5 : |ε * (m * (μ.real A - μ.real B))| ≤ |ε| * (m * δ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  rw [abs_le] at h2 h3 h4 h5 ⊢
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

end IsingParticleCounting
