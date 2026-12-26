-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import Mathlib
public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# Finite sets of spins of a law with the lattice condition: basic rules

Configurations are functions `σ : S → Bool`, ordered pointwise. This file defines the probability of
an assignment on a finite set of sites, conditional probabilities and conditional means, and proves
the rules of finite conditioning: marginals, chain rule, tower property.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

/-- The probability of the assignment `ξ` on `A`. -/
noncomputable def pr (μ : Measure (S → Bool)) (A : Finset S) (ξ : S → Bool) : ℝ := μ.real (cyl A ξ)

/-- The conditional probability of `ξ` on `B`, given `n` on `N` (sites of `N` keep the value `n`). -/
noncomputable def cpr (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B : Finset S)
    (ξ : S → Bool) : ℝ :=
  pr μ (N ∪ B) (N.piecewise n ξ) / pr μ N n

/-- Positive probabilities with the lattice condition of Fortuin, Kasteleyn and Ginibre. -/
structure FKGLaw (μ : Measure (S → Bool)) : Prop where
  prob : IsProbabilityMeasure μ
  pos : ∀ A ξ, 0 < pr μ A ξ
  super : ∀ A ξ η, pr μ A ξ * pr μ A η ≤ pr μ A (ξ ⊓ η) * pr μ A (ξ ⊔ η)

/-- The assignment `b` on `B` and `c` on the rest. -/
def two (B : Finset S) (b c : Bool) : S → Bool := B.piecewise (fun _ => b) (fun _ => c)

/-- The logarithm of the cross ratio of constant signs on `B` and `V`, given `n` on `N`. -/
noncomputable def Gam (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B V : Finset S) : ℝ :=
  Real.log (cpr μ N n (B ∪ V) (two B true true) * cpr μ N n (B ∪ V) (two B false false) /
    (cpr μ N n (B ∪ V) (two B true false) * cpr μ N n (B ∪ V) (two B false true)))

/-- The conditional mean of `f`, given `n` on `N`. -/
noncomputable def cex (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool)
    (f : (S → Bool) → ℝ) : ℝ :=
  (∫ σ in cyl N n, f σ ∂μ) / pr μ N n

/-- The assignments on `A`, each one extended by `false` outside `A`. -/
def asg (A : Finset S) : Finset (S → Bool) :=
  A.powerset.map ⟨fun t x => decide (x ∈ t), fun s t h => by
    ext x; simpa using congrFun h x⟩

/-! ### Cylinders -/

omit [DecidableEq S] in
theorem mem_cyl {A : Finset S} {ξ σ : S → Bool} : σ ∈ cyl A ξ ↔ ∀ x ∈ A, σ x = ξ x := Iff.rfl

omit [DecidableEq S] in
theorem self_mem_cyl (A : Finset S) (ξ : S → Bool) : ξ ∈ cyl A ξ := fun _ _ => rfl

omit [DecidableEq S] in
/-- The set of configurations with prescribed values on a finite set is measurable. -/
theorem measurableSet_cyl (A : Finset S) (ξ : S → Bool) : MeasurableSet (cyl A ξ) := by
  have h : cyl A ξ = ⋂ x ∈ A, (fun σ : S → Bool => σ x) ⁻¹' {ξ x} := by
    ext σ; simp [cyl]
  rw [h]
  exact Finset.measurableSet_biInter A fun x _ => measurable_pi_apply x (measurableSet_singleton _)

omit [DecidableEq S] in
theorem cyl_congr {A : Finset S} {ξ η : S → Bool} (h : ∀ x ∈ A, ξ x = η x) : cyl A ξ = cyl A η := by
  ext σ
  exact ⟨fun hs x hx => (hs x hx).trans (h x hx), fun hs x hx => (hs x hx).trans (h x hx).symm⟩

omit [DecidableEq S] in
theorem cyl_anti {A B : Finset S} (h : A ⊆ B) (ξ : S → Bool) : cyl B ξ ⊆ cyl A ξ :=
  fun _ hs x hx => hs x (h hx)

/-- Values `n` on `N` and `ξ` on the rest of `B`. -/
theorem cyl_union (N B : Finset S) (n ξ : S → Bool) :
    cyl (N ∪ B) (N.piecewise n ξ) = cyl N n ∩ cyl (B \ N) ξ := by
  ext σ
  simp only [Set.mem_inter_iff, mem_cyl]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simpa [hx] using h x (Finset.mem_union_left _ hx)
    · have hx' := Finset.mem_sdiff.1 hx
      simpa [hx'.2] using h x (Finset.mem_union_right _ hx'.1)
  · rintro ⟨h1, h2⟩ x hx
    by_cases hN : x ∈ N
    · simpa [hN] using h1 x hN
    · simpa [hN] using h2 x (Finset.mem_sdiff.2 ⟨(Finset.mem_union.1 hx).resolve_left hN, hN⟩)

omit [DecidableEq S] in
theorem pr_congr (μ : Measure (S → Bool)) {A : Finset S} {ξ η : S → Bool}
    (h : ∀ x ∈ A, ξ x = η x) : pr μ A ξ = pr μ A η := by
  rw [pr, pr, cyl_congr h]

omit [DecidableEq S] in
theorem cex_congr_left (μ : Measure (S → Bool)) {N : Finset S} {n n' : S → Bool}
    (h : ∀ x ∈ N, n x = n' x) (f : (S → Bool) → ℝ) : cex μ N n f = cex μ N n' f := by
  rw [cex, cex, cyl_congr h, pr_congr μ h]

omit [DecidableEq S] in
/-- The conditional mean given the spins on `N` depends on the spins on `N` only. -/
theorem dependsOn_cex (μ : Measure (S → Bool)) (N : Finset S) (f : (S → Bool) → ℝ) :
    DependsOn (fun σ => cex μ N σ f) (N : Set S) :=
  fun _ _ h => cex_congr_left μ (fun x hx => h x hx) f

theorem cpr_congr (μ : Measure (S → Bool)) {N B : Finset S} {n n' ξ ξ' : S → Bool}
    (hn : ∀ x ∈ N, n x = n' x) (hξ : ∀ x ∈ B, x ∉ N → ξ x = ξ' x) :
    cpr μ N n B ξ = cpr μ N n' B ξ' := by
  rw [cpr, cpr, pr_congr μ hn]
  congr 1
  refine pr_congr μ fun x hx => ?_
  by_cases hN : x ∈ N
  · simp [hN, hn x hN]
  · simp [hN, hξ x ((Finset.mem_union.1 hx).resolve_left hN) hN]

/-- Sites of `N` can be removed from the set of the new sites. -/
theorem cpr_sdiff (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B : Finset S)
    (ξ : S → Bool) : cpr μ N n (B \ N) ξ = cpr μ N n B ξ := by
  rw [cpr, cpr, Finset.union_sdiff_self_eq_union]

theorem dependsOn_cpr (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B : Finset S) :
    DependsOn (cpr μ N n B) (B : Set S) :=
  fun _ _ h => cpr_congr μ (fun _ _ => rfl) fun x hx _ => h x hx

theorem dependsOn_cpr_left (μ : Measure (S → Bool)) (N B : Finset S) (ξ : S → Bool) :
    DependsOn (fun σ => cpr μ N σ B ξ) (N : Set S) :=
  fun _ _ h => cpr_congr μ (fun x hx => h x hx) fun _ _ _ => rfl

/-! ### Assignments on a finite set -/

theorem mem_asg {A : Finset S} {ξ : S → Bool} : ξ ∈ asg A ↔ ∀ x, x ∉ A → ξ x = false := by
  simp only [asg, Finset.mem_map, Finset.mem_powerset]
  constructor
  · rintro ⟨t, ht, rfl⟩ x hx
    exact decide_eq_false fun h => hx (ht h)
  · intro h
    refine ⟨A.filter fun x => ξ x = true, Finset.filter_subset _ _, ?_⟩
    funext x
    change decide (x ∈ A.filter fun x => ξ x = true) = ξ x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [h x hx]

theorem piecewise_mem_asg (A : Finset S) (ξ : S → Bool) :
    A.piecewise ξ (fun _ => false) ∈ asg A :=
  mem_asg.2 fun x hx => by simp [hx]

theorem mem_cyl_piecewise (A : Finset S) (σ : S → Bool) :
    σ ∈ cyl A (A.piecewise σ fun _ => false) := fun x hx => by simp [hx]

/-- Every configuration agrees on `A` with exactly one assignment. -/
theorem eq_of_mem_cyl {A : Finset S} {ξ η σ : S → Bool} (hξ : ξ ∈ asg A) (hη : η ∈ asg A)
    (h1 : σ ∈ cyl A ξ) (h2 : σ ∈ cyl A η) : ξ = η := by
  funext x
  by_cases hx : x ∈ A
  · exact (h1 x hx).symm.trans (h2 x hx)
  · rw [mem_asg.1 hξ x hx, mem_asg.1 hη x hx]

theorem cyl_eq_biUnion (N B : Finset S) (n : S → Bool) :
    cyl N n = ⋃ ξ ∈ asg (B \ N), cyl (N ∪ B) (N.piecewise n ξ) := by
  ext σ
  simp only [Set.mem_iUnion, cyl_union, Set.mem_inter_iff, exists_prop]
  exact ⟨fun h => ⟨_, piecewise_mem_asg _ σ, h, mem_cyl_piecewise _ σ⟩, fun ⟨_, _, h, _⟩ => h⟩

theorem pairwiseDisjoint_cyl (N B : Finset S) (n : S → Bool) :
    (asg (B \ N) : Set (S → Bool)).PairwiseDisjoint
      fun ξ => cyl (N ∪ B) (N.piecewise n ξ) := by
  intro ξ hξ η hη hne
  refine Set.disjoint_left.2 fun σ h1 h2 => hne ?_
  simp only [cyl_union] at h1 h2
  exact eq_of_mem_cyl hξ hη h1.2 h2.2

/-! ### Functions of finitely many spins -/

/-- A function of finitely many spins is a finite sum of indicators. -/
theorem eq_sum_indicator {f : (S → Bool) → ℝ} {A : Finset S} (hf : DependsOn f (A : Set S)) :
    f = fun σ => ∑ ξ ∈ asg A, (cyl A ξ).indicator (fun _ => f ξ) σ := by
  funext σ
  rw [Finset.sum_eq_single_of_mem _ (piecewise_mem_asg A σ)]
  · rw [Set.indicator_of_mem (mem_cyl_piecewise A σ)]
    exact hf fun x hx => mem_cyl_piecewise A σ x hx
  · intro η hη hne
    refine Set.indicator_of_notMem (fun h => hne ?_) _
    exact eq_of_mem_cyl hη (piecewise_mem_asg A σ) h (mem_cyl_piecewise A σ)

/-- A function of finitely many spins is integrable. -/
theorem integrable_of_dependsOn (μ : Measure (S → Bool)) [IsFiniteMeasure μ]
    {f : (S → Bool) → ℝ} {A : Finset S} (hf : DependsOn f (A : Set S)) : Integrable f μ := by
  rw [eq_sum_indicator hf]
  exact integrable_finsetSum _ fun ξ _ => (integrable_const _).indicator (measurableSet_cyl A ξ)

omit [DecidableEq S] in
theorem dependsOn_mono {f : (S → Bool) → ℝ} {A B : Finset S} (h : A ⊆ B)
    (hf : DependsOn f (A : Set S)) : DependsOn f (B : Set S) :=
  fun _ _ hx => hf fun x hxA => hx x (h hxA)

omit [DecidableEq S] in
theorem dependsOn_op₂ {f g : (S → Bool) → ℝ} {A : Finset S} (op : ℝ → ℝ → ℝ)
    (hf : DependsOn f (A : Set S)) (hg : DependsOn g (A : Set S)) :
    DependsOn (fun σ => op (f σ) (g σ)) (A : Set S) :=
  fun _ _ hx => by simp only [hf hx, hg hx]

omit [DecidableEq S] in
theorem dependsOn_op {f : (S → Bool) → ℝ} {A : Finset S} (op : ℝ → ℝ)
    (hf : DependsOn f (A : Set S)) : DependsOn (fun σ => op (f σ)) (A : Set S) :=
  fun _ _ hx => by simp only [hf hx]

omit [DecidableEq S] in
theorem dependsOn_indicator_cyl (A : Finset S) (ξ : S → Bool) :
    DependsOn ((cyl A ξ).indicator fun _ => (1 : ℝ)) (A : Set S) := by
  classical
  intro σ τ h
  have : σ ∈ cyl A ξ ↔ τ ∈ cyl A ξ :=
    forall₂_congr fun x hx => by rw [h x hx]
  simp only [Set.indicator_apply, this]

/-! ### Sums over the assignments of additional sites -/

/-- An integral over a cylinder is the sum over the assignments of the additional sites. -/
theorem setIntegral_cyl_eq_sum (μ : Measure (S → Bool)) {f : (S → Bool) → ℝ} (hf : Integrable f μ)
    (N B : Finset S) (n : S → Bool) :
    ∫ σ in cyl N n, f σ ∂μ =
      ∑ ξ ∈ asg (B \ N), ∫ σ in cyl (N ∪ B) (N.piecewise n ξ), f σ ∂μ := by
  conv_lhs => rw [cyl_eq_biUnion N B n]
  exact integral_biUnion_finset _ (fun ξ _ => measurableSet_cyl _ _) (pairwiseDisjoint_cyl N B n)
    fun ξ _ => hf.integrableOn

/-- The probability on a smaller set is the sum over the assignments of the additional sites. -/
theorem pr_eq_sum (μ : Measure (S → Bool)) [IsFiniteMeasure μ] (N B : Finset S) (n : S → Bool) :
    pr μ N n = ∑ ξ ∈ asg (B \ N), pr μ (N ∪ B) (N.piecewise n ξ) := by
  have h := setIntegral_cyl_eq_sum μ (integrable_const (1 : ℝ)) N B n
  simpa [pr, Measure.real] using h

omit [DecidableEq S] in
theorem pr_nonneg (μ : Measure (S → Bool)) (A : Finset S) (ξ : S → Bool) : 0 ≤ pr μ A ξ :=
  measureReal_nonneg

omit [DecidableEq S] in
theorem pr_empty (μ : Measure (S → Bool)) [IsProbabilityMeasure μ] (ξ : S → Bool) :
    pr μ ∅ ξ = 1 := by
  simp [pr, cyl]

theorem cpr_nonneg (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B : Finset S)
    (ξ : S → Bool) : 0 ≤ cpr μ N n B ξ := div_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _)

namespace FKGLaw

variable {μ : Measure (S → Bool)}

omit [DecidableEq S] in
theorem pr_ne_zero (h : FKGLaw μ) (A : Finset S) (ξ : S → Bool) : pr μ A ξ ≠ 0 := (h.pos A ξ).ne'

theorem cpr_pos (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S) (ξ : S → Bool) :
    0 < cpr μ N n B ξ := div_pos (h.pos _ _) (h.pos _ _)

/-- A conditional probability is at most one. -/
theorem cpr_le_one (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S) (ξ : S → Bool) :
    cpr μ N n B ξ ≤ 1 := by
  have := h.prob
  refine (div_le_one (h.pos _ _)).2 (measureReal_mono ?_)
  rw [cyl_union]
  exact Set.inter_subset_left

/-- Conditional probabilities satisfy the lattice condition again. -/
theorem cpr_super (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S) (ξ η : S → Bool) :
    cpr μ N n B ξ * cpr μ N n B η ≤ cpr μ N n B (ξ ⊓ η) * cpr μ N n B (ξ ⊔ η) := by
  have hi : N.piecewise n ξ ⊓ N.piecewise n η = N.piecewise n (ξ ⊓ η) := by
    funext x; by_cases hx : x ∈ N <;> simp [hx]
  have hs : N.piecewise n ξ ⊔ N.piecewise n η = N.piecewise n (ξ ⊔ η) := by
    funext x; by_cases hx : x ∈ N <;> simp [hx]
  have key := h.super (N ∪ B) (N.piecewise n ξ) (N.piecewise n η)
  rw [hi, hs] at key
  simp only [cpr, div_mul_div_comm]
  exact div_le_div_of_nonneg_right key (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _))

/-- The conditional probabilities of the assignments on `B` have the sum one. -/
theorem sum_cpr (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S) :
    ∑ ξ ∈ asg (B \ N), cpr μ N n B ξ = 1 := by
  have := h.prob
  simp only [cpr, ← Finset.sum_div]
  rw [← pr_eq_sum, div_self (h.pr_ne_zero _ _)]

/-- The chain rule for conditional probabilities. -/
theorem cpr_union (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B C : Finset S) (ξ : S → Bool) :
    cpr μ N n (B ∪ C) ξ = cpr μ N n B ξ * cpr μ (N ∪ B) (N.piecewise n ξ) C ξ := by
  have e : (N ∪ B).piecewise (N.piecewise n ξ) ξ = N.piecewise n ξ := by
    funext x; by_cases hx : x ∈ N <;> by_cases hB : x ∈ B <;> simp [hx, hB]
  rw [cpr, cpr, cpr, e, Finset.union_assoc]
  have h1 := h.pr_ne_zero (N ∪ B) (N.piecewise n ξ)
  have h2 := h.pr_ne_zero N n
  field_simp

/-- Conditional marginals: sum over the assignments of additional sites. -/
theorem cpr_eq_sum (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B C : Finset S) (ξ : S → Bool) :
    cpr μ N n B ξ =
      ∑ χ ∈ asg (C \ (N ∪ B)), cpr μ N n (B ∪ C) (B.piecewise ξ χ) := by
  have := h.prob
  simp only [cpr, ← Finset.sum_div]
  rw [pr_eq_sum μ (N ∪ B) C, Finset.union_assoc]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => pr_congr μ fun x _ => ?_
  by_cases hx : x ∈ N <;> by_cases hB : x ∈ B <;> simp [hx, hB]

/-! ### Conditional means -/

omit [DecidableEq S] in
/-- The conditional mean is the integral for the conditional measure. -/
theorem cex_eq_integral_cond (_h : FKGLaw μ) (N : Finset S) (n : S → Bool)
    (f : (S → Bool) → ℝ) : cex μ N n f = ∫ σ, f σ ∂(ProbabilityTheory.cond μ (cyl N n)) := by
  rw [cex, ProbabilityTheory.cond, integral_smul_measure, pr, Measure.real, div_eq_inv_mul,
    ENNReal.toReal_inv, smul_eq_mul]

omit [DecidableEq S] in
theorem isProbabilityMeasure_cond (h : FKGLaw μ) (N : Finset S) (n : S → Bool) :
    IsProbabilityMeasure (ProbabilityTheory.cond μ (cyl N n)) := by
  have := h.prob
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 => h.pr_ne_zero N n ?_
  simp [pr, Measure.real, h0]

/-- The conditional mean of a function of the spins on `B` as a finite sum. -/
theorem cex_eq_sum (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S)
    {f : (S → Bool) → ℝ} (hf : DependsOn f ((N ∪ B : Finset S) : Set S)) :
    cex μ N n f = ∑ ξ ∈ asg (B \ N), cpr μ N n B ξ * f (N.piecewise n ξ) := by
  have := h.prob
  rw [cex, setIntegral_cyl_eq_sum μ (integrable_of_dependsOn μ hf) N B n, Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have e : ∫ σ in cyl (N ∪ B) (N.piecewise n ξ), f σ ∂μ =
      ∫ _σ in cyl (N ∪ B) (N.piecewise n ξ), f (N.piecewise n ξ) ∂μ :=
    setIntegral_congr_fun (measurableSet_cyl _ _) fun σ hσ => hf fun x hx => hσ x hx
  rw [e, setIntegral_const, smul_eq_mul, cpr, div_mul_eq_mul_div]
  rfl

omit [DecidableEq S] in
theorem cex_congr_fun (_h : FKGLaw μ) {N : Finset S} {n : S → Bool} {f g : (S → Bool) → ℝ}
    (hfg : ∀ σ ∈ cyl N n, f σ = g σ) : cex μ N n f = cex μ N n g := by
  rw [cex, cex, setIntegral_congr_fun (measurableSet_cyl _ _) hfg]

omit [DecidableEq S] in
theorem cex_const (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (c : ℝ) :
    cex μ N n (fun _ => c) = c := by
  have := h.isProbabilityMeasure_cond N n
  rw [h.cex_eq_integral_cond]
  simp

theorem integrable_cond (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {f : (S → Bool) → ℝ}
    {A : Finset S} (hf : DependsOn f (A : Set S)) :
    Integrable f (ProbabilityTheory.cond μ (cyl N n)) := by
  have := h.isProbabilityMeasure_cond N n
  exact integrable_of_dependsOn _ hf

theorem cex_add (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {f g : (S → Bool) → ℝ}
    {A : Finset S} (hf : DependsOn f (A : Set S)) (hg : DependsOn g (A : Set S)) :
    cex μ N n (fun σ => f σ + g σ) = cex μ N n f + cex μ N n g := by
  simp only [h.cex_eq_integral_cond]
  exact integral_add (h.integrable_cond N n hf) (h.integrable_cond N n hg)

theorem cex_sub (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {f g : (S → Bool) → ℝ}
    {A : Finset S} (hf : DependsOn f (A : Set S)) (hg : DependsOn g (A : Set S)) :
    cex μ N n (fun σ => f σ - g σ) = cex μ N n f - cex μ N n g := by
  simp only [h.cex_eq_integral_cond]
  exact integral_sub (h.integrable_cond N n hf) (h.integrable_cond N n hg)

omit [DecidableEq S] in
theorem cex_const_mul (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (c : ℝ)
    (f : (S → Bool) → ℝ) : cex μ N n (fun σ => c * f σ) = c * cex μ N n f := by
  simp only [h.cex_eq_integral_cond]
  exact integral_const_mul c f

omit [DecidableEq S] in
theorem cex_neg (h : FKGLaw μ) (N : Finset S) (n : S → Bool)
    (f : (S → Bool) → ℝ) : cex μ N n (fun σ => -f σ) = -cex μ N n f := by
  simp only [h.cex_eq_integral_cond]
  exact integral_neg f

/-- The conditional mean preserves inequalities between functions of finitely many spins. -/
theorem cex_le_cex (h : FKGLaw μ) {N : Finset S} {n : S → Bool} {f g : (S → Bool) → ℝ}
    {A : Finset S} (hf : DependsOn f (A : Set S)) (hg : DependsOn g (A : Set S))
    (hfg : ∀ σ ∈ cyl N n, f σ ≤ g σ) : cex μ N n f ≤ cex μ N n g := by
  have := h.prob
  refine div_le_div_of_nonneg_right ?_ (pr_nonneg _ _ _)
  exact setIntegral_mono_on (integrable_of_dependsOn μ hf).integrableOn
    (integrable_of_dependsOn μ hg).integrableOn (measurableSet_cyl _ _) hfg

omit [DecidableEq S] in
theorem abs_cex_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (f : (S → Bool) → ℝ) :
    |cex μ N n f| ≤ cex μ N n (fun σ => |f σ|) := by
  simp only [h.cex_eq_integral_cond]
  exact abs_integral_le_integral_abs

omit [DecidableEq S] in
/-- A function of the spins on `N` is known, given these spins. -/
theorem cex_of_dependsOn (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {f : (S → Bool) → ℝ}
    (hf : DependsOn f (N : Set S)) : cex μ N n f = f n := by
  rw [h.cex_congr_fun (g := fun _ => f n) fun σ hσ => hf fun x hx => hσ x hx, h.cex_const]

/-- A conditional probability is the conditional mean of an indicator. -/
theorem cpr_eq_cex (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S) (ξ : S → Bool) :
    cpr μ N n B ξ = cex μ N n ((cyl (B \ N) ξ).indicator fun _ => 1) := by
  have := h.prob
  rw [cpr, cex, setIntegral_indicator (measurableSet_cyl _ _), setIntegral_const, ← cyl_union]
  simp [pr]

/-- **Tower property**: the conditional mean of a conditional mean, given more spins. -/
theorem cex_tower (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (B : Finset S)
    {f : (S → Bool) → ℝ} (hf : Integrable f μ) :
    cex μ N n (fun σ => cex μ (N ∪ B) σ f) = cex μ N n f := by
  rw [h.cex_eq_sum N n B (dependsOn_cex μ (N ∪ B) f), cex, setIntegral_cyl_eq_sum μ hf N B n,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h1 := h.pr_ne_zero (N ∪ B) (N.piecewise n ξ)
  have h2 := h.pr_ne_zero N n
  rw [cex, cpr]
  field_simp

/-- Tower property for conditional probabilities of assignments off the new sites. -/
theorem cex_cpr (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B C : Finset S}
    (hC : Disjoint C B) (ξ : S → Bool) :
    cex μ N n (fun σ => cpr μ (N ∪ B) σ C ξ) = cpr μ N n C ξ := by
  have := h.prob
  have e : C \ (N ∪ B) = C \ N := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, Finset.disjoint_left.1 hC hx.1⟩⟩
  simp only [h.cpr_eq_cex, e]
  exact h.cex_tower N n B (integrable_of_dependsOn μ (dependsOn_indicator_cyl _ _))

/-- The conditional law of the spins off `N`, given `n` on `N`, has positive probabilities with the
lattice condition again. -/
theorem cond_free (h : FKGLaw μ) (N : Finset S) (n : S → Bool) :
    FKGLaw ((ProbabilityTheory.cond μ (cyl N n)).map
      fun (σ : S → Bool) (x : {x // x ∉ N}) => σ x) := by
  have := h.prob
  have := h.isProbabilityMeasure_cond N n
  have hm : Measurable fun (σ : S → Bool) (x : {x // x ∉ N}) => σ x :=
    Measurable.of_eval fun x => measurable_pi_apply (x : S)
  let ext : ({x // x ∉ N} → Bool) → S → Bool := fun ξ x => if hx : x ∉ N then ξ ⟨x, hx⟩ else false
  have key : ∀ (A : Finset {x // x ∉ N}) (ξ : {x // x ∉ N} → Bool),
      pr ((ProbabilityTheory.cond μ (cyl N n)).map
        fun (σ : S → Bool) (x : {x // x ∉ N}) => σ x) A ξ =
      cpr μ N n (A.map (Function.Embedding.subtype _)) (ext ξ) := by
    intro A ξ
    set B := A.map (Function.Embedding.subtype fun x => x ∉ N) with hB
    have hBN : B \ N = B := by
      refine Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun x hx => ?_)
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
      exact y.2
    have hpre : (fun (σ : S → Bool) (x : {x // x ∉ N}) => σ x) ⁻¹' cyl A ξ = cyl B (ext ξ) := by
      ext σ
      simp only [Set.mem_preimage, mem_cyl]
      constructor
      · intro hσ x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        simpa [ext, y.2] using hσ y hy
      · intro hσ y hy
        simpa [ext, y.2] using hσ y (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    rw [pr, map_measureReal_apply hm (measurableSet_cyl A ξ), hpre, h.cpr_eq_cex, hBN,
      h.cex_eq_integral_cond, integral_indicator_const _ (measurableSet_cyl _ _), smul_eq_mul,
      mul_one]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun A ξ => ?_, fun A ξ η => ?_⟩
  · rw [key]; exact h.cpr_pos _ _ _ _
  · have hi : ext (ξ ⊓ η) = ext ξ ⊓ ext η := by
      funext x; by_cases hx : x ∈ N <;> simp [ext, hx]
    have hs : ext (ξ ⊔ η) = ext ξ ⊔ ext η := by
      funext x; by_cases hx : x ∈ N <;> simp [ext, hx]
    rw [key, key, key, key, hi, hs]
    exact h.cpr_super _ _ _ _ _

end FKGLaw

end IsingParticleCounting
