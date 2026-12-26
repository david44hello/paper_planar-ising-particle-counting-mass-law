-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.RowLimit

@[expose] public section

/-!
# The law of a box as a conditional law

In infinite volume the spins in a finite set `Λ`, given plus spins on the outer boundary of `Λ`, have the law of the box `Λ` with plus
spins outside.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs

section Limit
variable {β h : ℝ} {μ : ProbabilityMeasure Config}

/-! ### The law given plus spins around a box -/

theorem mem_outerBdry {Λ : Finset Site} {y : Site} : y ∈ outerBdry Λ ↔ y ∉ Λ ∧ ∃ x ∈ Λ, Adj x y := by
  simp only [outerBdry, Finset.mem_sdiff, Finset.mem_biUnion, mem_nbrs, and_comm]

/-- In a larger box the spins in `Λ`, given plus spins on the outer boundary of `Λ`, have the law of the box `Λ`. -/
theorem boxMean_outer {Λ Δ : Finset Site} (hΔ : Λ ∪ outerBdry Λ ⊆ Δ) {F : Config → ℝ} (hF : DependsOn F (Λ : Set Site)) :
    boxMean (nnCoupling β) .plus (fun _ => h) Δ (fun σ => (cyl (outerBdry Λ) fun _ => true).indicator (fun _ => 1) σ * F σ) =
      boxPr β h Δ (outerBdry Λ) (fun _ => true) * boxMean (nnCoupling β) .plus (fun _ => h) Λ F := by
  classical
  have hΛΔ : Λ ⊆ Δ := Finset.subset_union_left.trans hΔ
  set J := boxJ (nnCoupling β) Δ with hJ
  set g := boxField (nnCoupling β) .plus (fun _ => h) Δ with hg
  let q : Δ → Prop := fun x => (x : Site) ∈ Λ
  let e : {v : Δ // q v} ≃ Λ :=
    { toFun := fun v => ⟨v.1, v.2⟩
      invFun := fun v => ⟨⟨v.1, hΛΔ v.2⟩, v.2⟩
      left_inv := fun v => rfl
      right_inv := fun v => rfl }
  let G : ({v : Δ // ¬ q v} → Bool) → ℝ := fun η => if ∀ v : {v : Δ // ¬ q v}, (v.1 : Site) ∈ outerBdry Λ → η v = true then 1 else 0
  let F' : ({v : Δ // q v} → Bool) → ℝ := fun ξ => F (LatticeGibbs.extend Λ fun x => ξ (e.symm x))
  have hJs : ∀ x y, J x y = J y x := fun x y => nnCoupling_comm β _ _
  have hG : ∀ σ : Δ → Bool, (cyl (outerBdry Λ) fun _ => true).indicator (fun _ => (1 : ℝ)) (LatticeGibbs.extend Δ σ) =
      G fun v => σ v := by
    intro σ
    have hiff : LatticeGibbs.extend Δ σ ∈ cyl (outerBdry Λ) (fun _ => true) ↔
        ∀ v : {v : Δ // ¬ q v}, (v.1 : Site) ∈ outerBdry Λ → σ v = true := by
      constructor
      · intro hh v hv
        have := hh _ hv
        rwa [extend_of_mem _ v.1.2] at this
      · intro hh x hx
        have hxΔ : x ∈ Δ := hΔ (Finset.mem_union_right _ hx)
        rw [extend_of_mem _ hxΔ]
        exact hh ⟨⟨x, hxΔ⟩, (mem_outerBdry.1 hx).1⟩ hx
    simp only [G]
    by_cases hh : LatticeGibbs.extend Δ σ ∈ cyl (outerBdry Λ) (fun _ => true)
    · rw [Set.indicator_of_mem hh, ite_eq_left (hiff.1 hh)]
    · rw [Set.indicator_of_notMem hh, ite_eq_right fun h' => hh (hiff.2 h')]
  have hF' : ∀ σ : Δ → Bool, F (LatticeGibbs.extend Δ σ) = F' fun v => σ v := fun σ => hF fun x hx => by
    have hx' : x ∈ Λ := hx
    rw [extend_of_mem _ (hΛΔ hx'), extend_of_mem _ hx']
    rfl
  have hinner : ∀ η, G η ≠ 0 → ∀ F₁ : (Λ → Bool) → ℝ,
      ∑ ξ, weight (fun u v : {v : Δ // q v} => J u v) (inducedField q J g η) ξ * F₁ (fun x => ξ (e.symm x)) =
      ∑ ξ, weight (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) ξ * F₁ ξ := by
    intro η hη F₁
    have hplus : ∀ v : {v : Δ // ¬ q v}, (v.1 : Site) ∈ outerBdry Λ → η v = true := by
      by_contra hh
      exact hη (ite_eq_right hh)
    have hind : ∀ u : {v : Δ // q v}, inducedField q J g η u = boxField (nnCoupling β) .plus (fun _ => h) Λ (e u) := by
      intro u
      have h1 : ∀ v : {v : Δ // ¬ q v}, J u v * spin (η v) = nnCoupling β (u.1 : Site) (v.1 : Site) := by
        intro v
        by_cases hadj : Adj (u.1 : Site) (v.1 : Site)
        · rw [hplus v (mem_outerBdry.2 ⟨v.2, _, u.2, hadj⟩)]
          simp [hJ, boxJ, spin]
        · simp [hJ, boxJ, nnCoupling_eq_zero hadj]
      have h2 : ∑ v : {v : Δ // ¬ q v}, nnCoupling β (u.1 : Site) (v.1 : Site) + ∑ y ∈ Λ, nnCoupling β (u.1 : Site) y =
          ∑ y ∈ Δ, nnCoupling β (u.1 : Site) y := by
        rw [← Finset.sum_coe_sort Δ, ← Finset.sum_coe_sort Λ, ← Fintype.sum_subtype_add_sum_subtype q, add_comm]
        congr 1
        exact (Equiv.sum_comp e fun y : Λ => nnCoupling β (u.1 : Site) y).symm
      unfold inducedField
      rw [Finset.sum_congr rfl fun v _ => h1 v]
      change h + (∑' y, nnCoupling β (u.1 : Site) y - ∑ y ∈ Δ, nnCoupling β (u.1 : Site) y) + _ =
        h + (∑' y, nnCoupling β (u.1 : Site) y - ∑ y ∈ Λ, nnCoupling β (u.1 : Site) y)
      linarith
    let lift : (Λ → Bool) ≃ ({v : Δ // q v} → Bool) := e.symm.arrowCongr (Equiv.refl Bool)
    rw [← Equiv.sum_comp lift]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have h3 : ∀ v, lift ξ v = ξ (e v) := fun v => rfl
    have h4 : (fun x => lift ξ (e.symm x)) = ξ := by
      funext x
      rw [h3, Equiv.apply_symm_apply]
    rw [h4]
    congr 1
    simp only [weight, interaction, h3, hind]
    rw [← Equiv.sum_comp e fun u => boxField (nnCoupling β) .plus (fun _ => h) Λ u * spin (ξ u),
      ← Equiv.sum_comp e fun u => ∑ v, boxJ (nnCoupling β) Λ u v * (spin (ξ u) * spin (ξ v))]
    congr 3
    exact Finset.sum_congr rfl fun u _ =>
      Equiv.sum_comp e fun v => boxJ (nnCoupling β) Λ (e u) v * (spin (ξ (e u)) * spin (ξ v))
  have hsplit := sum_weight_split q J hJs g F' G
  have hsplit1 := sum_weight_split q J hJs g (fun _ => 1) G
  have hA : ∀ η, outerWeight q J g η * (G η * ∑ ξ, weight (fun u v : {v : Δ // q v} => J u v) (inducedField q J g η) ξ * F' ξ) =
      outerWeight q J g η * G η * ∑ ξ, weight (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) ξ *
        F (LatticeGibbs.extend Λ ξ) := by
    intro η
    by_cases hη : G η = 0
    · rw [hη]; ring
    · rw [hinner η hη fun ξ => F (LatticeGibbs.extend Λ ξ)]; ring
  have hB : ∀ η, outerWeight q J g η * (G η * ∑ ξ, weight (fun u v : {v : Δ // q v} => J u v) (inducedField q J g η) ξ * 1) =
      outerWeight q J g η * G η * boxZ β h Λ := by
    intro η
    by_cases hη : G η = 0
    · rw [hη]; ring
    · rw [hinner η hη fun _ => 1]
      simp only [mul_one]
      rw [← mul_assoc]
      rfl
  rw [Finset.sum_congr rfl fun η _ => hA η, ← Finset.sum_mul] at hsplit
  rw [Finset.sum_congr rfl fun η _ => hB η, ← Finset.sum_mul] at hsplit1
  simp only [one_mul] at hsplit1
  have hZΛ := (boxZ_pos β h Λ).ne'
  have hZΔ := (boxZ_pos β h Δ).ne'
  have e1 : boxMean (nnCoupling β) .plus (fun _ => h) Δ
      (fun σ => (cyl (outerBdry Λ) fun _ => true).indicator (fun _ => 1) σ * F σ) =
      (∑ σ, weight J g σ * (F' (fun v => σ v) * G fun v => σ v)) / boxZ β h Δ := by
    unfold boxMean gibbsMean
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    change weight J g σ * ((cyl (outerBdry Λ) fun _ => true).indicator (fun _ => (1 : ℝ)) (LatticeGibbs.extend Δ σ) *
      F (LatticeGibbs.extend Δ σ)) = _
    rw [hG, hF', mul_comm (G _)]
  have e2 : boxPr β h Δ (outerBdry Λ) (fun _ => true) = (∑ σ, weight J g σ * G fun v => σ v) / boxZ β h Δ := by
    rw [boxPr_eq]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [hG]
  have e3 : boxMean (nnCoupling β) .plus (fun _ => h) Λ F =
      (∑ ξ, weight (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) ξ * F (LatticeGibbs.extend Λ ξ)) /
        boxZ β h Λ := rfl
  rw [e1, e2, e3, hsplit, hsplit1]
  field_simp

/-- Given plus spins on the outer boundary of `Λ` the mean of a function of the spins in `Λ` is the mean in the box `Λ`. -/
theorem cex_outerBdry (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) (Λ : Finset Site)
    {F : Config → ℝ} (hF : DependsOn F (Λ : Set Site)) :
    cex (μ : Measure Config) (outerBdry Λ) (fun _ => true) F = boxMean (nnCoupling β) .plus (fun _ => h) Λ F := by
  classical
  have hloc : Local F := ⟨Λ, fun σ τ hs => hF fun x hx => hs x hx⟩
  have hprod : Local fun σ => (cyl (outerBdry Λ) fun _ => true).indicator (fun _ => (1 : ℝ)) σ * F σ :=
    (local_indicator_cyl (outerBdry Λ) fun _ => true).prod hloc
  have h1 := hμ _ hprod
  have h2 := (tendsto_boxPr hμ (outerBdry Λ) fun _ => true).mul_const (boxMean (nnCoupling β) .plus (fun _ => h) Λ F)
  have h3 := tendsto_nhds_unique_of_eventuallyEq h1 h2
    ((eventually_ge_atTop (Λ ∪ outerBdry Λ)).mono fun Δ hΔ => boxMean_outer hΔ hF)
  have h4 : ∫ σ in cyl (outerBdry Λ) fun _ => true, F σ ∂(μ : Measure Config) =
      ∫ σ, (cyl (outerBdry Λ) fun _ => true).indicator (fun _ => (1 : ℝ)) σ * F σ ∂(μ : Measure Config) := by
    rw [← integral_indicator (measurableSet_cyl _ _)]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    by_cases hσ : σ ∈ cyl (outerBdry Λ) fun _ => true <;> simp [hσ]
  rw [cex, h4, h3, mul_comm, mul_div_assoc, div_self (pr_pos hβ hh hμ _ _).ne', mul_one]

end Limit

end IsingParticleCounting
