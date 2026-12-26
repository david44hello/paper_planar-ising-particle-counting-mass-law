-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FiniteLaw

@[expose] public section

/-!
# The Ising law in a finite set as a conditional law

In the Ising law in a finite set `Δ` with the spins `τ` outside, fix the spins in `Δ` outside a smaller set `Λ`. Then the spins in `Λ` have
the law in `Λ` with these boundary values (`inducedField_eq`). It is enough to fix the spins on a set `N` that contains all neighbours of
`Λ` in `Δ` outside `Λ` (`finMean_region`).
-/

open LatticeGibbs

namespace IsingParticleCounting

variable {β : ℝ} {h : Site → ℝ} {Λ Δ : Finset Site}

/-- The sites of `Λ` as sites of a larger set `Δ`. -/
def subEquiv (hΛ : Λ ⊆ Δ) : {v : Δ // (v : Site) ∈ Λ} ≃ Λ where
  toFun v := ⟨v.1, v.2⟩
  invFun v := ⟨⟨v.1, hΛ v.2⟩, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The spins `η` in `Δ` outside `Λ`, and `τ` elsewhere. -/
def mergeBy (Λ Δ : Finset Site) (τ : Config) (η : {v : Δ // ¬ (v : Site) ∈ Λ} → Bool) (y : Site) : Bool :=
  if hy : y ∈ Δ ∧ y ∉ Λ then η ⟨⟨y, hy.1⟩, hy.2⟩ else τ y

theorem bdField_congr (β : ℝ) (h : Site → ℝ) {τ τ' : Config} (x : Λ) (hτ : ∀ y, Adj x y → y ∉ Λ → τ y = τ' y) :
    bdField β h Λ τ x = bdField β h Λ τ' x := by
  unfold bdField
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
  rw [hτ y (mem_nbrs.1 h1) h2]

theorem sum_outside (Λ Δ : Finset Site) (F : Site → ℝ) :
    ∑ v : {v : Δ // ¬ (v : Site) ∈ Λ}, F v.1 = ∑ y ∈ Δ \ Λ, F y := by
  rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter, ← Finset.sum_coe_sort Δ, ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun v => by simp) fun v : Δ => F v).symm

/-- The spins in `Δ` outside `Λ` and the spins outside `Δ` act on the spins in `Λ` as boundary values. -/
theorem inducedField_eq (β : ℝ) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) (τ : Config) (η : {v : Δ // ¬ (v : Site) ∈ Λ} → Bool)
    (u : {v : Δ // (v : Site) ∈ Λ}) :
    inducedField (fun v : Δ => (v : Site) ∈ Λ) (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η u =
      bdField β h Λ (mergeBy Λ Δ τ η) (subEquiv hΛ u) := by
  have hdisj : Disjoint (nbrs (u.1 : Site) \ Δ) ((nbrs (u.1 : Site) ∩ Δ) \ Λ) :=
    Finset.disjoint_left.2 fun y h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_inter.1 (Finset.mem_sdiff.1 h2).1).2
  have hsplit : nbrs (u.1 : Site) \ Λ = (nbrs (u.1 : Site) \ Δ) ∪ ((nbrs (u.1 : Site) ∩ Δ) \ Λ) := by
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hy : y ∈ Δ
      · exact Or.inr ⟨⟨h1, hy⟩, h2⟩
      · exact Or.inl ⟨h1, hy⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
      · exact ⟨h1, fun hh => h2 (hΛ hh)⟩
      · exact ⟨h1, h2⟩
  have e1 : ∑ v : {v : Δ // ¬ (v : Site) ∈ Λ}, nnCoupling β u.1 v.1 * spin (η v) =
      ∑ y ∈ (nbrs (u.1 : Site) ∩ Δ) \ Λ, β * spin (mergeBy Λ Δ τ η y) := by
    have h1 : ∀ v : {v : Δ // ¬ (v : Site) ∈ Λ}, nnCoupling β u.1 v.1 * spin (η v) =
        (fun y => nnCoupling β u.1 y * spin (mergeBy Λ Δ τ η y)) v.1 := fun v => by
      have hv : (v.1 : Site) ∈ Δ ∧ (v.1 : Site) ∉ Λ := ⟨v.1.2, v.2⟩
      simp only [mergeBy, dite_eq_left hv]
    rw [Finset.sum_congr rfl fun v _ => h1 v]
    refine (sum_outside Λ Δ fun y => nnCoupling β u.1 y * spin (mergeBy Λ Δ τ η y)).trans ?_
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hy
      exact Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 h3).2, h4⟩
    · obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h3
      have : ¬ Adj (u.1 : Site) y := fun hh => h4 (Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨mem_nbrs.2 hh, h5⟩, h6⟩)
      simp only [nnCoupling_eq_zero this, zero_mul]
    · have h3 := mem_nbrs.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hy).1).1
      have h4 : nnCoupling β (u.1 : Site) y = β := ite_eq_left h3
      simp only [h4]
  have e2 : ∑ y ∈ nbrs (u.1 : Site) \ Δ, β * spin (τ y) = ∑ y ∈ nbrs (u.1 : Site) \ Δ, β * spin (mergeBy Λ Δ τ η y) :=
    Finset.sum_congr rfl fun y hy => by rw [mergeBy, dite_eq_right fun hh => (Finset.mem_sdiff.1 hy).2 hh.1]
  change h u.1 + ∑ y ∈ nbrs (u.1 : Site) \ Δ, β * spin (τ y) + ∑ v : {v : Δ // ¬ (v : Site) ∈ Λ}, nnCoupling β u.1 v.1 * spin (η v) =
    h u.1 + ∑ y ∈ nbrs (u.1 : Site) \ Λ, β * spin (mergeBy Λ Δ τ η y)
  rw [e1, e2, hsplit, Finset.sum_union hdisj, add_assoc]

/-- The sums over the configurations of `Λ`, read as a part of `Δ`. -/
theorem sum_weight_sub (hΛ : Λ ⊆ Δ) (g : {v : Δ // (v : Site) ∈ Λ} → ℝ) (g' : Λ → ℝ) (hg : ∀ u, g u = g' (subEquiv hΛ u))
    (F : (Λ → Bool) → ℝ) :
    ∑ ξ, weight (fun u v : {v : Δ // (v : Site) ∈ Λ} => boxJ (nnCoupling β) Δ u v) g ξ * F (fun x => ξ ((subEquiv hΛ).symm x)) =
      ∑ ξ, weight (boxJ (nnCoupling β) Λ) g' ξ * F ξ := by
  let lift : (Λ → Bool) ≃ ({v : Δ // (v : Site) ∈ Λ} → Bool) := (subEquiv hΛ).symm.arrowCongr (Equiv.refl Bool)
  rw [← Equiv.sum_comp lift]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h3 : ∀ v, lift ξ v = ξ (subEquiv hΛ v) := fun v => rfl
  have h4 : (fun x => lift ξ ((subEquiv hΛ).symm x)) = ξ := by
    funext x
    rw [h3, Equiv.apply_symm_apply]
  rw [h4]
  congr 1
  simp only [weight, interaction, h3, hg]
  rw [← Equiv.sum_comp (subEquiv hΛ) fun u => g' u * spin (ξ u),
    ← Equiv.sum_comp (subEquiv hΛ) fun u => ∑ v, boxJ (nnCoupling β) Λ u v * (spin (ξ u) * spin (ξ v))]
  congr 3
  exact Finset.sum_congr rfl fun u _ =>
    Equiv.sum_comp (subEquiv hΛ) fun v => boxJ (nnCoupling β) Λ (subEquiv hΛ u) v * (spin (ξ (subEquiv hΛ u)) * spin (ξ v))

/-- **The law in `Δ`, given the spins `n` on `N`.** Let `N` be a part of `Δ` outside `Λ` that contains all neighbours of `Λ` in `Δ`. Then
the spins in `Λ`, given the spins `n` on `N`, have the law in `Λ` with the boundary values `n` on `N` and `τ` elsewhere. -/
theorem finMean_region (β : ℝ) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) (τ n : Config) {N : Finset Site} (hN : N ⊆ Δ) (hNΛ : Disjoint N Λ)
    (hnb : ∀ x ∈ Λ, ∀ y, Adj x y → y ∉ Λ → y ∈ Δ → y ∈ N) {F : Config → ℝ} (hF : DependsOn F (Λ : Set Site)) :
    finMean β h Δ τ (fun σ => (cyl N n).indicator (fun _ => 1) σ * F σ) =
      finPr β h Δ τ N n * finMean β h Λ (N.piecewise n τ) F := by
  classical
  let q : Δ → Prop := fun v => (v : Site) ∈ Λ
  let G : ({v : Δ // ¬ (v : Site) ∈ Λ} → Bool) → ℝ := fun η => if ∀ v : {v : Δ // ¬ (v : Site) ∈ Λ}, (v.1 : Site) ∈ N → η v = n v.1 then 1 else 0
  let F' : ({v : Δ // (v : Site) ∈ Λ} → Bool) → ℝ := fun ξ => F (extendBy Λ (N.piecewise n τ) fun x => ξ ((subEquiv hΛ).symm x))
  have hJs : ∀ x y, boxJ (nnCoupling β) Δ x y = boxJ (nnCoupling β) Δ y x := fun x y => nnCoupling_comm β _ _
  have hG : ∀ σ : Δ → Bool, (cyl N n).indicator (fun _ => (1 : ℝ)) (extendBy Δ τ σ) = G fun v => σ v := by
    intro σ
    have hiff : extendBy Δ τ σ ∈ cyl N n ↔ ∀ v : {v : Δ // ¬ (v : Site) ∈ Λ}, (v.1 : Site) ∈ N → σ v = n v.1 := by
      constructor
      · intro hh v hv
        have := hh _ hv
        rwa [extendBy_mem _ v.1.2] at this
      · intro hh x hx
        rw [extendBy_mem _ (hN hx)]
        exact hh ⟨⟨x, hN hx⟩, Finset.disjoint_left.1 hNΛ hx⟩ hx
    simp only [G]
    by_cases hh : extendBy Δ τ σ ∈ cyl N n
    · rw [Set.indicator_of_mem hh, ite_eq_left (hiff.1 hh)]
    · rw [Set.indicator_of_notMem hh, ite_eq_right fun h' => hh (hiff.2 h')]
  have hF' : ∀ σ : Δ → Bool, F (extendBy Δ τ σ) = F' fun v => σ v := fun σ => hF fun x hx => by
    have hx' : x ∈ Λ := hx
    rw [extendBy_mem _ (hΛ hx'), extendBy_mem _ hx']
    rfl
  have hind : ∀ η, G η ≠ 0 → ∀ u, inducedField q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η u =
      bdField β h Λ (N.piecewise n τ) (subEquiv hΛ u) := by
    intro η hη u
    have hplus : ∀ v : {v : Δ // ¬ (v : Site) ∈ Λ}, (v.1 : Site) ∈ N → η v = n v.1 := by
      by_contra hh
      exact hη (ite_eq_right hh)
    rw [inducedField_eq β h hΛ τ η u]
    refine bdField_congr β h _ fun y hxy hy => ?_
    by_cases hyΔ : y ∈ Δ
    · have hyN := hnb _ (subEquiv hΛ u).2 y hxy hy hyΔ
      rw [mergeBy, dite_eq_left ⟨hyΔ, hy⟩, Finset.piecewise_eq_of_mem _ _ _ hyN]
      exact hplus _ hyN
    · rw [mergeBy, dite_eq_right fun hh => hyΔ hh.1, Finset.piecewise_eq_of_notMem _ _ _ fun hh => hyΔ (hN hh)]
  have hsplit := sum_weight_split q (boxJ (nnCoupling β) Δ) hJs (bdField β h Δ τ) F' G
  have hsplit1 := sum_weight_split q (boxJ (nnCoupling β) Δ) hJs (bdField β h Δ τ) (fun _ => 1) G
  set A : ℝ := ∑ ξ, weight (boxJ (nnCoupling β) Λ) (bdField β h Λ (N.piecewise n τ)) ξ * F (extendBy Λ (N.piecewise n τ) ξ) with hA
  set Z : ℝ := partitionFn (boxJ (nnCoupling β) Λ) (bdField β h Λ (N.piecewise n τ)) with hZ
  have hA' : ∀ η, outerWeight q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η * (G η *
      ∑ ξ, weight (fun u v : {v : Δ // q v} => boxJ (nnCoupling β) Δ u v)
        (inducedField q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η) ξ * F' ξ) =
      outerWeight q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η * G η * A := by
    intro η
    by_cases hη : G η = 0
    · rw [hη]; ring
    · have := sum_weight_sub (β := β) hΛ _ _ (hind η hη) fun ξ => F (extendBy Λ (N.piecewise n τ) ξ)
      rw [hA, ← this]
      ring
  have hB' : ∀ η, outerWeight q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η * (G η *
      ∑ ξ, weight (fun u v : {v : Δ // q v} => boxJ (nnCoupling β) Δ u v)
        (inducedField q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η) ξ * 1) =
      outerWeight q (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η * G η * Z := by
    intro η
    by_cases hη : G η = 0
    · rw [hη]; ring
    · have := sum_weight_sub (β := β) hΛ _ _ (hind η hη) fun _ => 1
      have e : Z = ∑ ξ, weight (boxJ (nnCoupling β) Λ) (bdField β h Λ (N.piecewise n τ)) ξ * 1 := by simp only [mul_one]; rfl
      rw [e, ← this]
      ring
  rw [Finset.sum_congr rfl fun η _ => hA' η, ← Finset.sum_mul] at hsplit
  rw [Finset.sum_congr rfl fun η _ => hB' η, ← Finset.sum_mul] at hsplit1
  have hZ0 : Z ≠ 0 := (partitionFn_pos _ _).ne'
  have e1 : finMean β h Δ τ (fun σ => (cyl N n).indicator (fun _ => 1) σ * F σ) =
      (∑ σ, weight (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) σ * (F' (fun v => σ v) * G fun v => σ v)) /
        partitionFn (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) := by
    unfold finMean gibbsMean
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ * ((cyl N n).indicator (fun _ => (1 : ℝ)) (extendBy Δ τ σ) * F (extendBy Δ τ σ)) = _
    rw [hG, hF', mul_comm (G _)]
  have e2 : finPr β h Δ τ N n = (∑ σ, weight (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) σ * (1 * G fun v => σ v)) /
      partitionFn (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) := by
    unfold finPr finMean gibbsMean
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ * (cyl N n).indicator (fun _ => (1 : ℝ)) (extendBy Δ τ σ) = _
    rw [hG, one_mul]
  have e3 : finMean β h Λ (N.piecewise n τ) F = A / Z := rfl
  rw [e1, e2, e3, hsplit, hsplit1]
  field_simp

end IsingParticleCounting
