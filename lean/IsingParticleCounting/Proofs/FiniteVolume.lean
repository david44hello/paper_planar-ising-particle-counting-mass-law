-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FiniteRegion
public import IsingParticleCounting.Proofs.SeparatorShell

@[expose] public section

/-!
# The mean of a spin in a finite set: larger sets and translations

If the set grows, the mean of a spin with plus spins outside decreases, and the mean with minus spins outside increases. In a homogeneous
field the means in translated squares agree.
-/

open LatticeGibbs

namespace IsingParticleCounting

variable {β : ℝ} {h : Site → ℝ} {Λ Δ : Finset Site}

theorem finMean_spin_mono (hβ : 0 ≤ β) (h : Site → ℝ) {τ₁ τ₂ : Config} (hτ : ∀ y, τ₁ y ≤ τ₂ y) {x : Site} (hx : x ∈ Λ) :
    finMean β h Λ τ₁ (fun σ => spin (σ x)) ≤ finMean β h Λ τ₂ (fun σ => spin (σ x)) := by
  rw [finMean_spin β h Λ _ hx, finMean_spin β h Λ _ hx]
  exact spinMean_mono _ (boxJ_nonneg hβ Λ) (fun v => add_le_add le_rfl
    (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (spin_mono (hτ y)) hβ)) _

theorem spinMean_induced (β : ℝ) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) (τ : Config) (η : {v : Δ // ¬ (v : Site) ∈ Λ} → Bool) {x : Site} (hx : x ∈ Λ) :
    spinMean (fun u v : {v : Δ // (v : Site) ∈ Λ} => boxJ (nnCoupling β) Δ u v)
      (inducedField (fun v : Δ => (v : Site) ∈ Λ) (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η) ⟨⟨x, hΛ hx⟩, hx⟩ =
      finMean β h Λ (mergeBy Λ Δ τ η) (fun σ => spin (σ x)) := by
  rw [finMean_spin β h Λ _ hx]
  have hJ : ∀ u v : {v : Δ // (v : Site) ∈ Λ}, boxJ (nnCoupling β) Δ u v = boxJ (nnCoupling β) Λ (subEquiv hΛ u) (subEquiv hΛ v) :=
    fun u v => rfl
  exact spinMean_relabel (subEquiv hΛ) (fun u v : {v : Δ // (v : Site) ∈ Λ} => boxJ (nnCoupling β) Δ u v) (boxJ (nnCoupling β) Λ)
    (inducedField (fun v : Δ => (v : Site) ∈ Λ) (boxJ (nnCoupling β) Δ) (bdField β h Δ τ) η) (bdField β h Λ (mergeBy Λ Δ τ η)) hJ
    (fun u => inducedField_eq β h hΛ τ η u) ⟨⟨x, hΛ hx⟩, hx⟩

/-- In a larger set the mean of a spin with plus spins outside is smaller. -/
theorem finMean_true_anti (hβ : 0 ≤ β) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) (τ : Config) {x : Site} (hx : x ∈ Λ) :
    finMean β h Δ τ (fun σ => spin (σ x)) ≤ finMean β h Λ (fun _ => true) (fun σ => spin (σ x)) := by
  rw [finMean_spin β h Δ _ (hΛ hx)]
  refine spinMean_le_of_conditional (fun v : Δ => (v : Site) ∈ Λ) (boxJ (nnCoupling β) Δ) (fun u v => nnCoupling_comm β _ _) _ ⟨⟨x, hΛ hx⟩, hx⟩ _ fun η => ?_
  rw [spinMean_induced β h hΛ τ η hx]
  exact finMean_spin_mono hβ h (fun _ => Bool.le_true _) hx

/-- In a larger set the mean of a spin with minus spins outside is larger. -/
theorem finMean_false_mono (hβ : 0 ≤ β) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) (τ : Config) {x : Site} (hx : x ∈ Λ) :
    finMean β h Λ (fun _ => false) (fun σ => spin (σ x)) ≤ finMean β h Δ τ (fun σ => spin (σ x)) := by
  rw [finMean_spin β h Δ _ (hΛ hx)]
  refine le_spinMean_of_conditional (fun v : Δ => (v : Site) ∈ Λ) (boxJ (nnCoupling β) Δ) (fun u v => nnCoupling_comm β _ _) _ ⟨⟨x, hΛ hx⟩, hx⟩ _ fun η => ?_
  rw [spinMean_induced β h hΛ τ η hx]
  exact finMean_spin_mono hβ h (fun _ => Bool.false_le _) hx

/-- A boundary that is farther away has less influence. -/
theorem siteInfl_subset (hβ : 0 ≤ β) (h : Site → ℝ) (hΛ : Λ ⊆ Δ) {x : Site} (hx : x ∈ Λ) : siteInfl β h Δ x ≤ siteInfl β h Λ x :=
  sub_le_sub (finMean_true_anti hβ h hΛ _ hx) (finMean_false_mono hβ h hΛ _ hx)

theorem mem_sqr_iff {x y : Site} {k : ℕ} : y ∈ sqr x k ↔ latDist x y ≤ k := mem_sqr

/-- The means in a homogeneous field are the same in a translated square. -/
theorem finMean_spin_translate (β t : ℝ) (e : Bool) (a v x : Site) (n : ℕ) (hx : x ∈ sqr a n) :
    finMean β (fun _ => t) (sqr (a + v) n) (fun _ => e) (fun σ => spin (σ (x + v))) =
      finMean β (fun _ => t) (sqr a n) (fun _ => e) (fun σ => spin (σ x)) := by
  classical
  have hmem : ∀ y : Site, y ∈ sqr a n ↔ y + v ∈ sqr (a + v) n := fun y => by
    simp only [mem_sqr, Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]
  have hadj : ∀ y z : Site, Adj (y + v) (z + v) ↔ Adj y z := fun y z => by simp [Adj]
  let f : sqr a n ≃ sqr (a + v) n :=
    { toFun := fun y => ⟨y + v, (hmem y).1 y.2⟩
      invFun := fun y => ⟨y - v, (hmem _).2 (by simp)⟩
      left_inv := fun y => by simp
      right_inv := fun y => by simp }
  rw [finMean_spin β _ _ _ ((hmem x).1 hx), finMean_spin β _ _ _ hx]
  refine (spinMean_relabel f _ _ _ _ (fun y z => ?_) (fun y => ?_) ⟨x, hx⟩).symm
  · change nnCoupling β y z = nnCoupling β (y + v) (z + v)
    have := hadj (y : Site) z
    unfold Adj at this
    unfold nnCoupling
    simp only [this]
  · change t + ∑ z ∈ nbrs (y : Site) \ sqr a n, β * spin e = t + ∑ z ∈ nbrs ((y : Site) + v) \ sqr (a + v) n, β * spin e
    congr 1
    refine Finset.sum_bij (fun z _ => z + v) (fun z hz => ?_) (fun z _ z' _ hzz => add_right_cancel hzz) (fun z hz => ?_) fun _ _ => rfl
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
      exact Finset.mem_sdiff.2 ⟨mem_nbrs.2 ((hadj _ _).2 (mem_nbrs.1 h1)), fun hh => h2 ((hmem z).2 hh)⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hz
      have h3 : z - v + v = z := sub_add_cancel z v
      refine ⟨z - v, Finset.mem_sdiff.2 ⟨mem_nbrs.2 ((hadj _ _).1 ?_), fun hh => h2 (h3 ▸ (hmem _).1 hh)⟩, h3⟩
      rw [h3]
      exact mem_nbrs.1 h1

theorem siteInfl_translate (β t : ℝ) (a v x : Site) (n : ℕ) (hx : x ∈ sqr a n) :
    siteInfl β (fun _ => t) (sqr (a + v) n) (x + v) = siteInfl β (fun _ => t) (sqr a n) x := by
  rw [siteInfl, siteInfl, finMean_spin_translate β t true a v x n hx, finMean_spin_translate β t false a v x n hx]

end IsingParticleCounting
