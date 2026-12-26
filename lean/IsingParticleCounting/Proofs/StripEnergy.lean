-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Strip
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.RowLimit

@[expose] public section

/-!
# The energy of a rectangular box with plus spins outside, row by row

The energy of a box is the sum over all bonds that meet it. For a rectangle this is the energy of a chain of rows, so the weights are
products of entries of the transfer matrix of the strip.
-/

namespace IsingParticleCounting

open LatticeGibbs Finset

variable {β h : ℝ}

/-- The sum over the bonds `{x, e x}` that meet `Λ`. A bond inside `Λ` is seen from both ends, and a bond that leaves `Λ` from one. -/
theorem sum_bonds (Λ : Finset Site) (e : Site ≃ Site) (B : Site → ℝ) :
    ∑ x ∈ Λ, (B x * (if e x ∈ Λ then 1 / 2 else 1) + B (e.symm x) * (if e.symm x ∈ Λ then 1 / 2 else 1)) =
      ∑ x ∈ Λ ∪ Λ.map e.symm.toEmbedding, B x := by
  classical
  have hmem : ∀ x, x ∈ Λ.map e.symm.toEmbedding ↔ e x ∈ Λ := fun x => by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have h2 : ∑ x ∈ Λ, B (e.symm x) * (if e.symm x ∈ Λ then (1 / 2 : ℝ) else 1) =
      ∑ x ∈ Λ.map e.symm.toEmbedding, B x * (if x ∈ Λ then (1 / 2 : ℝ) else 1) := by
    rw [Finset.sum_map]; rfl
  rw [Finset.sum_add_distrib, h2]
  have h3 : ∀ (A C : Finset Site) (F : Site → ℝ), A ⊆ C → ∑ x ∈ A, F x = ∑ x ∈ C, if x ∈ A then F x else 0 := by
    intro A C F hAC
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hAC hx, hx⟩, fun hx => hx.2⟩
  rw [h3 Λ _ _ Finset.subset_union_left, h3 (Λ.map e.symm.toEmbedding) _ _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_union, hmem] at hx
  simp only [hmem]
  by_cases h1 : x ∈ Λ <;> by_cases h4 : e x ∈ Λ <;> simp [h1, h4] at hx ⊢
  ring

/-- One step to the right. -/
def stepRight : Site ≃ Site := Equiv.prodCongr (Equiv.addRight 1) (Equiv.refl ℤ)

/-- One step in time. -/
def stepUp : Site ≃ Site := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight 1)

theorem sum_nbrs (x : Site) (F : Site → ℝ) :
    ∑ y ∈ nbrs x, F y = F (stepRight x) + F (stepRight.symm x) + (F (stepUp x) + F (stepUp.symm x)) := by
  obtain ⟨i, t⟩ := x
  unfold nbrs
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp only [stepRight, stepUp, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.addRight_symm, sub_eq_add_neg]
    ring
  · simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro _ hc; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun hc => absurd hc (by omega), fun hc => absurd hc (by omega), fun hc => absurd hc (by omega)⟩

/-- **The energy of a box with plus spins outside**: the bonds that meet the box, and the field in the box. -/
theorem interaction_eq_bonds (β h : ℝ) (Λ : Finset Site) (σ : Λ → Bool) :
    interaction (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) σ =
      β * ∑ x ∈ Λ ∪ Λ.map stepRight.symm.toEmbedding, spin (LatticeGibbs.extend Λ σ x) * spin (LatticeGibbs.extend Λ σ (stepRight x)) +
      β * ∑ x ∈ Λ ∪ Λ.map stepUp.symm.toEmbedding, spin (LatticeGibbs.extend Λ σ x) * spin (LatticeGibbs.extend Λ σ (stepUp x)) +
      h * ∑ x ∈ Λ, spin (LatticeGibbs.extend Λ σ x) := by
  classical
  set τ := LatticeGibbs.extend Λ σ with hτ
  have hin : ∀ x : Λ, σ x = τ x := fun x => (extend_of_mem σ x.2).symm
  have hout : ∀ x, x ∉ Λ → spin (τ x) = 1 := fun x hx => by simp [hτ, LatticeGibbs.extend, hx, spin]
  -- sums over the box against the coupling are sums over the neighbours
  have hsum : ∀ (x : Site) (φ : Site → ℝ), ∑ y ∈ Λ, nnCoupling β x y * φ y = ∑ y ∈ nbrs x, if y ∈ Λ then β * φ y else 0 := by
    intro x φ
    rw [← Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not Λ (fun y => y ∈ nbrs x)]
    have h0 : ∑ y ∈ Λ.filter (fun y => y ∉ nbrs x), nnCoupling β x y * φ y = 0 := Finset.sum_eq_zero fun y hy => by
      rw [nnCoupling_eq_zero fun hc => (Finset.mem_filter.1 hy).2 (mem_nbrs.2 hc), zero_mul]
    rw [h0, add_zero]
    have hs : Λ.filter (fun y => y ∈ nbrs x) = (nbrs x).filter fun y => y ∈ Λ := by
      ext y; simp only [Finset.mem_filter, and_comm]
    rw [hs]
    refine Finset.sum_congr rfl fun y hy => ?_
    have : Adj x y := mem_nbrs.1 (Finset.mem_filter.1 hy).1
    rw [nnCoupling, ite_eq_left (show |x.1 - y.1| + |x.2 - y.2| = 1 from this)]
  have htsum : ∀ x : Site, ∑' y, nnCoupling β x y = ∑ y ∈ nbrs x, β := by
    intro x
    rw [tsum_eq_sum (s := nbrs x) fun y hy => nnCoupling_eq_zero fun hc => hy (mem_nbrs.2 hc)]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [nnCoupling, ite_eq_left (show |x.1 - y.1| + |x.2 - y.2| = 1 from mem_nbrs.1 hy)]
  -- each site sees half of an inner bond and the whole of an outer bond
  have hsite : ∀ x : Site, 1 / 2 * ∑ y ∈ Λ, nnCoupling β x y * (spin (τ x) * spin (τ y)) +
      ((∑' y, nnCoupling β x y) - ∑ y ∈ Λ, nnCoupling β x y) * spin (τ x) =
      β * ∑ y ∈ nbrs x, spin (τ x) * spin (τ y) * (if y ∈ Λ then 1 / 2 else 1) := by
    intro x
    have h1 := hsum x fun y => spin (τ x) * spin (τ y)
    have h2 := hsum x fun _ => 1
    simp only [mul_one] at h2
    rw [h1, h2, htsum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ Λ
    · simp only [hy, ite_true]; ring
    · simp only [hy, ite_false, hout y hy]; ring
  have hE : interaction (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) σ =
      ∑ x ∈ Λ, (β * ∑ y ∈ nbrs x, spin (τ x) * spin (τ y) * (if y ∈ Λ then 1 / 2 else 1)) + h * ∑ x ∈ Λ, spin (τ x) := by
    have h1 : ∀ x : Λ, ∑ y : Λ, boxJ (nnCoupling β) Λ x y * (spin (σ x) * spin (σ y)) =
        ∑ y ∈ Λ, nnCoupling β x y * (spin (τ x) * spin (τ y)) := by
      intro x
      rw [← Finset.sum_coe_sort Λ fun y => nnCoupling β x y * (spin (τ x) * spin (τ y))]
      exact Finset.sum_congr rfl fun y _ => by rw [hin x, hin y, boxJ]
    simp only [interaction, h1]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_coe_sort Λ fun x => β * ∑ y ∈ nbrs x, spin (τ x) * spin (τ y) * (if y ∈ Λ then 1 / 2 else 1) + h * spin (τ x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hsite x, boxField, hin x]
    ring
  rw [hE, ← sum_bonds Λ stepRight fun x => spin (τ x) * spin (τ (stepRight x)),
    ← sum_bonds Λ stepUp fun x => spin (τ x) * spin (τ (stepUp x))]
  refine congrArg (· + h * ∑ x ∈ Λ, spin (τ x)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_nbrs, ← mul_add]
  congr 1
  simp only [Equiv.apply_symm_apply]
  ring

/-! ### Rectangles -/

/-- The rectangle with the columns `a, …, a + N - 1` and the times `b, …, b + m - 1`. -/
def rect (a b : ℤ) (N m : ℕ) : Finset Site := Finset.Ico a (a + N) ×ˢ Finset.Ico b (b + m)

theorem mem_rect {a b : ℤ} {N m : ℕ} {x : Site} : x ∈ rect a b N m ↔ (a ≤ x.1 ∧ x.1 < a + N) ∧ b ≤ x.2 ∧ x.2 < b + m := by
  simp only [rect, Finset.mem_product, Finset.mem_Ico]

/-- The spins of the row at the time `t` on the columns `a, …, a + N - 1`. -/
def rowPiece (a : ℤ) (N : ℕ) (t : ℤ) (σ : Config) : Fin N → Bool := fun j => σ (a + (j : ℕ), t)

theorem sum_Ico_int (a : ℤ) (n : ℕ) (F : ℤ → ℝ) : ∑ i ∈ Finset.Ico a (a + n), F i = ∑ j ∈ Finset.range n, F (a + (j : ℕ)) := by
  refine Finset.sum_nbij' (fun i => (i - a).toNat) (fun j => a + (j : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; omega
  · intro j _; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; congr 1; omega

theorem sum_rect (a b : ℤ) (N m : ℕ) (F : Site → ℝ) :
    ∑ x ∈ rect a b N m, F x = ∑ t ∈ Finset.range m, ∑ j ∈ Finset.range N, F (a + (j : ℕ), b + (t : ℕ)) := by
  rw [rect, Finset.sum_product_right, sum_Ico_int]
  exact Finset.sum_congr rfl fun t _ => sum_Ico_int a N fun i => F (i, b + (t : ℕ))

theorem rect_union_right (a b : ℤ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    rect a b N m ∪ (rect a b N m).map stepRight.symm.toEmbedding = rect (a - 1) b (N + 1) m := by
  ext x
  rw [Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm, mem_rect, mem_rect, mem_rect]
  have h1 : (stepRight x).1 = x.1 + 1 := rfl
  have h2 : (stepRight x).2 = x.2 := rfl
  rw [h1, h2]
  push_cast
  omega

theorem rect_union_up (a b : ℤ) (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rect a b N m ∪ (rect a b N m).map stepUp.symm.toEmbedding = rect a (b - 1) N (m + 1) := by
  ext x
  rw [Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm, mem_rect, mem_rect, mem_rect]
  have h1 : (stepUp x).1 = x.1 := rfl
  have h2 : (stepUp x).2 = x.2 + 1 := rfl
  rw [h1, h2]
  push_cast
  omega

/-- The energy of a row between two plus spins, read off a configuration that is plus at the two ends. -/
theorem stripRowEnergy_rowPiece (a t : ℤ) (N : ℕ) (β h : ℝ) (τ : Config) (h1 : τ (a - 1, t) = true) (h2 : τ (a + N, t) = true) :
    stripRowEnergy N β h (rowPiece a N t τ) =
      β * ∑ j ∈ Finset.range (N + 1), spin (τ (a - 1 + (j : ℕ), t)) * spin (τ (stepRight (a - 1 + (j : ℕ), t))) +
        h * ∑ j ∈ Finset.range N, spin (τ (a + (j : ℕ), t)) := by
  unfold stripRowEnergy
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e2 : stepRight (a - 1 + (j : ℕ), t) = (a + (j : ℕ), t) := by
      simp only [stepRight, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply]
      congr 1; ring
    rw [e2]
    congr 2
    · by_cases hc : j - 1 < N ∧ 1 ≤ j
      · rw [dite_eq_left hc]
        simp only [rowPiece]
        congr 2
        omega
      · rw [dite_eq_right hc]
        have : j = 0 := by omega
        subst this
        simpa using h1.symm
    · by_cases hc : j < N
      · rw [dite_eq_left hc]; rfl
      · rw [dite_eq_right hc]
        have : j = N := by omega
        subst this
        exact h2.symm
  · congr 1
    rw [Finset.sum_range]
    rfl

/-- **The weight of a rectangle is a chain of rows**: with `r t` the row at the time `b - 1 + t`, for `t = 0, …, m + 1`, where the first and the
last row are plus, the weight is `e^{-E(+)} ∏ V(r t, r (t + 1))` with the transfer matrix `V` of the strip. -/
theorem weight_rect (β h : ℝ) (a b : ℤ) {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (σ : rect a b N m → Bool) :
    weight (boxJ (nnCoupling β) (rect a b N m)) (boxField (nnCoupling β) .plus (fun _ => h) (rect a b N m)) σ =
      Real.exp (-stripRowEnergy N β h fun _ => true) * ∏ t ∈ Finset.range (m + 1),
        stripMatrix N β h (rowPiece a N (b - 1 + (t : ℕ)) (LatticeGibbs.extend (rect a b N m) σ))
          (rowPiece a N (b - 1 + ((t + 1 : ℕ) : ℤ)) (LatticeGibbs.extend (rect a b N m) σ)) := by
  classical
  set τ := LatticeGibbs.extend (rect a b N m) σ with hτ
  have hout : ∀ x, x ∉ rect a b N m → τ x = true := fun x hx => by simp [hτ, LatticeGibbs.extend, hx]
  set r : ℕ → Fin N → Bool := fun t => rowPiece a N (b - 1 + (t : ℕ)) τ with hr
  set U : ℕ → ℝ := fun t => stripRowEnergy N β h (r t) with hU
  set W : ℕ → ℝ := fun t => β * ∑ j, spin (r t j) * spin (r (t + 1) j) with hW
  have hr0 : r 0 = fun _ => true := by
    funext j
    exact hout _ fun hc => by have := (mem_rect.1 hc).2.1; simp only [Nat.cast_zero] at this; omega
  have hrm : r (m + 1) = fun _ => true := by
    funext j
    exact hout _ fun hc => by have := (mem_rect.1 hc).2.2; push_cast at this; omega
  have hV : ∀ t, stripMatrix N β h (r t) (r (t + 1)) = Real.exp (U t / 2 + W t + U (t + 1) / 2) := fun t => rfl
  rw [Finset.prod_congr rfl fun t _ => hV t, ← Real.exp_sum, ← Real.exp_add, weight]
  congr 1
  -- the sum over the rows
  have hsumU : ∑ t ∈ Finset.range (m + 1), (U t / 2 + W t + U (t + 1) / 2) =
      stripRowEnergy N β h (fun _ => true) + ∑ t ∈ Finset.range m, U (t + 1) + ∑ t ∈ Finset.range (m + 1), W t := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' (fun t => U t / 2),
      Finset.sum_range_succ (fun t => U (t + 1) / 2)]
    have h0 : U 0 = stripRowEnergy N β h fun _ => true := by rw [hU]; dsimp only; rw [hr0]
    have h1 : U (m + 1) = stripRowEnergy N β h fun _ => true := by rw [hU]; dsimp only; rw [hrm]
    rw [h0, h1]
    have : ∑ t ∈ Finset.range m, U (t + 1) = ∑ t ∈ Finset.range m, U (t + 1) / 2 + ∑ t ∈ Finset.range m, U (t + 1) / 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
    rw [this]; ring
  rw [hsumU, interaction_eq_bonds, rect_union_right a b hN m, rect_union_up a b N hm, sum_rect, sum_rect, sum_rect, ← hτ]
  have hUt : ∀ t ∈ Finset.range m, U (t + 1) =
      β * ∑ j ∈ Finset.range (N + 1), spin (τ (a - 1 + (j : ℕ), b + (t : ℕ))) * spin (τ (stepRight (a - 1 + (j : ℕ), b + (t : ℕ)))) +
        h * ∑ j ∈ Finset.range N, spin (τ (a + (j : ℕ), b + (t : ℕ))) := by
    intro t _
    have ht : b - 1 + ((t + 1 : ℕ) : ℤ) = b + (t : ℕ) := by push_cast; ring
    rw [hU, hr]
    dsimp only
    rw [ht]
    refine stripRowEnergy_rowPiece a _ N β h τ (hout _ fun hc => ?_) (hout _ fun hc => ?_)
    · have := (mem_rect.1 hc).1.1; dsimp only at this; omega
    · have := (mem_rect.1 hc).1.2; dsimp only at this; omega
  rw [Finset.sum_congr rfl hUt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hWt : ∑ t ∈ Finset.range (m + 1), W t =
      β * ∑ t ∈ Finset.range (m + 1), ∑ j ∈ Finset.range N, spin (τ (a + (j : ℕ), b - 1 + (t : ℕ))) *
        spin (τ (stepUp (a + (j : ℕ), b - 1 + (t : ℕ)))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hW]
    dsimp only
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : stepUp (a + ((j : ℕ) : ℤ), b - 1 + (t : ℕ)) = (a + ((j : ℕ) : ℤ), b - 1 + ((t + 1 : ℕ) : ℤ)) := by
      simp only [stepUp, Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply]
      congr 1; push_cast; ring
    rw [e]
    rfl
  rw [hWt]
  ring

end IsingParticleCounting
