-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FiniteVolume

@[expose] public section

/-!
# Counting in squares

Numbers of sites in squares and on their boundaries, the multiplicity of the cover by cells, double sums, and two scalar bounds.
-/

namespace IsingParticleCounting

theorem card_sqr (a : Site) (k : ℕ) : (sqr a k).card = (2 * k + 1) ^ 2 := by
  rw [sqr, Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

theorem sqr_mono (a : Site) {k k' : ℕ} (hk : k ≤ k') : sqr a k ⊆ sqr a k' := fun x hx => by
  rw [mem_sqr_iff] at hx ⊢
  have : (k : ℤ) ≤ k' := by exact_mod_cast hk
  exact hx.trans this

theorem sqr_subset {a c : Site} {k n : ℕ} (h : latDist a c + k ≤ n) : sqr c k ⊆ sqr a n := fun x hx => by
  rw [mem_sqr_iff] at hx ⊢
  have := latDist_triangle a c x
  linarith

/-- The sites at distance `m` from the origin. -/
def sphere (m : ℕ) : Finset Site := (sqr 0 m).filter fun x => latDist 0 x = m

theorem mem_sphere {m : ℕ} {x : Site} : x ∈ sphere m ↔ latDist 0 x = m := by
  rw [sphere, Finset.mem_filter, mem_sqr_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem card_sphere_le (m : ℕ) : (sphere m).card ≤ 4 * (2 * m + 1) := by
  classical
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) m
  have hI : I.card = 2 * m + 1 := by rw [Int.card_Icc]; omega
  have hsub : sphere m ⊆ (I.image fun t => ((m : ℤ), t)) ∪ (I.image fun t => (-(m : ℤ), t)) ∪
      ((I.image fun t => (t, (m : ℤ))) ∪ (I.image fun t => (t, -(m : ℤ)))) := by
    intro x hx
    have h1 := mem_sphere.1 hx
    have h2 := latDist_le_iff.1 h1.le
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub] at h2
    simp only [Finset.mem_union, Finset.mem_image, I, Finset.mem_Icc]
    have h3 : |x.1| = m ∨ |x.2| = m := by
      rcases max_choice |(0 : Site).1 - x.1| |(0 : Site).2 - x.2| with h | h
      · left; rw [latDist, h] at h1; simpa using h1
      · right; rw [latDist, h] at h1; simpa using h1
    rcases h3 with h3 | h3 <;> rcases abs_cases (_ : ℤ) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h4] at h3
    · exact Or.inl (Or.inl ⟨x.2, by omega, Prod.ext h3.symm rfl⟩)
    · exact Or.inl (Or.inr ⟨x.2, by omega, Prod.ext (by simp only; omega) rfl⟩)
    · exact Or.inr (Or.inl ⟨x.1, by omega, Prod.ext rfl h3.symm⟩)
    · exact Or.inr (Or.inr ⟨x.1, by omega, Prod.ext rfl (by simp only; omega)⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_union_le (I.image fun t => ((m : ℤ), t)) (I.image fun t => (-(m : ℤ), t))
  have h2 := Finset.card_union_le (I.image fun t => (t, (m : ℤ))) (I.image fun t => (t, -(m : ℤ)))
  have h3 := Finset.card_image_le (s := I) (f := fun t => ((m : ℤ), t))
  have h4 := Finset.card_image_le (s := I) (f := fun t => (-(m : ℤ), t))
  have h5 := Finset.card_image_le (s := I) (f := fun t => (t, (m : ℤ)))
  have h6 := Finset.card_image_le (s := I) (f := fun t => (t, -(m : ℤ)))
  omega

/-- A double sum, if each point belongs to at most `N` of the sets `A w`. -/
theorem sum_sum_le {ι κ : Type*} [DecidableEq κ] (Z : Finset ι) (Z' : Finset κ) (A : ι → Finset κ) (f : κ → ℝ) {N : ℝ}
    (hf : ∀ y ∈ Z', 0 ≤ f y) (hA : ∀ w ∈ Z, A w ⊆ Z') (hN : ∀ y ∈ Z', ((Z.filter fun w => y ∈ A w).card : ℝ) ≤ N) :
    ∑ w ∈ Z, ∑ y ∈ A w, f y ≤ N * ∑ y ∈ Z', f y := by
  have h1 : ∀ w ∈ Z, ∑ y ∈ A w, f y = ∑ y ∈ Z', if y ∈ A w then f y else 0 := fun w hw => by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hA w hw)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hN y hy) (hf y hy)

/-- Each site lies in at most `25` cells. -/
theorem card_cells_le {l : ℕ} (hl : 1 ≤ l) (Z : Finset Site) (x : Site) : (Z.filter fun w => x ∈ cell l w).card ≤ 25 := by
  rcases (Z.filter fun w => x ∈ cell l w).eq_empty_or_nonempty with h | ⟨w₀, hw₀⟩
  · rw [h]; simp
  · have hl' : (1 : ℤ) ≤ l := by exact_mod_cast hl
    have hsub : (Z.filter fun w => x ∈ cell l w) ⊆ sqr w₀ 2 := by
      intro w hw
      have h1 := latDist_le_iff.1 (mem_sqr_iff.1 (Finset.mem_filter.1 hw).2)
      have h2 := latDist_le_iff.1 (mem_sqr_iff.1 (Finset.mem_filter.1 hw₀).2)
      simp only [cellPt] at h1 h2
      rw [mem_sqr_iff, latDist_le_iff]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2, h2.1.1, h2.1.2, h2.2.1, h2.2.2]
    refine (Finset.card_le_card hsub).trans ?_
    rw [card_sqr]
    norm_num

/-- Every site lies in a cell. -/
theorem exists_cell {l : ℕ} (hl : 1 ≤ l) (x : Site) : ∃ w, x ∈ cell l w := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  refine ⟨(x.1 / l, x.2 / l), ?_⟩
  rw [cell, mem_sqr_iff, latDist_le_iff]
  simp only [cellPt]
  have h1 := Int.emod_add_mul_ediv x.1 l
  have h2 := Int.emod_add_mul_ediv x.2 l
  have h3 := Int.emod_nonneg x.1 hl'.ne'
  have h4 := Int.emod_nonneg x.2 hl'.ne'
  have h5 := Int.emod_lt_of_pos x.1 hl'
  have h6 := Int.emod_lt_of_pos x.2 hl'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem latDist_cellPt (l : ℕ) (w : Site) : latDist 0 (cellPt l w) = l * latDist 0 w := by
  simp only [latDist, cellPt, Prod.fst_zero, Prod.snd_zero, zero_sub, abs_neg, abs_mul, Nat.abs_cast]
  exact (mul_max_of_nonneg _ _ (Int.natCast_nonneg l)).symm

/-! ### Scalars -/

theorem iterate_quarter {a : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (J : ℕ) (h : ∀ j < J, a j ≤ B + 1 / 4 * a (j + 1)) :
    a 0 ≤ 4 / 3 * B + (1 / 4) ^ J * a J := by
  have key : ∀ j ≤ J, a 0 ≤ 4 / 3 * (1 - (1 / 4) ^ j) * B + (1 / 4) ^ j * a j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_left (h j (by omega)) (by positivity : (0 : ℝ) ≤ (1 / 4) ^ j)
      rw [pow_succ]
      nlinarith
  have h1 := key J le_rfl
  have h2 : 0 ≤ (1 / 4 : ℝ) ^ J * B := by positivity
  nlinarith

theorem quarter_pow_le (J : ℕ) : (1 / 4 : ℝ) ^ J ≤ 1 / ((J : ℝ) + 1) ^ 2 := by
  have h1 : ((J : ℝ) + 1) ≤ 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self (n := J)
  have h2 : (1 / 4 : ℝ) ^ J = 1 / (2 ^ J) ^ 2 := by
    rw [← pow_mul, mul_comm J 2, pow_mul, one_div_pow]; norm_num
  rw [h2]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) h1 2)

/-- `∑_{j < R} (j + 1)^(-1/8) ≤ (8/7) R^(7/8)`. -/
theorem sum_rpow_le (R : ℕ) : ∑ j ∈ Finset.range R, ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) ≤ 8 / 7 * (R : ℝ) ^ (7 / 8 : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have hy : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have h1 := rpow_one_add_le_one_add_mul_self (s := -(1 / ((R : ℝ) + 1))) (p := 7 / 8)
      (by rw [neg_le_neg_iff, div_le_one hy]; linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) (by norm_num) (by norm_num)
    have h2 : 1 + -(1 / ((R : ℝ) + 1)) = R / ((R : ℝ) + 1) := by field_simp; ring
    rw [h2, Real.div_rpow (Nat.cast_nonneg R) hy.le, div_le_iff₀ (Real.rpow_pos_of_pos hy _)] at h1
    have h3 : ((R : ℝ) + 1) ^ (7 / 8 : ℝ) = ((R : ℝ) + 1) * ((R : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by
      rw [← Real.rpow_one_add' hy.le (by norm_num)]; norm_num
    have h4 : (1 + 7 / 8 * -(1 / ((R : ℝ) + 1))) * ((R : ℝ) + 1) ^ (7 / 8 : ℝ) =
        ((R : ℝ) + 1) ^ (7 / 8 : ℝ) - 7 / 8 * ((R : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by
      rw [h3]; field_simp; ring
    rw [h4] at h1
    push_cast
    linarith

end IsingParticleCounting
