-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.StripForms

@[expose] public section

/-!
# The resolvent of the discrete Laplacian of one wall

`J = (1 + t 𝓛)⁻¹` for the discrete Laplacian `𝓛` with nonnegative Robin terms has nonnegative entries, row sums at most `1`, and, for
`t ≤ R²`, first moments at most `R`. So the map `g ↦ J g Jᵀ` on amplitudes of two walls increases the mean distance of the walls by at
most `2 ∑ ‖g‖²`.
-/

namespace IsingParticleCounting

open Matrix Finset
open IsingParticleCounting.Proofs (robinLaplacian)

/-! ### The discrete Laplacian and the maximum principle -/

theorem sum_fin_ite_eq {n : ℕ} (a : ℕ) (f : ℝ → ℝ) :
    ∑ j : Fin n, (if a = (j : ℕ) then f ((j : ℕ) : ℝ) else 0) = if a < n then f a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if a = j then f (j : ℝ) else 0) n, Finset.sum_ite_eq]
  simp

/-- The discrete Laplacian of the restriction of a function `f` to `0, …, N`. -/
theorem robinLaplacian_mulVec (N : ℕ) (r0 rN : ℝ) (f : ℝ → ℝ) (i : Fin (N + 1)) :
    (robinLaplacian N r0 rN *ᵥ fun j => f ((j : ℕ) : ℝ)) i =
      (if (i : ℕ) < N then (1 / 2 : ℝ) * (f (i : ℕ) - f ((i : ℕ) + 1)) else 0) +
      (if 0 < (i : ℕ) then (1 / 2 : ℝ) * (f (i : ℕ) - f ((i : ℕ) - 1)) else 0) +
      (if (i : ℕ) = 0 then r0 / 2 * f (i : ℕ) else 0) + (if (i : ℕ) = N then rN / 2 * f (i : ℕ) else 0) := by
  obtain ⟨i, hi⟩ := i
  have h1 : ∀ j : Fin (N + 1), robinLaplacian N r0 rN ⟨i, hi⟩ j * f ((j : ℕ) : ℝ) =
      ((if i < N then (1 / 2 : ℝ) else 0) + (if 0 < i then (1 / 2 : ℝ) else 0) + (if i = 0 then r0 / 2 else 0) +
        (if i = N then rN / 2 else 0)) * (if i = (j : ℕ) then f ((j : ℕ) : ℝ) else 0) -
      1 / 2 * (if i + 1 = (j : ℕ) then f ((j : ℕ) : ℝ) else 0) -
      (if 0 < i then 1 / 2 * (if i - 1 = (j : ℕ) then f ((j : ℕ) : ℝ) else 0) else 0) := by
    rintro ⟨j, hj⟩
    simp only [robinLaplacian, Matrix.of_apply, Fin.mk.injEq]
    by_cases hij : i = j
    · subst hij
      by_cases h3 : 0 < i
      · have h4 : ¬ (i - 1 = i) := by omega
        simp [h3, h4]
      · simp [h3]
    · by_cases h5 : i + 1 = j
      · have h6 : ¬ (i - 1 = j) := by omega
        simp only [hij, h5, h6, ite_true, ite_false, true_or]
        split_ifs <;> ring
      · by_cases h7 : j + 1 = i
        · have h8 : 0 < i := by omega
          have h9 : i - 1 = j := by omega
          simp only [hij, h5, h7, h8, h9, ite_true, ite_false, or_true]
          ring
        · by_cases h8 : 0 < i
          · have h9 : ¬ (i - 1 = j) := by omega
            simp only [hij, h5, h7, h8, h9, ite_true, ite_false, or_false]
            ring
          · simp only [hij, h5, h7, h8, ite_false, or_false]
            ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_fin_ite_eq, sum_fin_ite_eq]
  have h2 : ∑ j : Fin (N + 1), (if 0 < i then 1 / 2 * (if i - 1 = (j : ℕ) then f ((j : ℕ) : ℝ) else 0) else 0) =
      if 0 < i then 1 / 2 * f ((i : ℝ) - 1) else 0 := by
    by_cases h3 : 0 < i
    · simp only [h3, ite_true]
      rw [← Finset.mul_sum, sum_fin_ite_eq, ite_eq_left (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    · simp [h3]
  rw [h2, ite_eq_left hi]
  simp only [Nat.succ_lt_succ_iff, Nat.cast_add, Nat.cast_one]
  split_ifs <;> first | (exfalso; omega) | ring

theorem robinLaplacian_offDiag_nonpos (N : ℕ) (r0 rN : ℝ) {i j : Fin (N + 1)} (h : i ≠ j) : robinLaplacian N r0 rN i j ≤ 0 := by
  simp only [robinLaplacian, Matrix.of_apply, h, ite_false]
  split_ifs <;> norm_num

theorem robinLaplacian_rowSum_nonneg (N : ℕ) {r0 rN : ℝ} (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (i : Fin (N + 1)) :
    0 ≤ ∑ j, robinLaplacian N r0 rN i j := by
  have h := robinLaplacian_mulVec N r0 rN (fun _ => 1) i
  simp only [Matrix.mulVec, dotProduct, mul_one, sub_self, mul_zero, ite_self, zero_add] at h
  rw [h]
  positivity

/-- **Maximum principle** for `1 + t 𝓛`. -/
theorem nonneg_of_resolvent (N : ℕ) {r0 rN t : ℝ} (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (ht : 0 ≤ t) {v : Fin (N + 1) → ℝ}
    (hv : ∀ i, 0 ≤ ((1 + t • robinLaplacian N r0 rN) *ᵥ v) i) : ∀ i, 0 ≤ v i := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image univ v univ_nonempty
  intro i
  refine le_trans ?_ (hi₀ i (mem_univ i))
  by_contra hneg
  push Not at hneg
  have h1 := hv i₀
  rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  have h2 : (robinLaplacian N r0 rN *ᵥ v) i₀ ≤ 0 := by
    have h3 : (robinLaplacian N r0 rN *ᵥ v) i₀ = ∑ j, robinLaplacian N r0 rN i₀ j * (v j - v i₀) +
        (∑ j, robinLaplacian N r0 rN i₀ j) * v i₀ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 : ∑ j, robinLaplacian N r0 rN i₀ j * (v j - v i₀) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases h5 : i₀ = j
      · rw [h5, sub_self, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (robinLaplacian_offDiag_nonpos N r0 rN h5) (sub_nonneg.mpr (hi₀ j (mem_univ j)))
    have h6 := mul_nonpos_of_nonneg_of_nonpos (robinLaplacian_rowSum_nonneg N h0 hN i₀) hneg.le
    linarith
  have h7 := mul_nonpos_of_nonneg_of_nonpos ht h2
  linarith

section Resolvent
variable {N : ℕ} {r0 rN t : ℝ} {J : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}

/-- A supersolution bounds the resolvent. -/
theorem resolvent_mulVec_le (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (ht : 0 ≤ t) (hJ : (1 + t • robinLaplacian N r0 rN) * J = 1)
    {φ H : Fin (N + 1) → ℝ} (hH : ∀ i, φ i ≤ H i + t * (robinLaplacian N r0 rN *ᵥ H) i) (i : Fin (N + 1)) : (J *ᵥ φ) i ≤ H i := by
  have h1 := nonneg_of_resolvent N h0 hN ht (v := H - J *ᵥ φ) (fun j => by
    rw [mulVec_sub, mulVec_mulVec, hJ, one_mulVec, add_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linarith [hH j]) i
  rw [Pi.sub_apply] at h1
  linarith

theorem resolvent_nonneg (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (ht : 0 ≤ t) (hJ : (1 + t • robinLaplacian N r0 rN) * J = 1)
    (i j : Fin (N + 1)) : 0 ≤ J i j := by
  have h1 := nonneg_of_resolvent N h0 hN ht (v := J *ᵥ Pi.single j 1) (fun k => by
    rw [mulVec_mulVec, hJ, one_mulVec]
    exact (Pi.single_nonneg (α := fun _ => ℝ)).mpr zero_le_one k) i
  simpa using h1

theorem resolvent_rowSum_le (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (ht : 0 ≤ t) (hJ : (1 + t • robinLaplacian N r0 rN) * J = 1)
    (i : Fin (N + 1)) : ∑ j, J i j ≤ 1 := by
  have h1 := resolvent_mulVec_le h0 hN ht hJ (φ := fun _ => 1) (H := fun _ => 1) (fun j => by
    have h2 := robinLaplacian_rowSum_nonneg N h0 hN j
    have h3 : (robinLaplacian N r0 rN *ᵥ fun _ => (1 : ℝ)) j = ∑ k, robinLaplacian N r0 rN j k := by
      simp [Matrix.mulVec, dotProduct]
    rw [h3]
    have := mul_nonneg ht h2
    linarith) i
  simpa [Matrix.mulVec, dotProduct] using h1

/-- The first moments of the rows of the resolvent. -/
theorem resolvent_moment_le (h0 : 0 ≤ r0) (hN : 0 ≤ rN) (ht : 0 ≤ t) (hJ : (1 + t • robinLaplacian N r0 rN) * J = 1) {R : ℝ}
    (hR : 0 < R) (htR : 2 * t ≤ R ^ 2) (i : Fin (N + 1)) : ∑ j, J i j * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ R := by
  set x : ℝ := ((i : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hxN : x ≤ N := by rw [hx]; exact_mod_cast Nat.lt_succ_iff.mp i.2
  have h1 := resolvent_mulVec_le h0 hN ht hJ (φ := fun j => |x - ((j : ℕ) : ℝ)| / R)
    (H := fun j => (fun y : ℝ => 1 + (y - x) ^ 2 / R ^ 2) ((j : ℕ) : ℝ)) (fun j => by
      rw [robinLaplacian_mulVec N r0 rN (fun y : ℝ => 1 + (y - x) ^ 2 / R ^ 2) j]
      have h2 : -(1 / R ^ 2) ≤ (if (j : ℕ) < N then (1 / 2 : ℝ) * ((1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) -
          (1 + (((j : ℕ) : ℝ) + 1 - x) ^ 2 / R ^ 2)) else 0) +
          (if 0 < (j : ℕ) then (1 / 2 : ℝ) * ((1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) -
          (1 + (((j : ℕ) : ℝ) - 1 - x) ^ 2 / R ^ 2)) else 0) := by
        have e1 : (1 / 2 : ℝ) * ((1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) - (1 + (((j : ℕ) : ℝ) + 1 - x) ^ 2 / R ^ 2)) =
            (x - (j : ℕ) - 1 / 2) / R ^ 2 := by ring
        have e2 : (1 / 2 : ℝ) * ((1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) - (1 + (((j : ℕ) : ℝ) - 1 - x) ^ 2 / R ^ 2)) =
            ((j : ℕ) - x - 1 / 2) / R ^ 2 := by ring
        rw [e1, e2, ← neg_div]
        have hjN := Nat.lt_succ_iff.mp j.2
        by_cases c1 : (j : ℕ) < N
        · by_cases c2 : 0 < (j : ℕ)
          · rw [ite_eq_left c1, ite_eq_left c2, ← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          · have c3 : (j : ℕ) = 0 := by omega
            rw [ite_eq_left c1, ite_eq_right c2, add_zero, c3]
            exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
        · have c3 : (j : ℕ) = N := by omega
          by_cases c2 : 0 < (j : ℕ)
          · rw [ite_eq_right c1, ite_eq_left c2, zero_add, c3]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          · rw [ite_eq_right c1, ite_eq_right c2, add_zero, neg_div]
            have : 0 ≤ 1 / R ^ 2 := by positivity
            linarith
      have h3 : 0 ≤ (if (j : ℕ) = 0 then r0 / 2 * (1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) else 0) := by positivity
      have h4 : 0 ≤ (if (j : ℕ) = N then rN / 2 * (1 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2) else 0) := by positivity
      have h5 := mul_le_mul_of_nonneg_left (add_le_add_three h2 h3 h4) ht
      have h6 : t * (1 / R ^ 2) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have h7 : |x - ((j : ℕ) : ℝ)| / R ≤ 1 / 2 + (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2 := by
        have h8 : (((j : ℕ) : ℝ) - x) ^ 2 / R ^ 2 = (|x - ((j : ℕ) : ℝ)| / R) ^ 2 := by
          rw [div_pow, sq_abs]; ring
        rw [h8]
        nlinarith [sq_nonneg (|x - ((j : ℕ) : ℝ)| / R - 1 / 2)]
      simp only at h5 ⊢
      linarith) i
  simp only [Matrix.mulVec, dotProduct] at h1
  have h2 : ∑ j, J i j * (|x - ((j : ℕ) : ℝ)| / R) = (∑ j, J i j * |x - ((j : ℕ) : ℝ)|) / R := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← hx, sub_self, div_le_iff₀ hR] at h1
  simpa using h1

end Resolvent

/-! ### The smoothing of an amplitude of two walls -/

/-- Jensen's inequality for weights with the sum at most `1`. -/
theorem norm_sq_weighted_le {ι : Type*} (s : Finset ι) {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i ≤ 1) (z : ι → ℂ) :
    ‖∑ i ∈ s, (p i : ℂ) * z i‖ ^ 2 ≤ ∑ i ∈ s, p i * ‖z i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, (p i : ℂ) * z i‖ ≤ ∑ i ∈ s, p i * ‖z i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]
  have h2 : (∑ i ∈ s, p i * ‖z i‖) ^ 2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * ‖z i‖ ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hp (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
  have h3 : 0 ≤ ∑ i ∈ s, p i * ‖z i‖ ^ 2 := Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (sq_nonneg _)
  calc _ ≤ (∑ i ∈ s, p i * ‖z i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hp1 h3
    _ = _ := one_mul _

/-- The map `g ↦ J g Jᵀ` on amplitudes of two walls. -/
noncomputable def pairSmooth {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : (Fin n → Fin n → ℂ) →ₗ[ℂ] (Fin n → Fin n → ℂ) where
  toFun g i j := ∑ x : Fin n × Fin n, ((J i x.1 * J j x.2 : ℝ) : ℂ) * g x.1 x.2
  map_add' g h := by
    funext i j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring

theorem pairSmooth_apply {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → Fin n → ℂ) (i j : Fin n) :
    pairSmooth J g i j = ∑ x : Fin n × Fin n, ((J i x.1 * J j x.2 : ℝ) : ℂ) * g x.1 x.2 := rfl

theorem pairSmooth_antisymm {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) {g : Fin n → Fin n → ℂ} (hg : ∀ i j, g j i = -g i j)
    (i j : Fin n) : pairSmooth J g j i = -pairSmooth J g i j := by
  rw [pairSmooth_apply, pairSmooth_apply, ← Finset.sum_neg_distrib, ← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hg x.1 x.2]
  push_cast
  ring

/-- **The mean distance after smoothing.** -/
theorem pairDist_pairSmooth_le {n R : ℕ} (hR : 0 < R) {J : Matrix (Fin n) (Fin n) ℝ} (hJ0 : ∀ i j, 0 ≤ J i j) (hJs : ∀ i j, J i j = J j i)
    (hJ1 : ∀ i, ∑ j, J i j ≤ 1) (hJm : ∀ i, ∑ j, J i j * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ R) (g : Fin n → Fin n → ℂ) :
    pairDist R (pairSmooth J g) ≤ pairDist R g + 2 * pairNormSq g := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  -- Jensen for each entry
  have h1 : ∀ i j, ‖pairSmooth J g i j‖ ^ 2 ≤ ∑ x : Fin n × Fin n, J i x.1 * J j x.2 * ‖g x.1 x.2‖ ^ 2 := by
    intro i j
    rw [pairSmooth_apply]
    refine norm_sq_weighted_le univ (p := fun x : Fin n × Fin n => J i x.1 * J j x.2)
      (fun x _ => mul_nonneg (hJ0 _ _) (hJ0 _ _)) ?_ fun x => g x.1 x.2
    rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum]
    exact (mul_le_mul (hJ1 i) (hJ1 j) (Finset.sum_nonneg fun j _ => hJ0 _ _) zero_le_one).trans_eq (one_mul 1)
  -- the mean distance of the kernel
  have h2 : ∀ a b : Fin n, ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * (J i a * J j b) ≤
      |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| + 2 * R := by
    intro a b
    have h3 : ∀ i j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * (J i a * J j b) ≤
        (J a i * |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)|) * J b j + |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| * (J a i * J b j) +
          J a i * (J b j * |((b : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
      intro i j
      have h4 : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ |((a : ℕ) : ℝ) - ((i : ℕ) : ℝ)| + |((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)| +
          |((b : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        have h5 := abs_sub_le ((i : ℕ) : ℝ) ((a : ℕ) : ℝ) ((j : ℕ) : ℝ)
        have h6 := abs_sub_le ((a : ℕ) : ℝ) ((b : ℕ) : ℝ) ((j : ℕ) : ℝ)
        rw [abs_sub_comm ((i : ℕ) : ℝ) ((a : ℕ) : ℝ)] at h5
        linarith
      have h7 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (hJ0 a i) (hJ0 b j))
      rw [hJs i a, hJs j b]
      linarith
    have hs0 : ∀ i, 0 ≤ ∑ j, J i j := fun i => Finset.sum_nonneg fun j _ => hJ0 _ _
    have hm0 : ∀ i, 0 ≤ ∑ j, J i j * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := fun i =>
      Finset.sum_nonneg fun j _ => mul_nonneg (hJ0 _ _) (abs_nonneg _)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h8 := mul_le_mul (hJm a) (hJ1 b) (hs0 b) hRr.le
    have h9 := mul_le_mul (hJ1 a) (hJm b) (hm0 b) zero_le_one
    have h10 := mul_le_mul_of_nonneg_left
      ((mul_le_mul (hJ1 a) (hJ1 b) (hs0 b) zero_le_one).trans_eq (one_mul 1)) (abs_nonneg (((a : ℕ) : ℝ) - ((b : ℕ) : ℝ)))
    linarith
  calc pairDist R (pairSmooth J g)
      ≤ ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / R * ∑ x : Fin n × Fin n, J i x.1 * J j x.2 * ‖g x.1 x.2‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h1 i j) (by positivity)
    _ = ∑ x : Fin n × Fin n, (∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * (J i x.1 * J j x.2)) / R * ‖g x.1 x.2‖ ^ 2 := by
        simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ x : Fin n × Fin n, (|((x.1 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)| + 2 * R) / R * ‖g x.1 x.2‖ ^ 2 :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h2 x.1 x.2) hRr.le) (sq_nonneg _)
    _ = pairDist R g + 2 * pairNormSq g := by
        rw [Fintype.sum_prod_type, pairDist, pairNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp

end IsingParticleCounting
