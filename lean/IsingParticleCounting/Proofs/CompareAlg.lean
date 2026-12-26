-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Two positive matrices that are close to each other entry by entry

Let `A` and `B` be real symmetric matrices with `|A - B| ≤ δ A` in each entry, and let `B = ∑ c_k v_k v_kᵀ` with vectors of norm at most one. If
`0 ≤ G ≤ 1` and `G ≤ Λ A`, the trace of `G` is at most the number of the terms `k ∈ Z`, plus `Λ` times the sum of the other `c_k`, plus an error.
-/

namespace IsingParticleCounting

open scoped InnerProductSpace

section Forms
variable {ι : Type*} [Fintype ι]

/-- The quadratic form of a matrix. -/
def qform (M : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * x j * M i j

theorem qform_sub (M N : ι → ι → ℝ) (x : ι → ℝ) : qform (fun i j => M i j - N i j) x = qform M x - qform N x := by
  simp only [qform, mul_sub, Finset.sum_sub_distrib]

/-- The quadratic form of a Gram matrix. -/
theorem qform_gram {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (y : ι → X) (x : ι → ℝ) :
    qform (fun i j => (⟪y i, y j⟫_ℂ).re) x = ‖∑ i, ((x i : ℝ) : ℂ) • y i‖ ^ 2 := by
  have h1 : ‖∑ i, ((x i : ℝ) : ℂ) • y i‖ ^ 2 = (⟪∑ i, ((x i : ℝ) : ℂ) • y i, ∑ i, ((x i : ℝ) : ℂ) • y i⟫_ℂ).re := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i, ((x i : ℝ) : ℂ) • y i)
    simpa using this.symm
  rw [h1, sum_inner, Complex.re_sum, qform]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- The trace in any orthonormal basis. -/
theorem sum_qform_basis {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι)) (M : ι → ι → ℝ) :
    ∑ k, qform M (b k) = ∑ i, M i i := by
  classical
  have h1 : ∀ i j, ∑ k, b k i * b k j = if i = j then 1 else 0 := by
    intro i j
    have h2 := b.sum_inner_mul_inner (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, eq_comm] using h2
  simp only [qform]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · rw [← Finset.sum_mul, h1, ite_eq_left rfl, one_mul]
  · intro j _ hj
    rw [← Finset.sum_mul, h1, ite_eq_right (Ne.symm hj), zero_mul]
  · simp

/-- An orthonormal basis whose vectors lie in a given subspace or are orthogonal to it. -/
theorem exists_adapted_basis (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ (p q : ℕ) (b : OrthonormalBasis (Fin p ⊕ Fin q) ℝ (EuclideanSpace ℝ ι)), p = Module.finrank ℝ K ∧
      ∀ k, ∀ x ∈ K, ⟪b (Sum.inr k), x⟫_ℝ = 0 := by
  refine ⟨_, _, ((stdOrthonormalBasis ℝ K).prod (stdOrthonormalBasis ℝ Kᗮ)).map K.orthogonalDecomposition.symm, rfl, fun k x hx => ?_⟩
  have h1 : (((stdOrthonormalBasis ℝ K).prod (stdOrthonormalBasis ℝ Kᗮ)).map K.orthogonalDecomposition.symm) (Sum.inr k) =
      ((stdOrthonormalBasis ℝ Kᗮ) k : EuclideanSpace ℝ ι) := by
    simp
  rw [h1]
  exact Submodule.inner_left_of_mem_orthogonal hx ((stdOrthonormalBasis ℝ Kᗮ) k).2

/-- **The comparison of the traces.** -/
theorem trace_compare {κ : Type*} [Fintype κ] [DecidableEq κ] {G A B : ι → ι → ℝ} {Λ δ τ : ℝ} {c : κ → ℝ} {v : κ → ι → ℝ}
    (Z : Finset κ) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hG1 : ∀ x : ι → ℝ, qform G x ≤ ∑ i, x i ^ 2)
    (hG2 : ∀ x : ι → ℝ, qform G x ≤ Λ * qform A x) (hA1 : ∀ x : ι → ℝ, qform A x ≤ ∑ i, x i ^ 2)
    (hAt : ∑ i, A i i ≤ τ) (hAB : ∀ i j, |A i j - B i j| ≤ δ * A i j)
    (hB : ∀ i j, B i j = ∑ k, c k * (v k i * v k j)) (hc : ∀ k, 0 ≤ c k) (hv : ∀ k, ∑ i, v k i ^ 2 ≤ 1) :
    ∑ i, G i i ≤ Z.card + Λ * (∑ k ∈ Zᶜ, c k + (τ + Z.card) * δ) := by
  classical
  let w : κ → EuclideanSpace ℝ ι := fun k => WithLp.toLp 2 (v k)
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Z.image w : Set (EuclideanSpace ℝ ι))
  obtain ⟨p, q, b, hp, hb⟩ := exists_adapted_basis K
  have hpZ : (p : ℝ) ≤ Z.card := by
    have h1 : p ≤ Z.card := by rw [hp]; exact (finrank_span_finset_le_card _).trans Finset.card_image_le
    exact_mod_cast h1
  have hnorm : ∀ x : EuclideanSpace ℝ ι, ∑ i, x i ^ 2 = ‖x‖ ^ 2 := fun x => by rw [EuclideanSpace.real_norm_sq_eq]
  have hb1 : ∀ k, ∑ i, b k i ^ 2 = 1 := fun k => by rw [hnorm, b.orthonormal.1 k, one_pow]
  -- the difference of the two forms
  have hdiff : ∀ x : ι → ℝ, |qform (fun i j => A i j - B i j) x| ≤ δ * ∑ i, x i ^ 2 := by
    intro x
    calc |qform (fun i j => A i j - B i j) x| ≤ ∑ i, ∑ j, |x i| * |x j| * (δ * A i j) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hAB i j) (by positivity)
      _ = δ * qform A fun i => |x i| := by
          simp only [qform, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ δ * ∑ i, |x i| ^ 2 := mul_le_mul_of_nonneg_left (hA1 _) hδ
      _ = _ := by simp only [sq_abs]
  -- the form of `B`
  have hBform : ∀ x : EuclideanSpace ℝ ι, qform B x = ∑ k, c k * ⟪x, w k⟫_ℝ ^ 2 := by
    intro x
    have h1 : ∀ k, ⟪x, w k⟫_ℝ = ∑ i, x i * v k i := fun k => by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply]
    have h2 : ∀ k, c k * ⟪x, w k⟫_ℝ ^ 2 = ∑ i, ∑ j, c k * (x i * v k i * (x j * v k j)) := fun k => by
      rw [h1, sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp only [h2, qform, hB, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hBsum : ∑ k, qform B (b (Sum.inr k)) ≤ ∑ k ∈ Zᶜ, c k := by
    simp only [hBform]
    rw [Finset.sum_comm, ← Finset.sum_add_sum_compl Z]
    have h1 : ∑ k ∈ Z, ∑ j, c k * ⟪b (Sum.inr j), w k⟫_ℝ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j _ => ?_
      rw [hb j (w k) (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem w hk)))]
      ring
    rw [h1, zero_add]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (hc k) ?_
    have h2 : Orthonormal ℝ fun j => b (Sum.inr j) := b.orthonormal.comp _ Sum.inr_injective
    have h3 := h2.sum_inner_products_le (w k) (s := Finset.univ)
    simp only [Real.norm_eq_abs, sq_abs] at h3
    exact h3.trans (by rw [← hnorm]; exact hv k)
  have hAsum : ∑ k, qform A (b (Sum.inr k)) ≤ ∑ k ∈ Zᶜ, c k + (τ + Z.card) * δ := by
    have h1 := sum_qform_basis b fun i j => A i j - B i j
    rw [Fintype.sum_sum_type] at h1
    have h2 : ∑ i, (A i i - B i i) ≤ δ * τ := by
      calc ∑ i, (A i i - B i i) ≤ ∑ i, δ * A i i := Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hAB i i)
        _ = δ * ∑ i, A i i := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hAt hδ
    have h3 : -(p * δ) ≤ ∑ k, qform (fun i j => A i j - B i j) (b (Sum.inl k)) := by
      have h4 : ∑ _k : Fin p, (-δ) ≤ ∑ k, qform (fun i j => A i j - B i j) (b (Sum.inl k)) := Finset.sum_le_sum fun k _ => by
        have := (abs_le.1 (hdiff (b (Sum.inl k)))).1
        rwa [hb1, mul_one] at this
      simpa using h4
    have h5 : ∑ k, qform A (b (Sum.inr k)) = ∑ k, qform (fun i j => A i j - B i j) (b (Sum.inr k)) + ∑ k, qform B (b (Sum.inr k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [qform_sub]; ring
    have h6 : (p : ℝ) * δ ≤ Z.card * δ := mul_le_mul_of_nonneg_right hpZ hδ
    rw [h5]
    linarith
  rw [← sum_qform_basis b G, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · calc ∑ k, qform G (b (Sum.inl k)) ≤ ∑ _k : Fin p, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hG1 _).trans_eq (hb1 _)
      _ ≤ _ := by simpa using hpZ
  · calc ∑ k, qform G (b (Sum.inr k)) ≤ ∑ k, Λ * qform A (b (Sum.inr k)) := Finset.sum_le_sum fun k _ => hG2 _
      _ = Λ * ∑ k, qform A (b (Sum.inr k)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAsum hΛ

end Forms

/-- Normalized joint probabilities: relative errors of the joint and of the marginal probabilities give a relative error of the quotient. -/
theorem abs_normalized_sub_le {p p' q r r' z δ : ℝ} (hp : 0 < p) (hp' : 0 < p') (hq : 0 ≤ q) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hr : |r - p| ≤ δ * p) (hr' : |r' - p'| ≤ δ * p') (hz : |z - q| ≤ δ * q) :
    |(Real.sqrt p)⁻¹ * (Real.sqrt p')⁻¹ * q - (Real.sqrt r)⁻¹ * (Real.sqrt r')⁻¹ * z| ≤
      10 * δ * ((Real.sqrt p)⁻¹ * (Real.sqrt p')⁻¹ * q) := by
  have key : ∀ {p r : ℝ}, 0 < p → |r - p| ≤ δ * p → (1 - δ) * Real.sqrt p ≤ Real.sqrt r ∧ Real.sqrt r ≤ (1 + δ) * Real.sqrt p := by
    intro p r hp hr
    have h2 := abs_le.1 hr
    have h3 := Real.sq_sqrt hp.le
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, h3]
      nlinarith
    · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, h3]
      nlinarith
  obtain ⟨a1, a2⟩ := key hp hr
  obtain ⟨b1, b2⟩ := key hp' hr'
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hs' : 0 < Real.sqrt p' := Real.sqrt_pos.2 hp'
  have hz2 := abs_le.1 hz
  generalize Real.sqrt p = x at *
  generalize Real.sqrt p' = x' at *
  generalize Real.sqrt r = y at *
  generalize Real.sqrt r' = y' at *
  have hd : 0 < 1 - δ := by linarith
  have hy : 0 < y := (mul_pos hd hs).trans_le a1
  have hy' : 0 < y' := (mul_pos hd hs').trans_le b1
  have hP : 0 < x * x' := mul_pos hs hs'
  have hY : 0 < y * y' := mul_pos hy hy'
  have hlow : (1 - δ) ^ 2 * (x * x') ≤ y * y' := by
    calc (1 - δ) ^ 2 * (x * x') = ((1 - δ) * x) * ((1 - δ) * x') := by ring
      _ ≤ _ := mul_le_mul a1 b1 (by positivity) hy.le
  have hup : y * y' ≤ (1 + δ) ^ 2 * (x * x') := by
    calc y * y' ≤ ((1 + δ) * x) * ((1 + δ) * x') := mul_le_mul a2 b2 hy'.le (by positivity)
      _ = _ := by ring
  have e1 : x⁻¹ * x'⁻¹ * q = q / (x * x') := by field_simp
  have e2 : y⁻¹ * y'⁻¹ * z = z / (y * y') := by field_simp
  rw [e1, e2]
  have hzn : 0 ≤ z := by nlinarith
  have hA : z / (y * y') ≤ (1 + 10 * δ) * (q / (x * x')) := by
    rw [div_le_iff₀ hY]
    have h4 : (1 + 10 * δ) * (q / (x * x')) * ((1 - δ) ^ 2 * (x * x')) = (1 + 10 * δ) * (1 - δ) ^ 2 * q := by field_simp
    have h5 : (1 + 10 * δ) * (q / (x * x')) * ((1 - δ) ^ 2 * (x * x')) ≤ (1 + 10 * δ) * (q / (x * x')) * (y * y') :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    have h6 : 1 + δ ≤ (1 + 10 * δ) * (1 - δ) ^ 2 := by
      have : 0 ≤ δ * ((1 - 2 * δ) * (7 - 5 * δ)) := mul_nonneg h0 (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 hq
    linarith
  have hB : (1 - 10 * δ) * (q / (x * x')) ≤ z / (y * y') := by
    rw [le_div_iff₀ hY]
    rcases le_total (1 - 10 * δ) 0 with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h4 (by positivity)) hY.le).trans hzn
    · have h5 : (1 - 10 * δ) * (q / (x * x')) * (y * y') ≤ (1 - 10 * δ) * (q / (x * x')) * ((1 + δ) ^ 2 * (x * x')) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      have h6 : (1 - 10 * δ) * (q / (x * x')) * ((1 + δ) ^ 2 * (x * x')) = (1 - 10 * δ) * (1 + δ) ^ 2 * q := by field_simp
      have h7 : (1 - 10 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
      have h8 := mul_le_mul_of_nonneg_right h7 hq
      linarith
  rw [abs_le]
  constructor <;> linarith

end IsingParticleCounting
