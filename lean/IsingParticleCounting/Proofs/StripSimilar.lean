-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripFrame
public import IsingParticleCounting.Proofs.StripSecond

@[expose] public section

/-!
# The transfer matrix of the strip and its symmetric form `B^(1/2) A² B^(1/2)`

Up to a positive factor the transfer matrix of the strip in a field is `A B A`. It has the same eigenvalues as `B^(1/2) A² B^(1/2)`. So
the energies of the strip are read off from an orthonormal basis of eigenvectors of `B^(1/2) A² B^(1/2)` in decreasing order.
-/

namespace IsingParticleCounting

open Matrix Finset PartP

section General
variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- A real symmetric matrix in the basis of its eigenvectors, in decreasing order of the eigenvalues. -/
theorem exists_sorted_onb {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    ∃ φ : Fin (Fintype.card n) → n → ℂ, IsONB φ ∧ (M.map fun x => (x : ℂ)) = diagOp φ hM.eigenvalues₀ := by
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he
  have hval : ∀ i, hM.eigenvalues (e i) = hM.eigenvalues₀ i := fun i => by
    unfold Matrix.IsHermitian.eigenvalues
    rw [← he, Equiv.symm_apply_apply]
  set φ : Fin (Fintype.card n) → n → ℂ := fun i a => ((hM.eigenvectorBasis (e i) a : ℝ) : ℂ) with hφ
  have horth : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0 := by
    intro i j
    have h1 := hM.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at h1
    have h2 := h1 (e i) (e j)
    rw [PiLp.inner_apply] at h2
    simp only [e.injective.eq_iff] at h2
    have h3 : star (φ i) ⬝ᵥ φ j = ((∑ a, inner ℝ (hM.eigenvectorBasis (e i) a) (hM.eigenvectorBasis (e j) a) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, hφ, Complex.star_def, Complex.conj_ofReal]
      push_cast
      refine sum_congr rfl fun a _ => ?_
      rw [Real.inner_apply]
      push_cast
      rfl
    rw [h3, h2]
    split_ifs <;> simp
  have honb : IsONB φ := IsONB.of_orth (Fintype.card_fin _) horth
  refine ⟨φ, honb, honb.eq_diagOp fun i => ?_⟩
  funext a
  have h1 := congrFun (hM.mulVec_eigenvectorBasis (e i)) a
  rw [hval] at h1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, hφ] at h1 ⊢
  exact_mod_cast h1

/-- `S A² S` has the eigenvalues of `A S² A`. -/
theorem exists_similar_onb {S A : Matrix n n ℂ} (hS : S.IsHermitian) (hA : A.IsHermitian) {v : ι → n → ℂ} (hv : IsONB v)
    (hcard : Fintype.card ι = Fintype.card n) {t : ι → ℝ} (ht : ∀ j, 0 < t j) (h : A * (S * S) * A = diagOp v t) :
    ∃ φ : ι → n → ℂ, IsONB φ ∧ S * (A * A) * S = diagOp φ t := by
  set φ : ι → n → ℂ := fun j => (((Real.sqrt (t j))⁻¹ : ℝ) : ℂ) • (S *ᵥ (A *ᵥ v j)) with hφ
  have hadj : ∀ {M : Matrix n n ℂ}, M.IsHermitian → ∀ x y : n → ℂ, star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
    intro M hM x y
    rw [Matrix.star_mulVec, hM.eq, Matrix.dotProduct_mulVec]
  have horth : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0 := by
    intro i j
    have h1 : star (S *ᵥ (A *ᵥ v i)) ⬝ᵥ (S *ᵥ (A *ᵥ v j)) = (t j : ℂ) * if i = j then 1 else 0 := by
      have h4 : A *ᵥ (S *ᵥ (S *ᵥ (A *ᵥ v j))) = (A * (S * S) * A) *ᵥ v j := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hadj hS, hadj hA, h4, h, hv.diagOp_apply, dotProduct_smul, hv.orth, smul_eq_mul]
    simp only [hφ]
    rw [star_smul, smul_dotProduct, dotProduct_smul, h1, Complex.star_def, Complex.conj_ofReal]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one, smul_eq_mul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have h2 := Real.mul_self_sqrt (ht i).le
      have h3 := (Real.sqrt_pos.2 (ht i)).ne'
      rw [← h2, Real.sqrt_mul_self (Real.sqrt_nonneg _)]
      norm_cast
      field_simp
    · simp [hij]
  have honb : IsONB φ := IsONB.of_orth hcard horth
  refine ⟨φ, honb, honb.eq_diagOp fun j => ?_⟩
  simp only [hφ]
  rw [Matrix.mulVec_smul, smul_comm]
  congr 1
  have h1 : (S * (A * A) * S) *ᵥ (S *ᵥ (A *ᵥ v j)) = S *ᵥ (A *ᵥ ((A * (S * S) * A) *ᵥ v j)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h, hv.diagOp_apply, Matrix.mulVec_smul, Matrix.mulVec_smul]

end General

variable {R N : ℕ}

theorem diagonal_isHermitian_ofReal {n : Type*} [DecidableEq n] (x : n → ℝ) :
    (Matrix.diagonal fun a => (x a : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  simp

theorem fieldFactor_sq (u : ℝ) (R N : ℕ) : fieldFactor u R N * fieldFactor u R N =
    Matrix.diagonal fun η => (Real.exp (u / R * fieldSum R univ η) : ℂ) := by
  unfold fieldFactor
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext η
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  by_cases hR : (R : ℝ) = 0
  · simp [hR]
  · field_simp
    ring

/-- The field enters the transfer matrix through the two diagonal factors. -/
theorem stripMatrix_field (N : ℕ) (β h : ℝ) (η ζ : Fin N → Bool) : stripMatrix N β h η ζ =
    Real.exp (h / 2 * ∑ j, LatticeGibbs.spin (η j)) * stripMatrix N β 0 η ζ * Real.exp (h / 2 * ∑ j, LatticeGibbs.spin (ζ j)) := by
  simp only [stripMatrix, Matrix.of_apply, stripRowEnergy]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **The transfer matrix of the strip is `A B A` up to a positive factor.** -/
theorem exists_factor (hR : 1 ≤ R) (hN : 1 ≤ N) (u : ℝ) : ∃ c : ℝ, 0 < c ∧
    fieldFactor u R N * B R N * fieldFactor u R N =
      (c : ℂ) • ((stripMatrix N (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))).map fun x => (x : ℂ)) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hβ : 0 < betaR R := by unfold betaR; linarith [one_div_pos.2 hR0, betaC_pos]
  obtain ⟨K, hK, hKe⟩ := stripTransfer0_eq hN hβ
  obtain ⟨f⟩ := exists_stripFrame hR hN
  obtain ⟨Λ, hΛ, hT⟩ := f.T0_eq
  have htop : 0 < topEig (T0 R N) := by
    unfold topEig
    rw [hT, f.onb.spectrum_diagOp]
    refine lt_of_lt_of_le (b := Λ * Real.exp (-(∑ m ∈ (noMode N).val, f.e m) / R)) (by positivity) ?_
    exact le_csSup (Set.finite_range _).bddAbove ⟨noMode N, rfl⟩
  set h : ℝ := u * (R : ℝ) ^ (-(15 / 8 : ℝ)) with hh
  set a : ℝ := Real.exp (-(h / 2 * (N * magnetization R))) with ha
  have hpow : u / (2 * R) * (R : ℝ) ^ (-(7 / 8 : ℝ)) = h / 2 := by
    have h1 : (R : ℝ) ^ (-(15 / 8 : ℝ)) = (R : ℝ) ^ (-(7 / 8 : ℝ)) * (R : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hR0]; norm_num
    rw [hh, h1]
    field_simp
  have hfac : ∀ η : Fin N → Bool, Real.exp (u / (2 * R) * fieldSum R univ η) =
      a * Real.exp (h / 2 * ∑ j, LatticeGibbs.spin (η j)) := by
    intro η
    rw [ha, ← Real.exp_add]
    congr 1
    unfold fieldSum
    rw [← mul_assoc, hpow, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨a * a * ((topEig (T0 R N))⁻¹ * K), by positivity, ?_⟩
  ext η ζ
  unfold fieldFactor
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.map_apply, stripMatrix_field, hfac, hfac]
  unfold B
  rw [Matrix.smul_apply, show T0 R N η ζ = _ from hKe η ζ]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem B_isHermitian (hR : 1 ≤ R) (hN : 1 ≤ N) : (B R N).IsHermitian := by
  obtain ⟨f⟩ := exists_stripFrame hR hN
  rw [f.B_eq]
  exact diagOp_isHermitian _ _

theorem sqrtB_eq (f : StripFrame R N) :
    sqrtB R N = diagOp f.ψ fun S => Real.exp (-(∑ m ∈ S.val, f.e m) / R) ^ (1 / 2 : ℝ) := by
  unfold sqrtB
  rw [f.B_eq, f.onb.cfc_diagOp]

theorem sqrtB_mul_self (hR : 1 ≤ R) (hN : 1 ≤ N) : sqrtB R N * sqrtB R N = B R N := by
  obtain ⟨f⟩ := exists_stripFrame hR hN
  rw [sqrtB_eq f, f.onb.diagOp_mul, f.B_eq]
  congr 1
  funext S
  rw [← Real.rpow_add (Real.exp_pos _)]
  norm_num

theorem sqrtB_isHermitian (hR : 1 ≤ R) (hN : 1 ≤ N) : (sqrtB R N).IsHermitian := by
  obtain ⟨f⟩ := exists_stripFrame hR hN
  rw [sqrtB_eq f]
  exact diagOp_isHermitian _ _

/-- **The energies of the strip from `B^(1/2) A² B^(1/2)`**: an orthonormal basis of eigenvectors with the eigenvalues in decreasing
order. -/
theorem exists_That_basis (hR : 1 ≤ R) (hN : 1 ≤ N) (u : ℝ) :
    ∃ (φ : Fin (Fintype.card (Fin N → Bool)) → (Fin N → Bool) → ℂ) (t : Fin (Fintype.card (Fin N → Bool)) → ℝ),
      IsONB φ ∧ That u R N = diagOp φ t ∧ Antitone t ∧ (∀ i, 0 < t i) ∧
      ∀ i, stripEnergy u R N i = -R * Real.log (t i / t ⟨0, Fintype.card_pos⟩) := by
  obtain ⟨c, hc, hABA⟩ := exists_factor hR hN u
  obtain ⟨v, hv, hM⟩ := exists_sorted_onb (stripMatrix_isHermitian N (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ))))
  rw [hM, diagOp_smul] at hABA
  set τ := (stripMatrix_isHermitian N (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))).eigenvalues₀ with hτ
  have hA : (fieldFactor u R N).IsHermitian := diagonal_isHermitian_ofReal _
  obtain ⟨f⟩ := exists_stripFrame hR hN
  -- the eigenvalues are positive
  have hpos : ∀ i, 0 < c * τ i := by
    intro i
    have h1 := hv.form_eq (fun j => c * τ j) (v i)
    rw [sum_eq_single i (fun j _ hj => by rw [hv.orth, ite_eq_right hj]; simp) (fun h => absurd (mem_univ _) h), hv.orth,
      ite_eq_left rfl, norm_one, one_pow, mul_one, ← hABA, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← hA.eq, ← Matrix.star_mulVec, hA.eq, f.B_eq, f.onb.form_eq] at h1
    rw [← h1]
    have hne : fieldFactor u R N *ᵥ v i ≠ 0 := by
      intro h0
      have h2 : v i = 0 := by
        funext η
        have h3 := congrFun h0 η
        unfold fieldFactor at h3
        rw [Matrix.mulVec_diagonal] at h3
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd (Complex.ofReal_eq_zero.1 h4) (Real.exp_pos _).ne'
        · exact h4
      have h5 := hv.orth i i
      rw [ite_eq_left rfl, h2, dotProduct_zero] at h5
      exact zero_ne_one h5
    obtain ⟨S, hS⟩ : ∃ S, star (f.ψ S) ⬝ᵥ (fieldFactor u R N *ᵥ v i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (f.onb.ext_coord fun S => by rw [hcon S, dotProduct_zero])
    exact sum_pos' (fun S _ => by positivity) ⟨S, mem_univ _, by positivity⟩
  obtain ⟨φ, hφ, hT⟩ := exists_similar_onb (sqrtB_isHermitian hR hN) hA hv (Fintype.card_fin _) hpos
    (by rw [sqrtB_mul_self hR hN]; exact hABA)
  refine ⟨φ, fun i => c * τ i, hφ, hT, fun i j hij => ?_, hpos, fun i => ?_⟩
  · exact mul_le_mul_of_nonneg_left ((stripMatrix_isHermitian N _ _).eigenvalues₀_antitone hij) hc.le
  · unfold stripEnergy stripEigenvalue
    rw [mul_div_mul_left _ _ hc.ne']

/-- **The energies without a field from `B`.** -/
theorem exists_B_basis (hR : 1 ≤ R) (hN : 1 ≤ N) :
    ∃ (φ : Fin (Fintype.card (Fin N → Bool)) → (Fin N → Bool) → ℂ) (b : Fin (Fintype.card (Fin N → Bool)) → ℝ),
      IsONB φ ∧ B R N = diagOp φ b ∧ Antitone b ∧ (∀ i, 0 < b i) ∧ ∀ i, stripEnergy 0 R N i = -R * Real.log (b i) := by
  obtain ⟨φ, t, hφ, hT, ht, hpos, hE⟩ := exists_That_basis hR hN 0
  have h1 : That 0 R N = B R N := by
    unfold That
    rw [fieldFactor_sq, ← sqrtB_mul_self hR hN]
    have : (Matrix.diagonal fun η : Fin N → Bool => (Real.exp (0 / (R : ℝ) * fieldSum R univ η) : ℂ)) = 1 := by
      simp
    rw [this, Matrix.mul_one]
  rw [h1] at hT
  obtain ⟨f⟩ := exists_stripFrame hR hN
  have htop : t ⟨0, Fintype.card_pos⟩ = 1 := by
    have h2 : Set.range t = Set.range fun S : EvenSet N => Real.exp (-(∑ m ∈ S.val, f.e m) / R) := by
      rw [← hφ.spectrum_diagOp, ← hT, f.B_eq, f.onb.spectrum_diagOp]
    have hR0 : (0 : ℝ) < R := by positivity
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ : t ⟨0, Fintype.card_pos⟩ ∈ Set.range fun S : EvenSet N => Real.exp (-(∑ m ∈ S.val, f.e m) / R) :=
        h2 ▸ ⟨_, rfl⟩
      rw [← hS]
      refine Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sum_nonneg fun m _ => ?_)) hR0.le)
      exact ((kappaR_pos hR).trans (f.lt_e m)).le
    · obtain ⟨i, hi⟩ : (1 : ℝ) ∈ Set.range t := h2 ▸ ⟨noMode N, by simp [noMode]⟩
      rw [← hi]
      exact ht (Fin.mk_le_of_le_val (Nat.zero_le _))
  refine ⟨φ, t, hφ, hT, ht, hpos, fun i => ?_⟩
  rw [hE, htop, div_one]

/-- **The spectrum without a field**: the energies are the sums of the energies of even numbers of distinct modes. -/
theorem sum_stripEnergy_zero (hR : 1 ≤ R) (hN : 1 ≤ N) (f : StripFrame R N) (g : ℝ → ℝ) :
    ∑ i, g (stripEnergy 0 R N i) = ∑ S : EvenSet N, g (∑ m ∈ S.val, f.e m) := by
  obtain ⟨φ, b, hφ, hB, -, -, hE⟩ := exists_B_basis hR hN
  have h1 := f.onb.sum_eq hφ (f.B_eq.symm.trans hB) fun x => g (-R * Real.log x)
  simp only [hE]
  rw [← h1]
  refine sum_congr rfl fun S _ => ?_
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  rw [Real.log_exp]
  congr 1
  field_simp

end IsingParticleCounting
