-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripLowForm

@[expose] public section

/-!
# One scale: the form of the low energies

For a vector `v` orthogonal to the vacuum, the inequality for one normalized vector, the formula for the field in the positions of two
walls, and the bounds for the resolvent terms give a lower bound of `R (‖v‖² - ⟨v, T̂_u v⟩)` by the energy `1.05 μ` of the part `Y v`
and by the form of the amplitude of `X v`.
-/

namespace IsingParticleCounting

open Matrix Finset PartP

variable {R N : ℕ}

namespace StripFrame

variable (f : StripFrame R N) {χ₁ χ₂ : ℝ → ℝ}

theorem coord_vacuum {v : (Fin N → Bool) → ℂ} (hv : star (vacuum R N) ⬝ᵥ v = 0) {S : EvenSet N} (hS : S.val.card = 0) :
    star (f.ψ S) ⬝ᵥ v = 0 := by
  have h1 : S = noMode N := Subtype.ext (card_eq_zero.1 hS)
  rw [f.vacuum_eq, star_smul, smul_dotProduct, smul_eq_mul] at hv
  rcases mul_eq_zero.1 hv with h2 | h2
  · have h3 := f.norm_z
    rw [← norm_star, h2, norm_zero] at h3
    exact absurd h3 zero_ne_one
  · rwa [h1]

include f in
/-- `‖X v‖² + ‖Y v‖² = ‖v‖²` for `v` orthogonal to the vacuum. -/
theorem normSq_split (hR : 1 ≤ R) (hχ : IsCutoffPair χ₁ χ₂) {v : (Fin N → Bool) → ℂ} (hv : star (vacuum R N) ⬝ᵥ v = 0) :
    normSq (opX χ₁ R N *ᵥ v) + normSq (opY χ₂ R N *ᵥ v) = normSq v := by
  unfold normSq
  rw [f.onb.normSq_eq, f.onb.normSq_eq, f.onb.normSq_eq, f.opX_eq hR, f.opY_eq hR, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [f.onb.coord_diagOp, f.onb.coord_diagOp, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases h0 : S.val.card = 0
  · rw [f.coord_vacuum hv h0]; simp
  · by_cases h2 : S.val.card = 2
    · have h3 := hχ.sq_add_sq (f.energy S) (f.energy_nonneg hR S)
      simp only [h2, ite_true, mul_one, show ¬ (4 ≤ 2) by norm_num, ite_false, add_zero]
      rw [← add_mul, h3, one_mul]
    · have h4 : 4 ≤ S.val.card := by obtain ⟨r, hr⟩ := S.2; omega
      simp [h2, h4]

include f in
theorem pairNormSq_opX (hR : 1 ≤ R) (v : (Fin N → Bool) → ℂ) :
    pairNormSq (twoWall R N (opX χ₁ R N *ᵥ v)) = normSq (opX χ₁ R N *ᵥ v) := by
  unfold normSq
  rw [f.pairNormSq_twoWall, f.onb.normSq_eq]
  refine sum_congr rfl fun S _ => ?_
  rw [f.opX_eq hR, f.onb.coord_diagOp]
  by_cases h2 : S.val.card = 2 <;> simp [h2]

include f in
theorem pairForm_opX (hR : 1 ≤ R) (v : (Fin N → Bool) → ℂ) :
    pairForm (wallEnergy R N) (twoWall R N (opX χ₁ R N *ᵥ v)) = form (H0 R N) (opX χ₁ R N *ᵥ v) := by
  unfold form
  rw [f.pairForm_twoWall, f.H0_eq hR, f.onb.form_eq]
  refine sum_congr rfl fun S _ => ?_
  rw [f.opX_eq hR, f.onb.coord_diagOp]
  by_cases h2 : S.val.card = 2 <;> simp [h2]

include f in
theorem Qmid_isHermitian (hR : 1 ≤ R) : (Qmid R N).IsHermitian := by
  rw [f.Qmid_eq hR]; exact diagOp_isHermitian _ _

theorem mu_pos : 0 < mu := by unfold mu kappa; norm_num

include f in
theorem Qmid_opX (hR : 1 ≤ R) (hχ : IsCutoffPair χ₁ χ₂) (v : (Fin N → Bool) → ℂ) :
    Qmid R N *ᵥ (opX χ₁ R N *ᵥ v) = opX χ₁ R N *ᵥ v := by
  rw [Matrix.mulVec_mulVec, f.Qmid_eq hR, f.opX_eq hR, f.onb.diagOp_mul]
  congr 2
  funext S
  by_cases h2 : S.val.card = 2
  · by_cases h3 : f.energy S ≤ 1.9 * mu
    · simp [h2, h3]
    · have h4 : χ₁ (f.energy S) = 0 := hχ.eq_zero _ (by have := mu_pos; push Not at h3; nlinarith)
      simp [h4]
  · simp [h2]

include f in
theorem Plow_opEta (hR : 1 ≤ R) (hχ : IsCutoffPair χ₁ χ₂) (v : (Fin N → Bool) → ℂ) :
    Plow R N *ᵥ (opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ v)) = opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ v) := by
  have h1 : Plow R N * opEta χ₁ χ₂ R N * opX χ₁ R N = opEta χ₁ χ₂ R N * opX χ₁ R N := by
    unfold opEta
    rw [f.Plow_eq hR, f.cfc_H0 hR, f.opX_eq hR, f.onb.diagOp_mul, f.onb.diagOp_mul, f.onb.diagOp_mul]
    congr 1
    funext S
    by_cases h2 : S.val.card = 2
    · by_cases h3 : f.energy S ≤ 1.4 * mu
      · have h4 := f.energy_pos hR (S := S) (by omega)
        simp [h2, h3, h4]
      · have h4 : χ₁ (f.energy S) = 0 := hχ.eq_zero _ (not_le.1 h3).le
        simp [h4]
    · simp [h2]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]

include f in
theorem normSq_opEta_le (hR : 1 ≤ R) (hχ : IsCutoffPair χ₁ χ₂) (v : (Fin N → Bool) → ℂ) :
    normSq (opEta χ₁ χ₂ R N *ᵥ v) ≤ normSq v := by
  unfold normSq opEta
  rw [f.onb.normSq_eq, f.onb.normSq_eq, f.cfc_H0 hR]
  refine sum_le_sum fun S _ => ?_
  rw [f.onb.coord_diagOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_of_le_one_left (by positivity) ?_
  have hE := f.energy_nonneg hR S
  obtain ⟨h1, h2⟩ := hχ.mem₁ _ hE
  obtain ⟨h3, -⟩ := hχ.mem₂ _ hE
  have h4 : Real.exp (-f.energy S / (2 * R)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine pow_le_one₀ (by positivity) ?_
  rw [div_le_one (by linarith)]
  exact (mul_le_of_le_one_left h1 h4).trans (by linarith)

include f in
/-- **The form of the low energies at one scale.** -/
theorem low_form (hR : 1 ≤ R) (hχ : IsCutoffPair χ₁ χ₂) {u C P U U' : ℝ} (hu : 0 < u) (hU : 0 ≤ U) (hU' : 0 ≤ U') (hP : 0 ≤ P)
    (hred : ∀ ψ : (Fin N → Bool) → ℂ, star (vacuum R N) ⬝ᵥ ψ = 0 → normSq ψ = 1 →
      form (That u R N) ψ ≤ 1 - 1 / R * (1.05 * mu * normSq (opY χ₂ R N *ᵥ ψ) +
          form (H0 R N - (u : ℂ) • Vbulk u R N) (opX χ₁ R N *ᵥ ψ) -
          u ^ 2 / 0.05 * form (Vbulk u R N * Pultra R N * PartP.resolvent R N * Pultra R N * Vbulk u R N)
            (opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ ψ))) +
        u / (2 * R) * opNorm (doubleComm χ₁ χ₂ u R N) + C * u * Real.log (1 / u) / R)
    (hpot : ∀ ψ : (Fin N → Bool) → ℂ,
      |form (Qmid R N * Vbulk u R N * Qmid R N) ψ + 2 * M0 * pairDist R (twoWall R N (Qmid R N *ᵥ ψ))| ≤ P * normSq ψ)
    (hult : ∀ ψ : (Fin N → Bool) → ℂ, Plow R N *ᵥ ψ = ψ → normSq ψ = 1 →
      form (Vbulk u R N * Qultra R N * PartP.resolvent R N * Qultra R N * Vbulk u R N) ψ ≤ U)
    (hfour : ∀ ψ : (Fin N → Bool) → ℂ, Plow R N *ᵥ ψ = ψ → normSq ψ = 1 →
      form (Vbulk u R N * sector4 R N * PartP.resolvent R N * sector4 R N * Vbulk u R N) ψ ≤ U')
    {v : (Fin N → Bool) → ℂ} (hv : star (vacuum R N) ⬝ᵥ v = 0) :
    1.05 * mu * (normSq v - normSq (opX χ₁ R N *ᵥ v)) + form (H0 R N) (opX χ₁ R N *ᵥ v) +
        2 * M0 * u * pairDist R (twoWall R N (opX χ₁ R N *ᵥ v)) ≤
      R * (normSq v - form (That u R N) v) +
        (u * P + 20 * u ^ 2 * (U + U') + u / 2 * opNorm (doubleComm χ₁ χ₂ u R N) + C * u * Real.log (1 / u)) * normSq v := by
  have hR0 : (0 : ℝ) < R := by positivity
  -- the bounds for normalized vectors hold for all vectors
  have hscale : ∀ (M : Op N) (K : ℝ), 0 ≤ K → (∀ ψ : (Fin N → Bool) → ℂ, Plow R N *ᵥ ψ = ψ → normSq ψ = 1 → form M ψ ≤ K) →
      ∀ ψ : (Fin N → Bool) → ℂ, Plow R N *ᵥ ψ = ψ → form M ψ ≤ K * normSq ψ := by
    intro M K hK h ψ hψ
    by_cases h0 : normSq ψ = 0
    · rw [h0, normSq_eq_zero h0]; simp [form]
    · have hpos : 0 < normSq ψ := lt_of_le_of_ne (normSq_nonneg ψ) (Ne.symm h0)
      have ha : ‖(((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (normSq ψ)⁻¹ := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
      have h1 := h ((((Real.sqrt (normSq ψ))⁻¹ : ℝ) : ℂ) • ψ) (by rw [Matrix.mulVec_smul, hψ])
        (by rw [normSq_smul, ha, inv_mul_cancel₀ h0])
      rw [form_smul, ha, inv_mul_le_iff₀ hpos] at h1
      linarith
  -- a normalized vector
  have hunit : ∀ v : (Fin N → Bool) → ℂ, star (vacuum R N) ⬝ᵥ v = 0 → normSq v = 1 →
      1.05 * mu * (1 - normSq (opX χ₁ R N *ᵥ v)) + form (H0 R N) (opX χ₁ R N *ᵥ v) +
        2 * M0 * u * pairDist R (twoWall R N (opX χ₁ R N *ᵥ v)) ≤
      R * (1 - form (That u R N) v) +
        (u * P + 20 * u ^ 2 * (U + U') + u / 2 * opNorm (doubleComm χ₁ χ₂ u R N) + C * u * Real.log (1 / u)) := by
    intro v hv hv1
    have h1 := hred v hv hv1
    have hsplit := f.normSq_split hR hχ hv
    rw [hv1] at hsplit
    set x := opX χ₁ R N *ᵥ v with hx
    have hx1 : normSq x ≤ 1 := by linarith [normSq_nonneg (opY χ₂ R N *ᵥ v)]
    have h2 := hpot x
    rw [form_conj (f.Qmid_isHermitian hR) _ (f.Qmid_opX hR hχ v), f.Qmid_opX hR hχ v] at h2
    have h3 := (abs_le.1 h2).2
    have h4 : P * normSq x ≤ P := mul_le_of_le_one_right hP hx1
    have hlow := f.Plow_opEta hR hχ v
    have hy1 : normSq (opEta χ₁ χ₂ R N *ᵥ x) ≤ 1 := (f.normSq_opEta_le hR hχ x).trans hx1
    have h5 := (hscale _ U hU hult _ hlow).trans (mul_le_of_le_one_right hU hy1)
    have h6 := (hscale _ U' hU' hfour _ hlow).trans (mul_le_of_le_one_right hU' hy1)
    rw [form_sub_smul, f.Pultra_split hR, form_add] at h1
    set F₁ := form (Vbulk u R N * Qultra R N * PartP.resolvent R N * Qultra R N * Vbulk u R N) (opEta χ₁ χ₂ R N *ᵥ x) with hF₁
    set F₂ := form (Vbulk u R N * sector4 R N * PartP.resolvent R N * sector4 R N * Vbulk u R N) (opEta χ₁ χ₂ R N *ᵥ x) with hF₂
    have h7 : (R : ℝ) * form (That u R N) v ≤ R - (1.05 * mu * normSq (opY χ₂ R N *ᵥ v) +
        (form (H0 R N) x - u * form (Vbulk u R N) x) - u ^ 2 / 0.05 * (F₁ + F₂)) + u / 2 * opNorm (doubleComm χ₁ χ₂ u R N) +
        C * u * Real.log (1 / u) := by
      refine (mul_le_mul_of_nonneg_left h1 hR0.le).trans (le_of_eq ?_)
      field_simp
    have h8 : u ^ 2 / 0.05 * (F₁ + F₂) ≤ 20 * u ^ 2 * (U + U') := by
      have : u ^ 2 / 0.05 = 20 * u ^ 2 := by norm_num; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (add_le_add h5 h6) (by positivity)
    have h9 : u * form (Vbulk u R N) x + u * (2 * M0 * pairDist R (twoWall R N x)) ≤ u * P := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h3.trans h4) hu.le
    have h10 : normSq (opY χ₂ R N *ᵥ v) = 1 - normSq x := by linarith
    rw [h10] at h7
    linarith
  -- the general case
  by_cases h0 : normSq v = 0
  · have h1 := normSq_eq_zero h0
    subst h1
    have h2 : twoWall R N (opX χ₁ R N *ᵥ 0) = fun i j => (0 : ℂ) * twoWall R N (opX χ₁ R N *ᵥ 0) i j := by
      funext i j
      rw [← twoWall_smul, zero_smul, Matrix.mulVec_zero]
    have h3 : pairDist R (twoWall R N (opX χ₁ R N *ᵥ 0)) = 0 := by rw [h2, pairDist_smul]; simp
    rw [h3, h0]
    simp [form, normSq]
  · have hpos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm h0)
    set a : ℂ := (((Real.sqrt (normSq v))⁻¹ : ℝ) : ℂ) with ha'
    have ha : ‖a‖ ^ 2 = (normSq v)⁻¹ := by
      rw [ha', Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    have h1 := hunit (a • v) (by rw [dotProduct_smul, hv, smul_zero]) (by rw [normSq_smul, ha, inv_mul_cancel₀ h0])
    have h2 : twoWall R N (a • (opX χ₁ R N *ᵥ v)) = fun i j => a * twoWall R N (opX χ₁ R N *ᵥ v) i j :=
      funext fun i => funext fun j => twoWall_smul _ _ i j
    rw [Matrix.mulVec_smul, h2, pairDist_smul, normSq_smul, form_smul, form_smul, ha] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hpos.le
    have h4 : ∀ x : ℝ, normSq v * ((normSq v)⁻¹ * x) = x := fun x => by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    calc _ = normSq v * (1.05 * mu * (1 - (normSq v)⁻¹ * normSq (opX χ₁ R N *ᵥ v)) + (normSq v)⁻¹ * form (H0 R N) (opX χ₁ R N *ᵥ v) +
          2 * M0 * u * ((normSq v)⁻¹ * pairDist R (twoWall R N (opX χ₁ R N *ᵥ v)))) := by
          linear_combination (1.05 * mu) * h4 (normSq (opX χ₁ R N *ᵥ v)) - h4 (form (H0 R N) (opX χ₁ R N *ᵥ v)) -
            2 * M0 * u * h4 (pairDist R (twoWall R N (opX χ₁ R N *ᵥ v)))
      _ ≤ _ := h3
      _ = _ := by linear_combination (-(R : ℝ)) * h4 (form (That u R N) v)

end StripFrame

end IsingParticleCounting
