-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripSimilar

@[expose] public section

/-!
# The transfer matrix in a field is at most a power of the transfer matrix without a field

`T̂_u ≤ c^(1/α) B^(1 - 1/α)` for `α ≥ 1`, where `c` is the largest eigenvalue of `T̂_{α u}`. The proof uses that `x ↦ x^(1/α)` is
operator monotone.
-/

namespace IsingParticleCounting

open Matrix Finset PartP

section Order

set_option linter.unusedSectionVars false

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

theorem posSemidef_of_form {M : Matrix n n ℂ} (hM : M.IsHermitian) (h : ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re) : M.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun v =>
    Complex.nonneg_iff.2 ⟨h v, (hM.im_star_dotProduct_mulVec_self v).symm⟩

theorem IsONB.diagOp_nonneg {ψ : ι → n → ℂ} (h : IsONB ψ) {d : ι → ℝ} (hd : ∀ S, 0 ≤ d S) : 0 ≤ diagOp ψ d := by
  rw [Matrix.nonneg_iff_posSemidef]
  refine posSemidef_of_form (diagOp_isHermitian ψ d) fun v => ?_
  rw [h.form_eq]
  exact sum_nonneg fun S _ => mul_nonneg (hd S) (by positivity)

theorem IsONB.rpow_diagOp {ψ : ι → n → ℂ} (h : IsONB ψ) {d : ι → ℝ} (hd : ∀ S, 0 ≤ d S) (p : ℝ) :
    diagOp ψ d ^ p = diagOp ψ fun S => d S ^ p := by
  classical
  rw [CFC.rpow_eq_cfc_real (h.diagOp_nonneg hd)]
  exact h.cfc_diagOp _ _

/-- Powers with an exponent in `[0, 1]` keep the order of the forms. -/
theorem form_rpow_le {ψ : ι → n → ℂ} (h : IsONB ψ) {φ : κ → n → ℂ} (h' : IsONB φ) {d : ι → ℝ} {d' : κ → ℝ} (hd : ∀ S, 0 ≤ d S)
    (hd' : ∀ S, 0 ≤ d' S) (hle : ∀ v, (star v ⬝ᵥ (diagOp ψ d *ᵥ v)).re ≤ (star v ⬝ᵥ (diagOp φ d' *ᵥ v)).re) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (v : n → ℂ) :
    (star v ⬝ᵥ (diagOp ψ (fun S => d S ^ p) *ᵥ v)).re ≤ (star v ⬝ᵥ (diagOp φ (fun S => d' S ^ p) *ᵥ v)).re := by
  have h1 : diagOp ψ d ≤ diagOp φ d' := by
    rw [Matrix.le_iff]
    refine posSemidef_of_form ((diagOp_isHermitian _ _).sub (diagOp_isHermitian _ _)) fun v => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith [hle v]
  have h2 := CFC.rpow_le_rpow hp h1
  rw [h.rpow_diagOp hd, h'.rpow_diagOp hd', Matrix.le_iff] at h2
  have h3 := h2.re_dotProduct_nonneg v
  rw [Matrix.sub_mulVec, dotProduct_sub, map_sub] at h3
  exact sub_nonneg.1 h3

/-- The unit vectors. -/
theorem isONB_single : IsONB fun a : n => (Pi.single a 1 : n → ℂ) := by
  refine IsONB.of_orth rfl fun a b => ?_
  simp [dotProduct, Pi.single_apply, eq_comm]

theorem diagonal_eq_diagOp (x : n → ℝ) : (Matrix.diagonal fun a => (x a : ℂ)) = diagOp (fun a => Pi.single a 1) x := by
  refine isONB_single.eq_diagOp fun a => ?_
  rw [Matrix.diagonal_mulVec_single]
  funext b
  by_cases h : b = a
  · subst h; simp
  · simp [h]

end Order

namespace PartP

variable {R N : ℕ}

theorem form_mul_mul {S : Op N} (hS : S.IsHermitian) (M : Op N) (v : (Fin N → Bool) → ℂ) : form (S * M * S) v = form M (S *ᵥ v) := by
  unfold form
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, hS.eq, ← Matrix.dotProduct_mulVec]

/-- The largest eigenvalue of an operator with the sorted eigenvalues `t` is the first one. -/
theorem topEig_eq {n : ℕ} {φ : Fin (Fintype.card (Fin n → Bool)) → (Fin n → Bool) → ℂ} (hφ : IsONB φ)
    {t : Fin (Fintype.card (Fin n → Bool)) → ℝ} (ht : Antitone t) : topEig (diagOp φ t) = t ⟨0, Fintype.card_pos⟩ := by
  unfold topEig
  rw [hφ.spectrum_diagOp]
  refine IsGreatest.csSup_eq ⟨⟨_, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ht (Fin.mk_le_of_le_val (Nat.zero_le _))

/-- `E₀(u 1) = -R log` of the largest eigenvalue of `T̂_u`. -/
theorem vacuumShift_univ (u : ℝ) (R N : ℕ) : vacuumShift u R N univ = -R * Real.log (topEig (That u R N)) := by
  unfold vacuumShift That
  rw [fieldFactor_sq]

/-- **The transfer matrix in a field is dominated by a power of `B`**: `T̂_u ≤ c_α^(1/α) B^(1 - 1/α)` for every `α ≥ 1`, where
`c_α = exp (-E₀(α u 1) / R)`. The operator inequality is stated for the quadratic forms. -/
theorem form_That_le (hR : 1 ≤ R) (hN : 1 ≤ N) {α : ℝ} (hα : 1 ≤ α) (u : ℝ) (ψ : (Fin N → Bool) → ℂ) : form (That u R N) ψ ≤
    Real.exp (-vacuumShift (α * u) R N univ / R) ^ (1 / α) * form (cfc (fun x : ℝ => x ^ (1 - 1 / α)) (B R N)) ψ := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hα0 : 0 < α := by linarith
  obtain ⟨f⟩ := exists_stripFrame hR hN
  obtain ⟨φ, t, hφ, hT, ht, htpos, -⟩ := exists_That_basis hR hN (α * u)
  set c := t ⟨0, Fintype.card_pos⟩ with hc
  have hc0 : 0 < c := htpos _
  have hcexp : Real.exp (-vacuumShift (α * u) R N univ / R) = c := by
    rw [vacuumShift_univ, hT, topEig_eq hφ ht, neg_mul, neg_neg, mul_div_cancel_left₀ _ hR0.ne', Real.exp_log hc0]
  set b : EvenSet N → ℝ := fun S => Real.exp (-(∑ m ∈ S.val, f.e m) / R) with hb
  have hb0 : ∀ S, 0 < b S := fun S => Real.exp_pos _
  have hS : (sqrtB R N).IsHermitian := sqrtB_isHermitian hR hN
  have hSeq : sqrtB R N = diagOp f.ψ fun S => b S ^ (1 / 2 : ℝ) := sqrtB_eq f
  -- the comparison for the field `α u`
  have h1 : ∀ w : (Fin N → Bool) → ℂ,
      (star w ⬝ᵥ (diagOp (fun η => Pi.single η 1) (fun η => Real.exp (α * u / R * fieldSum R univ η)) *ᵥ w)).re ≤
        (star w ⬝ᵥ (diagOp f.ψ (fun S => c * (b S)⁻¹) *ᵥ w)).re := by
    intro w
    set v := diagOp f.ψ (fun S => (b S ^ (1 / 2 : ℝ))⁻¹) *ᵥ w with hv
    have hw : sqrtB R N *ᵥ v = w := by
      rw [hv, hSeq, Matrix.mulVec_mulVec, f.onb.diagOp_mul]
      have : (fun S => b S ^ (1 / 2 : ℝ) * (b S ^ (1 / 2 : ℝ))⁻¹) = fun _ => 1 :=
        funext fun S => mul_inv_cancel₀ (Real.rpow_pos_of_pos (hb0 S) _).ne'
      rw [this, f.onb.diagOp_one, Matrix.one_mulVec]
    have h2 : form (That (α * u) R N) v = form (fieldFactor (α * u) R N * fieldFactor (α * u) R N) w := by
      unfold That
      rw [form_mul_mul hS, hw]
    rw [fieldFactor_sq, diagonal_eq_diagOp] at h2
    unfold form at h2
    rw [← h2, hT, hφ.form_eq, f.onb.form_eq]
    have h3 : ∑ i, t i * ‖star (φ i) ⬝ᵥ v‖ ^ 2 ≤ c * ∑ η, ‖v η‖ ^ 2 := by
      rw [hφ.normSq_eq, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht (Fin.mk_le_of_le_val (Nat.zero_le _))) (by positivity)
    refine h3.trans (le_of_eq ?_)
    rw [f.onb.normSq_eq, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [hv, f.onb.coord_diagOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (hb0 S).le]
    norm_num
    ring
  -- the power `1/α`
  have hp : 1 / α ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one hα0]; exact hα⟩
  have h2 := form_rpow_le isONB_single f.onb (fun η => (Real.exp_pos _).le) (fun S => by have := hb0 S; positivity) h1 hp
    (sqrtB R N *ᵥ ψ)
  have h3 : (fun η : Fin N → Bool => Real.exp (α * u / R * fieldSum R univ η) ^ (1 / α)) =
      fun η => Real.exp (u / R * fieldSum R univ η) := by
    funext η
    rw [← Real.exp_mul]
    congr 1
    field_simp
  rw [h3, ← diagonal_eq_diagOp, ← fieldFactor_sq] at h2
  have h4 : form (That u R N) ψ = form (fieldFactor u R N * fieldFactor u R N) (sqrtB R N *ᵥ ψ) := by
    unfold That
    rw [form_mul_mul hS]
  rw [h4, hcexp, f.B_eq, f.onb.cfc_diagOp]
  refine h2.trans (le_of_eq ?_)
  unfold form
  rw [f.onb.form_eq, f.onb.form_eq, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [hSeq, f.onb.coord_diagOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast (b S ^ _),
    ← Real.rpow_mul (hb0 S).le, Real.mul_rpow hc0.le (inv_nonneg.2 (hb0 S).le), Real.inv_rpow (hb0 S).le, Real.rpow_sub (hb0 S)]
  norm_num
  field_simp

end PartP

end IsingParticleCounting
