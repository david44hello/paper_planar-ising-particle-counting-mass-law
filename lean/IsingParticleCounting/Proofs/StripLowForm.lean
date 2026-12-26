-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripFrame

@[expose] public section

/-!
# The operators of the reduction in the basis of the free fermions

`H₀`, the sectors and the energy windows are diagonal in the basis of the free fermions. For the two-fermion part of a vector the norm
and the energy are the norm and the energy of its amplitude in the positions of two walls.
-/

namespace IsingParticleCounting

open Matrix Finset PartP

variable {R N : ℕ}

/-! ## Scaling -/

namespace PartP

theorem normSq_smul (a : ℂ) (v : (Fin N → Bool) → ℂ) : normSq (a • v) = ‖a‖ ^ 2 * normSq v := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_sum]

theorem normSq_nonneg (v : (Fin N → Bool) → ℂ) : 0 ≤ normSq v := sum_nonneg fun _ _ => by positivity

theorem normSq_eq_zero {v : (Fin N → Bool) → ℂ} (h : normSq v = 0) : v = 0 := by
  funext η
  have h1 := (sum_eq_zero_iff_of_nonneg fun η _ => by positivity).1 h η (mem_univ _)
  simpa using h1

theorem form_smul (M : Op N) (a : ℂ) (v : (Fin N → Bool) → ℂ) : form M (a • v) = ‖a‖ ^ 2 * form M v := by
  unfold form
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Complex.star_def, mul_comm _ a,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

theorem form_add (M M' : Op N) (v : (Fin N → Bool) → ℂ) : form (M + M') v = form M v + form M' v := by
  unfold form
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem form_sub_smul (M M' : Op N) (u : ℝ) (v : (Fin N → Bool) → ℂ) : form (M - (u : ℂ) • M') v = form M v - u * form M' v := by
  unfold form
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- `⟨v, Q M Q v⟩ = ⟨v, M v⟩` if `Q` is symmetric and `Q v = v`. -/
theorem form_conj {Q : Op N} (hQ : Q.IsHermitian) (M : Op N) {v : (Fin N → Bool) → ℂ} (hv : Q *ᵥ v = v) :
    form (Q * M * Q) v = form M v := by
  unfold form
  rw [← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hQ.eq, ← Matrix.star_mulVec, hv]

end PartP

/-! ## The diagonal operators -/

namespace StripFrame

variable (f : StripFrame R N)

/-- The energy of a set of modes. -/
noncomputable def energy (S : EvenSet N) : ℝ := ∑ m ∈ S.val, f.e m

theorem e_pos (hR : 1 ≤ R) (m : Fin (N + 1)) : 0 < f.e m := (kappaR_pos hR).trans (f.lt_e m)

theorem energy_pos (hR : 1 ≤ R) {S : EvenSet N} (hS : S.val.card ≠ 0) : 0 < f.energy S :=
  sum_pos (fun m _ => f.e_pos hR m) (card_ne_zero.1 hS)

theorem energy_nonneg (hR : 1 ≤ R) (S : EvenSet N) : 0 ≤ f.energy S := sum_nonneg fun m _ => (f.e_pos hR m).le

theorem H0_eq (hR : 1 ≤ R) : H0 R N = diagOp f.ψ f.energy := by
  unfold H0
  rw [f.B_eq, f.onb.cfc_diagOp]
  congr 1
  funext S
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  rw [Real.log_exp, energy]
  field_simp

theorem cfc_H0 (hR : 1 ≤ R) (g : ℝ → ℝ) : cfc g (H0 R N) = diagOp f.ψ fun S => g (f.energy S) := by
  rw [f.H0_eq hR, f.onb.cfc_diagOp]

theorem sector2_eq : sector2 R N = diagOp f.ψ fun S => if S.val.card = 2 then 1 else 0 := by
  unfold sector2
  rw [f.number_eq, f.onb.cfc_diagOp]
  congr 1
  funext S
  refine if_congr ?_ rfl rfl
  exact_mod_cast Iff.rfl

theorem sector4_eq : sector4 R N = diagOp f.ψ fun S => if 4 ≤ S.val.card then 1 else 0 := by
  unfold sector4
  rw [f.number_eq, f.onb.cfc_diagOp]
  congr 1
  funext S
  refine if_congr ?_ rfl rfl
  exact_mod_cast Iff.rfl

theorem Qmid_eq (hR : 1 ≤ R) : Qmid R N = diagOp f.ψ fun S => (if f.energy S ≤ 1.9 * mu then 1 else 0) * if S.val.card = 2 then 1 else 0 := by
  unfold Qmid
  rw [f.cfc_H0 hR, f.sector2_eq, f.onb.diagOp_mul]

theorem Qultra_eq (hR : 1 ≤ R) :
    Qultra R N = diagOp f.ψ fun S => (if 1.9 * mu < f.energy S then 1 else 0) * if S.val.card = 2 then 1 else 0 := by
  unfold Qultra
  rw [f.cfc_H0 hR, f.sector2_eq, f.onb.diagOp_mul]

theorem Plow_eq (hR : 1 ≤ R) : Plow R N =
    diagOp f.ψ fun S => (if 0 < f.energy S ∧ f.energy S ≤ 1.4 * mu then 1 else 0) * if S.val.card = 2 then 1 else 0 := by
  unfold Plow
  rw [f.cfc_H0 hR, f.sector2_eq, f.onb.diagOp_mul]

theorem opX_eq (hR : 1 ≤ R) (χ : ℝ → ℝ) : opX χ R N = diagOp f.ψ fun S => χ (f.energy S) * if S.val.card = 2 then 1 else 0 := by
  unfold opX
  rw [f.cfc_H0 hR, f.sector2_eq, f.onb.diagOp_mul]

theorem opY_eq (hR : 1 ≤ R) (χ : ℝ → ℝ) : opY χ R N =
    diagOp f.ψ fun S => χ (f.energy S) * (if S.val.card = 2 then 1 else 0) + if 4 ≤ S.val.card then 1 else 0 := by
  unfold opY
  rw [f.cfc_H0 hR, f.sector2_eq, f.sector4_eq, f.onb.diagOp_mul, diagOp_add]

include f in
/-- The resolvent does not mix the sectors. -/
theorem Pultra_split (hR : 1 ≤ R) (V : Op N) : V * Pultra R N * PartP.resolvent R N * Pultra R N * V =
    V * Qultra R N * PartP.resolvent R N * Qultra R N * V + V * sector4 R N * PartP.resolvent R N * sector4 R N * V := by
  have h1 : Pultra R N * PartP.resolvent R N * Pultra R N = Qultra R N * PartP.resolvent R N * Qultra R N + sector4 R N * PartP.resolvent R N * sector4 R N := by
    unfold Pultra PartP.resolvent
    rw [f.cfc_H0 hR, f.Qultra_eq hR, f.sector4_eq, diagOp_add, f.onb.diagOp_mul, f.onb.diagOp_mul, f.onb.diagOp_mul, f.onb.diagOp_mul,
      f.onb.diagOp_mul, f.onb.diagOp_mul, diagOp_add]
    congr 1
    funext S
    by_cases h2 : S.val.card = 2
    · simp [h2]
    · simp [h2]
  calc V * Pultra R N * PartP.resolvent R N * Pultra R N * V = V * (Pultra R N * PartP.resolvent R N * Pultra R N) * V := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-! ## The amplitude of two walls -/

theorem twoModes_injective {p q p' q' : Fin (N + 1)} (h : p < q) (h' : p' < q') (he : twoModes h = twoModes h') : p = p' ∧ q = q' := by
  have h1 : ({p, q} : Finset (Fin (N + 1))) = {p', q'} := congrArg Subtype.val he
  have h2 : p ∈ ({p', q'} : Finset (Fin (N + 1))) := h1 ▸ mem_insert_self _ _
  have h3 : q ∈ ({p', q'} : Finset (Fin (N + 1))) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
  rw [mem_insert, mem_singleton] at h2 h3
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
  · exact absurd h (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (h.trans h') (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- Sums over pairs of modes are sums over the sets with two modes. -/
theorem sum_twoModes (g : EvenSet N → ℝ) :
    ∑ p, ∑ q, (if h : p < q then g (twoModes h) else 0) = ∑ S : EvenSet N, if S.val.card = 2 then g S else 0 := by
  rw [← sum_product', ← sum_filter, ← sum_filter_add_sum_filter_not (univ ×ˢ univ) (fun x : Fin (N + 1) × Fin (N + 1) => x.1 < x.2),
    sum_eq_zero (s := (univ ×ˢ univ).filter fun x : Fin (N + 1) × Fin (N + 1) => ¬x.1 < x.2)
      (fun x hx => dite_eq_right (mem_filter.1 hx).2), add_zero]
  refine sum_bij (fun x hx => twoModes (mem_filter.1 hx).2) (fun x hx => ?_) (fun x hx y hy hxy => ?_) (fun S hS => ?_) (fun x hx => ?_)
  · exact mem_filter.2 ⟨mem_univ _, card_pair (mem_filter.1 hx).2.ne⟩
  · obtain ⟨h1, h2⟩ := twoModes_injective (mem_filter.1 hx).2 (mem_filter.1 hy).2 hxy
    exact Prod.ext h1 h2
  · obtain ⟨a, b, hab, hS'⟩ := card_eq_two.1 (mem_filter.1 hS).2
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, h⟩, Subtype.ext hS'.symm⟩
    · refine ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_univ _⟩, h⟩, Subtype.ext ?_⟩
      rw [hS']
      exact pair_comm _ _
  · exact dite_eq_left (mem_filter.1 hx).2

theorem norm_factor : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * star f.z‖ ^ 2 = 1 / 2 := by
  rw [norm_mul, norm_star, f.norm_z, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- The norm of the amplitude is the norm of the two-fermion part. -/
theorem pairNormSq_twoWall (v : (Fin N → Bool) → ℂ) :
    pairNormSq (twoWall R N v) = ∑ S, if S.val.card = 2 then ‖star (f.ψ S) ⬝ᵥ v‖ ^ 2 else 0 := by
  rw [show twoWall R N v = fun i j => _ from funext fun i => funext fun j => f.twoWall_eq v i j, pairNormSq_smul, f.norm_factor,
    pairNormSq_antisymmCoeff f.w_orth, ← sum_twoModes fun S => ‖star (f.ψ S) ⬝ᵥ v‖ ^ 2, ← mul_assoc]
  norm_num
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p < q <;> simp [h]

/-- The energy of the amplitude is the energy of the two-fermion part. -/
theorem pairForm_twoWall (v : (Fin N → Bool) → ℂ) : pairForm (wallEnergy R N) (twoWall R N v) =
    ∑ S, if S.val.card = 2 then f.energy S * ‖star (f.ψ S) ⬝ᵥ v‖ ^ 2 else 0 := by
  rw [show twoWall R N v = fun i j => _ from funext fun i => funext fun j => f.twoWall_eq v i j, pairForm_smul, f.norm_factor,
    pairForm_antisymmCoeff f.w_orth f.wallEnergy_w, ← sum_twoModes fun S => f.energy S * ‖star (f.ψ S) ⬝ᵥ v‖ ^ 2, ← mul_assoc]
  norm_num
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : p < q
  · simp only [h, ite_true, dite_true, energy, twoModes]
    rw [sum_pair h.ne]
  · simp [h]

include f in
theorem twoWall_antisymm (v : (Fin N → Bool) → ℂ) (i j : Fin (N + 1)) : twoWall R N v j i = -twoWall R N v i j := by
  rw [f.twoWall_eq, f.twoWall_eq, ampl_antisymmCoeff, mul_neg]

end StripFrame

/-- The amplitude is linear. -/
theorem twoWall_add (v v' : (Fin N → Bool) → ℂ) (i j : Fin (N + 1)) :
    twoWall R N (v + v') i j = twoWall R N v i j + twoWall R N v' i j := by
  unfold twoWall
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  rw [← stripIso_eq N (v + v'), ← stripIso_eq N v, ← stripIso_eq N v', Matrix.mulVec_add, Pi.add_apply, mul_add]

theorem twoWall_smul (a : ℂ) (v : (Fin N → Bool) → ℂ) (i j : Fin (N + 1)) : twoWall R N (a • v) i j = a * twoWall R N v i j := by
  unfold twoWall
  rw [mul_left_comm a]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← stripIso_eq N (a • v), ← stripIso_eq N v, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- `ψ ↦` the amplitude of `X ψ`. -/
noncomputable def lowMap (χ : ℝ → ℝ) (R N : ℕ) : ((Fin N → Bool) → ℂ) →ₗ[ℂ] (Fin (N + 1) → Fin (N + 1) → ℂ) where
  toFun v := twoWall R N (opX χ R N *ᵥ v)
  map_add' v v' := by
    funext i j
    rw [Matrix.mulVec_add]
    exact twoWall_add _ _ i j
  map_smul' a v := by
    funext i j
    rw [Matrix.mulVec_smul]
    exact twoWall_smul _ _ i j

end IsingParticleCounting
