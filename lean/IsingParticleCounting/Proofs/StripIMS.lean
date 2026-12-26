-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Rows
public import IsingParticleCounting.Proofs.StripIMSTools

@[expose] public section

/-!
# Localization in the energy for one vector

`Setup`: an orthonormal basis `ψ S` with energies `E S`, the middle energies (at most `1.9 m`) and the ultra energies (above `1.9 m`),
a diagonal field `Vb + Vc`, two cutoffs `χ₁² + χ₂² = 1`, and the bounds for the field that the cited paper prints. `reduction`: the form
of `e^{-E/(2R)} e^{(u/R) V} e^{-E/(2R)}` for ONE vector, with the high part `Y φ` and the low part `X φ` kept.
-/

namespace IsingParticleCounting

open Matrix Finset

namespace IMS

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- `e^{-E/(2R)}`. -/
noncomputable def half (R : ℝ) (E : ι → ℝ) (S : ι) : ℝ := Real.exp (-E S / (2 * R))

/-- The objects and the bounds that enter. -/
structure Setup (ψ : ι → n → ℂ) (E : ι → ℝ) (mid ult : Finset ι) (m R u : ℝ) (Vb Vc : n → ℝ) (vmax c k NC : ℝ) (χ₁ χ₂ : ℝ → ℝ) :
    Prop where
  onb : IsONB ψ
  disj : Disjoint mid ult
  one_le_m : 1 ≤ m
  R_large : 200 * m ≤ R
  u_pos : 0 < u
  E_nonneg : ∀ S, 0 ≤ E S
  mid_le : ∀ S ∈ mid, E S ≤ 1.9 * m
  ult_gt : ∀ S ∈ ult, 1.9 * m < E S
  chi₁_mem : ∀ e, 0 ≤ e → 0 ≤ χ₁ e ∧ χ₁ e ≤ 1
  chi₂_mem : ∀ e, 0 ≤ e → 0 ≤ χ₂ e ∧ χ₂ e ≤ 1
  chi_sq : ∀ e, 0 ≤ e → χ₁ e ^ 2 + χ₂ e ^ 2 = 1
  chi_one : ∀ e, 0 ≤ e → e ≤ 1.2 * m → χ₁ e = 1
  chi_zero : ∀ e, 1.4 * m ≤ e → χ₁ e = 0
  Vb_le : ∀ x, |Vb x| ≤ vmax
  V_le : ∀ x, |Vb x + Vc x| ≤ vmax
  vmax_small : u * vmax ≤ R
  k_nonneg : 0 ≤ k
  k_small : k ≤ 0.005 * m
  c_nonneg : 0 ≤ c
  transfer : ∀ v, ∑ x, Real.exp (u / R * (Vb x + Vc x)) * ‖(diagOp ψ (half R E) *ᵥ v) x‖ ^ 2 ≤
    Real.exp (k / R) * ∑ S, Real.exp (-(19 / 20 * E S / R)) * ‖co ψ S v‖ ^ 2
  bdry : ∀ v, |quad Vc v| ≤ ∑ S, (E S + c) * ‖co ψ S v‖ ^ 2
  bdry_inv : ∀ v, ∑ S, (E S + c)⁻¹ * ‖co ψ S (mulf Vc v)‖ ^ 2 ≤ ∑ S, (E S + c) * ‖co ψ S v‖ ^ 2
  NC_nonneg : 0 ≤ NC
  comm : ∀ v, (∀ S, S ∉ mid → co ψ S v = 0) → quad Vb v - quad Vb (diagOp ψ (fun S => χ₁ (E S)) *ᵥ v) -
    quad Vb (diagOp ψ (fun S => χ₂ (E S)) *ᵥ v) ≤ NC / 2 * mass v

variable {ψ : ι → n → ℂ} {E : ι → ℝ} {mid ult : Finset ι} {m R u : ℝ} {Vb Vc : n → ℝ} {vmax c k NC : ℝ} {χ₁ χ₂ : ℝ → ℝ}

/-- The multiplier of `X = χ₁(H₀) P₂`. -/
def dX (E : ι → ℝ) (mid : Finset ι) (χ₁ : ℝ → ℝ) (S : ι) : ℝ := if S ∈ mid then χ₁ (E S) else 0

/-- The multiplier of `Y = χ₂(H₀) P₂ + P_{≥4}`. -/
def dY (E : ι → ℝ) (mid ult : Finset ι) (χ₂ : ℝ → ℝ) (S : ι) : ℝ := if S ∈ mid then χ₂ (E S) else if S ∈ ult then 1 else 0

/-- `e^{-E/(2R)} (1 - χ₂)` on the middle energies. -/
noncomputable def dZ (R : ℝ) (E : ι → ℝ) (mid : Finset ι) (χ₂ : ℝ → ℝ) (S : ι) : ℝ := if S ∈ mid then half R E S * (1 - χ₂ (E S)) else 0

namespace Setup

variable (H : Setup ψ E mid ult m R u Vb Vc vmax c k NC χ₁ χ₂) {φ : n → ℂ} (hφ : ∀ S, S ∉ mid → S ∉ ult → co ψ S φ = 0)
include H

theorem R_pos : 0 < R := by have := H.one_le_m; have := H.R_large; linarith

theorem half_mem (S : ι) : 0 < half R E S ∧ half R E S ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [H.E_nonneg S]) (by linarith [H.R_pos])

theorem vmax_nonneg [Nonempty n] : 0 ≤ vmax := (abs_nonneg _).trans (H.Vb_le (Classical.arbitrary n))

include hφ in
/-- The localization of the form of any real function. -/
theorem split (f : n → ℝ) : quad f (diagOp ψ (half R E) *ᵥ φ) =
    quad f (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) + quad f (diagOp ψ (fun S => half R E S * dY E mid ult χ₂ S) *ᵥ φ) +
    (quad f (diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ) -
      quad f (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) -
      quad f (diagOp ψ (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) *ᵥ φ)) +
    2 * cross f (diagOp ψ (fun S => if S ∈ ult then half R E S else 0) *ᵥ φ) (diagOp ψ (dZ R E mid χ₂) *ᵥ φ) := by
  have hd : ∀ S, S ∈ mid → S ∉ ult := fun S h1 h2 => (Finset.disjoint_left.1 H.disj) h1 h2
  have e1 : diagOp ψ (half R E) *ᵥ φ = diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ +
      diagOp ψ (fun S => if S ∈ ult then half R E S else 0) *ᵥ φ := by
    rw [← diag_add H.onb]
    refine diag_congr H.onb fun S hS => ?_
    by_cases h1 : S ∈ mid
    · simp [h1, hd S h1]
    · by_cases h2 : S ∈ ult
      · simp [h1, h2]
      · exact absurd (hφ S h1 h2) hS
  have e2 : diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ =
      diagOp ψ (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) *ᵥ φ + diagOp ψ (dZ R E mid χ₂) *ᵥ φ := by
    rw [← diag_add H.onb]
    refine diag_congr H.onb fun S _ => ?_
    by_cases h1 : S ∈ mid
    · simp only [h1, if_true, dZ]; ring
    · simp [h1, dZ]
  have e3 : diagOp ψ (fun S => half R E S * dY E mid ult χ₂ S) *ᵥ φ =
      diagOp ψ (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) *ᵥ φ + diagOp ψ (fun S => if S ∈ ult then half R E S else 0) *ᵥ φ := by
    rw [← diag_add H.onb]
    refine diag_congr H.onb fun S _ => ?_
    by_cases h1 : S ∈ mid
    · simp [h1, hd S h1, dY]
    · by_cases h2 : S ∈ ult <;> simp [h1, h2, dY]
  rw [e1, e3]
  set p := diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ
  set q := diagOp ψ (fun S => if S ∈ ult then half R E S else 0) *ᵥ φ
  set p2 := diagOp ψ (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) *ᵥ φ
  set z := diagOp ψ (dZ R E mid χ₂) *ᵥ φ
  rw [quad_add, quad_add f p2 q, cross_comm f p q, cross_comm f p2 q, e2, cross_add_right]
  ring

include hφ in
/-- `1 = ‖Xφ‖² + ‖Yφ‖²`, and the same with the weight `e^{-E/R}`. -/
theorem mass_split (w : ι → ℝ) : ∑ S, w S * ‖co ψ S φ‖ ^ 2 =
    ∑ S, w S * (dX E mid χ₁ S ^ 2 * ‖co ψ S φ‖ ^ 2) + ∑ S, w S * (dY E mid ult χ₂ S ^ 2 * ‖co ψ S φ‖ ^ 2) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h1 : S ∈ mid
  · have := H.chi_sq (E S) (H.E_nonneg S)
    simp only [dX, dY, h1, if_true]
    calc w S * ‖co ψ S φ‖ ^ 2 = w S * ((χ₁ (E S) ^ 2 + χ₂ (E S) ^ 2) * ‖co ψ S φ‖ ^ 2) := by rw [this, one_mul]
      _ = _ := by ring
  · by_cases h2 : S ∈ ult
    · simp [dX, dY, h1, h2]
    · simp [hφ S h1 h2]

/-- The high part: the transfer bound with the room for the cross terms. -/
theorem high (φ : n → ℂ) : ∑ x, Real.exp (u / R * (Vb x + Vc x)) * ‖(diagOp ψ (fun S => half R E S * dY E mid ult χ₂ S) *ᵥ φ) x‖ ^ 2 ≤
    (1 - 1.05 * m / R) * ∑ S, dY E mid ult χ₂ S ^ 2 * ‖co ψ S φ‖ ^ 2 - 0.1 * ∑ S ∈ ult, (1 - half R E S) * ‖co ψ S φ‖ ^ 2 := by
  have h1 := H.transfer (diagOp ψ (dY E mid ult χ₂) *ᵥ φ)
  rw [diag_diag H.onb] at h1
  refine h1.trans ?_
  have h2 : ∑ S ∈ ult, (1 - half R E S) * ‖co ψ S φ‖ ^ 2 = ∑ S, if S ∈ ult then (1 - half R E S) * ‖co ψ S φ‖ ^ 2 else 0 := by
    rw [sum_ite_mem, univ_inter]
  rw [h2, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [norm_co_diag H.onb, ← mul_assoc]
  have hh := H.half_mem S
  have ha : 0 ≤ ‖co ψ S φ‖ ^ 2 := by positivity
  have key : 1.2 * m ≤ E S → Real.exp (k / R) * Real.exp (-(19 / 20 * E S / R)) ≤ 1 - 1.05 * m / R - 0.1 * (1 - half R E S) :=
    fun h => headroom H.one_le_m H.R_large H.k_nonneg H.k_small h
  by_cases h3 : S ∈ mid
  · have h4 : S ∉ ult := (Finset.disjoint_left.1 H.disj) h3
    simp only [dY, h3, h4, if_true, if_false, mul_zero, sub_zero]
    by_cases h5 : 1.2 * m ≤ E S
    · have h6 := key h5
      have h7 : 0 ≤ χ₂ (E S) ^ 2 * ‖co ψ S φ‖ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h6 h7]
    · have h6 := H.chi_one (E S) (H.E_nonneg S) (not_le.1 h5).le
      have h7 := H.chi_sq (E S) (H.E_nonneg S)
      have h8 : χ₂ (E S) ^ 2 = 0 := by rw [h6] at h7; linarith
      rw [h8]
      simp
  · by_cases h4 : S ∈ ult
    · simp only [dY, h3, h4, if_true, if_false, one_pow, one_mul]
      have h5 := key (by have := H.ult_gt S h4; have := H.one_le_m; linarith)
      nlinarith [mul_le_mul_of_nonneg_right h5 ha]
    · simp [dY, h3, h4]

/-- A cross term, before the bound of the last sum. -/
theorem cross_le (f : n → ℝ) (φ : n → ℂ) (z : n → ℂ) :
    2 * (u / R) * cross f (diagOp ψ (fun S => if S ∈ ult then half R E S else 0) *ᵥ φ) z ≤
      0.05 * ∑ S ∈ ult, (1 - half R E S) * ‖co ψ S φ‖ ^ 2 + u ^ 2 / (0.05 * R) * ∑ S ∈ ult, ker R (E S) * ‖co ψ S (mulf f z)‖ ^ 2 := by
  have h2 : ∀ g : ι → ℝ, ∑ S ∈ ult, g S = ∑ S, if S ∈ ult then g S else 0 := fun g => by rw [sum_ite_mem, univ_inter]
  rw [cross_eq H.onb, h2, h2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  rw [co_diag H.onb]
  by_cases h4 : S ∈ ult
  · simp only [h4, if_true]
    exact young H.R_pos (by have := H.ult_gt S h4; have := H.one_le_m; linarith) _ _
  · simp [h4]

/-- The multiplier `dZ` lives on energies at most `1.4 m`. -/
theorem dZ_facts (S : ι) : dZ R E mid χ₂ S ^ 2 ≤ 1 ∧ (dZ R E mid χ₂ S ≠ 0 → E S ≤ 1.4 * m) := by
  by_cases h1 : S ∈ mid
  · simp only [dZ, h1, if_true]
    have h2 := H.half_mem S
    have h3 := H.chi₂_mem (E S) (H.E_nonneg S)
    refine ⟨?_, fun h => ?_⟩
    · have h4 : 0 ≤ half R E S * (1 - χ₂ (E S)) := mul_nonneg h2.1.le (by linarith)
      have h5 : half R E S * (1 - χ₂ (E S)) ≤ 1 := by nlinarith
      nlinarith
    · by_contra h4
      have h5 := H.chi_zero (E S) (not_le.1 h4).le
      have h6 := H.chi_sq (E S) (H.E_nonneg S)
      rw [h5] at h6
      have h7 : χ₂ (E S) = 1 := by nlinarith
      exact h (by rw [h7]; ring)
  · simp [dZ, h1]

/-- A vector with energies at most `a`: the weighted sum. -/
theorem weighted_le {d : ι → ℝ} {a : ℝ} (hd : ∀ S, d S ^ 2 ≤ 1 ∧ (d S ≠ 0 → E S ≤ a)) (ha : 0 ≤ a) (φ : n → ℂ) :
    ∑ S, (E S + c) * ‖co ψ S (diagOp ψ d *ᵥ φ)‖ ^ 2 ≤ (a + c) * mass φ := by
  rw [mass_eq H.onb, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [norm_co_diag H.onb]
  have hp : 0 ≤ ‖co ψ S φ‖ ^ 2 := by positivity
  have hc := H.c_nonneg
  by_cases h1 : d S = 0
  · rw [h1]
    have : 0 ≤ (a + c) * ‖co ψ S φ‖ ^ 2 := mul_nonneg (by linarith) hp
    simpa using this
  · have h2 := (hd S).2 h1
    have h3 := (hd S).1
    have h4 := H.E_nonneg S
    calc (E S + c) * (d S ^ 2 * ‖co ψ S φ‖ ^ 2) ≤ (a + c) * (1 * ‖co ψ S φ‖ ^ 2) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h3 hp) (by positivity) (by linarith)
      _ = _ := by rw [one_mul]

/-- The last sum for the collar. -/
theorem collar_cross (φ : n → ℂ) : ∑ S ∈ ult, ker R (E S) * ‖co ψ S (mulf Vc (diagOp ψ (dZ R E mid χ₂) *ᵥ φ))‖ ^ 2 ≤
    2 * (1 + c) * ((1.4 * m + c) * mass φ) := by
  have hm := H.one_le_m
  have hc := H.c_nonneg
  have h1 := (H.bdry_inv (diagOp ψ (dZ R E mid χ₂) *ᵥ φ)).trans (H.weighted_le H.dZ_facts (by linarith) φ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (1 + c)))
  rw [mul_sum]
  refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ ult) fun S _ _ => ?_)
  · have h2 : 1 ≤ E S := by have := H.ult_gt S hS; linarith
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((ker_le_inv H.R_pos (by linarith)).trans ?_) (by positivity)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · have := H.E_nonneg S
    positivity

/-- The low part: `e^{-E/(2R)}` is removed. -/
theorem low (φ : n → ℂ) (hφ1 : mass φ ≤ 1) (hv : 0 ≤ vmax) :
    mass (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) + u / R * quad Vb (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) ≤
      mass (diagOp ψ (dX E mid χ₁) *ᵥ φ) - 1 / R * (∑ S, E S * ‖co ψ S (diagOp ψ (dX E mid χ₁) *ᵥ φ)‖ ^ 2) +
        u / R * quad Vb (diagOp ψ (dX E mid χ₁) *ᵥ φ) + (1.4 * m / R) ^ 2 + u / R * (vmax * (3 * (0.7 * m / R))) := by
  have hm := H.one_le_m
  have hR := H.R_pos
  have hRm := H.R_large
  set δ := 0.7 * m / R with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hR]; linarith
  have hX : ∀ S, dX E mid χ₁ S ≠ 0 → E S ≤ 1.4 * m := by
    intro S hS
    by_contra h4
    refine hS ?_
    unfold dX
    rw [H.chi_zero (E S) (not_le.1 h4).le, ite_self]
  have hX1 : ∀ S, dX E mid χ₁ S ^ 2 ≤ 1 := by
    intro S
    unfold dX
    split_ifs
    · have := H.chi₁_mem (E S) (H.E_nonneg S)
      nlinarith
    · simp
  have hmX : mass (diagOp ψ (dX E mid χ₁) *ᵥ φ) ≤ 1 := by
    have := mass_diag_le H.onb hX1 φ
    linarith
  -- the mass
  have h1 : mass (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) ≤
      mass (diagOp ψ (dX E mid χ₁) *ᵥ φ) - 1 / R * (∑ S, E S * ‖co ψ S (diagOp ψ (dX E mid χ₁) *ᵥ φ)‖ ^ 2) + (1.4 * m / R) ^ 2 := by
    have h2 : (1.4 * m / R) ^ 2 * mass (diagOp ψ (dX E mid χ₁) *ᵥ φ) ≤ (1.4 * m / R) ^ 2 := by
      nlinarith [sq_nonneg (1.4 * m / R)]
    refine le_trans ?_ (add_le_add_right h2 _)
    rw [mass_diag H.onb, mass_eq H.onb, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    rw [norm_co_diag H.onb]
    by_cases hS : dX E mid χ₁ S = 0
    · simp [hS]
    · have h3 := hX S hS
      have h4 := H.E_nonneg S
      have h5 : E S / R ≤ 1.4 * m / R := div_le_div_of_nonneg_right h3 hR.le
      have h6 : 1.4 * m / R ≤ 1 := by rw [div_le_one hR]; linarith
      have h7 : 0 ≤ E S / R := by positivity
      have h8 : half R E S ^ 2 = Real.exp (-(E S / R)) := by
        rw [half, ← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
      have h9 : Real.exp (-(E S / R)) ≤ 1 - E S / R + (1.4 * m / R) ^ 2 := by
        have h10 : |-(E S / R)| ≤ 1 := by rw [abs_neg, abs_of_nonneg h7]; linarith
        have h11 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h10)).2
        nlinarith
      have h12 : 0 ≤ dX E mid χ₁ S ^ 2 * ‖co ψ S φ‖ ^ 2 := by positivity
      calc (half R E S * dX E mid χ₁ S) ^ 2 * ‖co ψ S φ‖ ^ 2 = half R E S ^ 2 * (dX E mid χ₁ S ^ 2 * ‖co ψ S φ‖ ^ 2) := by ring
        _ ≤ (1 - E S / R + (1.4 * m / R) ^ 2) * (dX E mid χ₁ S ^ 2 * ‖co ψ S φ‖ ^ 2) := by
            rw [h8]; exact mul_le_mul_of_nonneg_right h9 h12
        _ = _ := by ring
  -- the field
  have h2 : quad Vb (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) ≤ quad Vb (diagOp ψ (dX E mid χ₁) *ᵥ φ) + vmax * (3 * δ) := by
    have e1 : diagOp ψ (dX E mid χ₁) *ᵥ φ = diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ +
        diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ := by
      rw [← diag_add H.onb]
      exact diag_congr H.onb fun S _ => by ring
    have h3 : mass (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ) ≤ δ ^ 2 := by
      have h4 : ∀ S, ((1 - half R E S) * dX E mid χ₁ S) ^ 2 ≤ δ ^ 2 := by
        intro S
        by_cases hS : dX E mid χ₁ S = 0
        · rw [hS, mul_zero, zero_pow two_ne_zero]; exact sq_nonneg δ
        · have h5 := H.half_mem S
          have h6 : 1 - half R E S ≤ δ := by
            have h7 := Real.add_one_le_exp (-E S / (2 * R))
            have h8 : E S / (2 * R) ≤ δ := by
              rw [hδ, div_le_div_iff₀ (by positivity) hR]
              nlinarith [hX S hS]
            have h9 : -E S / (2 * R) = -(E S / (2 * R)) := neg_div _ _
            unfold half
            linarith
          rw [mul_pow]
          have h10 : (1 - half R E S) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by linarith) h6 2
          exact (mul_le_mul h10 (hX1 S) (sq_nonneg _) (sq_nonneg _)).trans (mul_one _).le
      have := mass_diag_le H.onb h4 φ
      nlinarith [sq_nonneg δ]
    have h4 : mass (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) ≤ 1 := by
      have h5 : ∀ S, (half R E S * dX E mid χ₁ S) ^ 2 ≤ 1 := by
        intro S
        have h6 := H.half_mem S
        rw [mul_pow]
        exact mul_le_one₀ (by nlinarith) (by positivity) (hX1 S)
      have := mass_diag_le H.onb h5 φ
      linarith
    rw [e1, quad_add]
    have h5 := (abs_le.1 (quad_abs_le H.Vb_le (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ))).1
    have h6 := two_cross_abs_le H.Vb_le hδ0 (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ)
      (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ)
    have h7 := neg_abs_le (cross Vb (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ)
      (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ))
    have h8 : vmax * mass (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ) ≤ vmax * δ :=
      mul_le_mul_of_nonneg_left (h3.trans (by nlinarith)) hv
    have h9 : vmax * (δ * mass (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) +
        δ⁻¹ * mass (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ)) ≤ vmax * (2 * δ) := by
      refine mul_le_mul_of_nonneg_left ?_ hv
      have h10 : δ⁻¹ * mass (diagOp ψ (fun S => (1 - half R E S) * dX E mid χ₁ S) *ᵥ φ) ≤ δ := by
        calc _ ≤ δ⁻¹ * δ ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = δ := by field_simp
      nlinarith
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg H.u_pos.le hR.le)
  linarith

end Setup

/-- The explicit error, times `R`. -/
noncomputable def err (m R u vmax c : ℝ) : ℝ :=
  u ^ 2 * vmax ^ 2 / R + (1.4 * m) ^ 2 / R + u * vmax * (3 * (0.7 * m)) / R + u * (4 * (1.9 * m + c)) +
    u ^ 2 / 0.05 * (2 * (1 + c) * (1.4 * m + c))

/-- The sum of all the pieces. -/
theorem arith {T m R u vmax c NC b0 b1 b2 b3 c0 c1 c2 c3 x1 x2 m1 m2 n1 n2 g0 kb kc en bx T2 : ℝ} (hR : 0 < R) (hu : 0 < u)
    (h0 : T ≤ m1 + m2 + u / R * (b1 + b3 + (b0 - b1 - b2) + 2 * x1 + (c1 + c3 + (c0 - c1 - c2) + 2 * x2)) +
      (u * vmax / R) ^ 2 * (m1 + m2))
    (hm0 : m1 + m2 ≤ 1) (hm1 : n1 + n2 = 1) (hhigh : m2 + u / R * (b3 + c3) ≤ (1 - 1.05 * m / R) * n2 - 0.1 * g0)
    (hlow : m1 + u / R * b1 ≤ n1 - 1 / R * en + u / R * bx + (1.4 * m / R) ^ 2 + u / R * (vmax * (3 * (0.7 * m / R))))
    (hcb : 2 * (u / R) * x1 ≤ 0.05 * g0 + u ^ 2 / (0.05 * R) * kb) (hcc : 2 * (u / R) * x2 ≤ 0.05 * g0 + u ^ 2 / (0.05 * R) * kc)
    (hcol : kc ≤ T2) (hT2 : T2 = 2 * (1 + c) * (1.4 * m + c)) (hcomm : b0 - b1 - b2 ≤ NC / 2)
    (hb1 : |c0| ≤ 1.9 * m + c) (hb3 : |c2| ≤ 1.9 * m + c) (hc0 : 0 ≤ 1.9 * m + c) :
    T ≤ 1 - 1 / R * (1.05 * m * n2 + (en - u * bx) - u ^ 2 / 0.05 * kb) + u / (2 * R) * NC + 1 / R * err m R u vmax c := by
  have huR : 0 < u / R := div_pos hu hR
  have f1 : (u * vmax / R) ^ 2 * (m1 + m2) ≤ (u * vmax / R) ^ 2 := by nlinarith [sq_nonneg (u * vmax / R)]
  have f2 := mul_le_mul_of_nonneg_left hcomm huR.le
  have f3 : u / R * (c0 - c2) ≤ u / R * (4 * (1.9 * m + c)) := by
    refine mul_le_mul_of_nonneg_left ?_ huR.le
    have := (abs_le.1 hb1).2
    have := (abs_le.1 hb3).1
    linarith
  have f4 : u ^ 2 / (0.05 * R) * kc ≤ u ^ 2 / (0.05 * R) * T2 := mul_le_mul_of_nonneg_left hcol (by positivity)
  have f5 : 1 / R * err m R u vmax c = (u * vmax / R) ^ 2 + (1.4 * m / R) ^ 2 + u / R * (vmax * (3 * (0.7 * m / R))) +
      u / R * (4 * (1.9 * m + c)) + u ^ 2 / (0.05 * R) * T2 := by
    rw [hT2]
    unfold err
    field_simp
  have f6 : u / (2 * R) * NC = u / R * (NC / 2) := by field_simp
  have f7 : 1 / R * (1.05 * m * n2 + (en - u * bx) - u ^ 2 / 0.05 * kb) =
      1.05 * m / R * n2 + 1 / R * en - u / R * bx - u ^ 2 / (0.05 * R) * kb := by field_simp; ring
  rw [f5, f6, f7]
  linarith

namespace Setup

variable (H : Setup ψ E mid ult m R u Vb Vc vmax c k NC χ₁ χ₂) {φ : n → ℂ} (hφ : ∀ S, S ∉ mid → S ∉ ult → co ψ S φ = 0)

include H hφ in
/-- **The reduction for one vector.** -/
theorem reduction [Nonempty n] (hφ1 : mass φ = 1) :
    ∑ x, Real.exp (u / R * (Vb x + Vc x)) * ‖(diagOp ψ (half R E) *ᵥ φ) x‖ ^ 2 ≤
      1 - 1 / R * (1.05 * m * mass (diagOp ψ (dY E mid ult χ₂) *ᵥ φ) +
          (∑ S, E S * ‖co ψ S (diagOp ψ (dX E mid χ₁) *ᵥ φ)‖ ^ 2 - u * quad Vb (diagOp ψ (dX E mid χ₁) *ᵥ φ)) -
          u ^ 2 / 0.05 * ∑ S ∈ ult, ker R (E S) * ‖co ψ S (mulf Vb (diagOp ψ (dZ R E mid χ₂) *ᵥ φ))‖ ^ 2) +
        u / (2 * R) * NC + 1 / R * err m R u vmax c := by
  have hm := H.one_le_m
  have hR := H.R_pos
  have hu := H.u_pos
  have hv := H.vmax_nonneg
  have huR : 0 < u / R := div_pos hu hR
  have hc := H.c_nonneg
  -- the exponential and its linear part
  have hsmall : ∀ x, |u / R * (Vb x + Vc x)| ≤ u * vmax / R := by
    intro x
    rw [abs_mul, abs_of_pos huR, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (H.V_le x) hu.le) hR.le
  have hle1 : u * vmax / R ≤ 1 := by rw [div_le_one hR]; exact H.vmax_small
  have hup : ∀ v, ∑ x, Real.exp (u / R * (Vb x + Vc x)) * ‖v x‖ ^ 2 ≤
      mass v + u / R * (quad Vb v + quad Vc v) + (u * vmax / R) ^ 2 * mass v := by
    intro v
    rw [mass, quad, quad, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ((hsmall x).trans hle1))).2
    have h2 : (u / R * (Vb x + Vc x)) ^ 2 ≤ (u * vmax / R) ^ 2 := sq_le_sq' (by linarith [(abs_le.1 (hsmall x)).1]) (abs_le.1 (hsmall x)).2
    have h3 : 0 ≤ ‖v x‖ ^ 2 := by positivity
    have h4 : Real.exp (u / R * (Vb x + Vc x)) ≤ 1 + u / R * (Vb x + Vc x) + (u * vmax / R) ^ 2 := by linarith
    calc _ ≤ (1 + u / R * (Vb x + Vc x) + (u * vmax / R) ^ 2) * ‖v x‖ ^ 2 := mul_le_mul_of_nonneg_right h4 h3
      _ = _ := by ring
  have hdown : ∀ v, mass v + u / R * (quad Vb v + quad Vc v) ≤ ∑ x, Real.exp (u / R * (Vb x + Vc x)) * ‖v x‖ ^ 2 := by
    intro v
    rw [mass, quad, quad, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h1 := Real.add_one_le_exp (u / R * (Vb x + Vc x))
    calc _ = (u / R * (Vb x + Vc x) + 1) * ‖v x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  -- the pieces
  have hhalf : ∀ d : ι → ℝ, (∀ S, d S ^ 2 ≤ 1) → mass (diagOp ψ d *ᵥ φ) ≤ 1 := fun d hd => by
    have := mass_diag_le H.onb hd φ
    linarith
  have h0 := hup (diagOp ψ (half R E) *ᵥ φ)
  have hm0 : mass (diagOp ψ (half R E) *ᵥ φ) ≤ 1 := hhalf _ fun S => by have := H.half_mem S; nlinarith
  have hms : mass (diagOp ψ (half R E) *ᵥ φ) = mass (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) +
      mass (diagOp ψ (fun S => half R E S * dY E mid ult χ₂ S) *ᵥ φ) := by
    rw [mass_diag H.onb, mass_diag H.onb, mass_diag H.onb, H.mass_split hφ]
    simp only [mul_pow, mul_assoc]
  have hm1 : mass (diagOp ψ (dX E mid χ₁) *ᵥ φ) + mass (diagOp ψ (dY E mid ult χ₂) *ᵥ φ) = 1 := by
    have := H.mass_split hφ fun _ => 1
    simp only [one_mul] at this
    rw [mass_diag H.onb, mass_diag H.onb, ← this, ← mass_eq H.onb, hφ1]
  have hsb := H.split hφ Vb
  have hsc := H.split hφ Vc
  have hhigh := (hdown (diagOp ψ (fun S => half R E S * dY E mid ult χ₂ S) *ᵥ φ)).trans (H.high φ)
  rw [← mass_diag H.onb] at hhigh
  have hlow := H.low φ hφ1.le hv
  have hcb := H.cross_le Vb φ (diagOp ψ (dZ R E mid χ₂) *ᵥ φ)
  have hcc := H.cross_le Vc φ (diagOp ψ (dZ R E mid χ₂) *ᵥ φ)
  have hcol := H.collar_cross φ
  rw [hφ1, mul_one] at hcol
  -- the double commutator
  have hmidsq : ∀ S, (if S ∈ mid then half R E S else 0) ^ 2 ≤ 1 := by
    intro S
    split_ifs
    · have := H.half_mem S; nlinarith
    · simp
  have hcomm : quad Vb (diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ) -
      quad Vb (diagOp ψ (fun S => half R E S * dX E mid χ₁ S) *ᵥ φ) -
      quad Vb (diagOp ψ (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) *ᵥ φ) ≤ NC / 2 := by
    have h1 := H.comm (diagOp ψ (fun S => if S ∈ mid then half R E S else 0) *ᵥ φ) fun S hS => by rw [co_diag H.onb]; simp [hS]
    rw [diag_diag H.onb, diag_diag H.onb] at h1
    have e1 : (fun S => χ₁ (E S) * if S ∈ mid then half R E S else 0) = fun S => half R E S * dX E mid χ₁ S := by
      funext S; by_cases hS : S ∈ mid <;> simp [dX, hS, mul_comm]
    have e2 : (fun S => χ₂ (E S) * if S ∈ mid then half R E S else 0) = fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0 := by
      funext S; by_cases hS : S ∈ mid <;> simp [hS, mul_comm]
    rw [e1, e2] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left (hhalf _ hmidsq) (div_nonneg H.NC_nonneg zero_le_two)
    linarith
  -- the collar on the middle energies
  have hbd : ∀ d : ι → ℝ, (∀ S, d S ^ 2 ≤ 1 ∧ (d S ≠ 0 → E S ≤ 1.9 * m)) → |quad Vc (diagOp ψ d *ᵥ φ)| ≤ 1.9 * m + c := fun d hd => by
    have := (H.bdry (diagOp ψ d *ᵥ φ)).trans (H.weighted_le hd (by linarith) φ)
    rwa [hφ1, mul_one] at this
  have hb1 := hbd (fun S => if S ∈ mid then half R E S else 0) fun S => ⟨hmidsq S, fun h => by
    by_cases hS : S ∈ mid
    · exact H.mid_le S hS
    · exact absurd (by simp [hS]) h⟩
  have hb2 := hbd (fun S => half R E S * dX E mid χ₁ S) fun S => by
    by_cases hS : S ∈ mid
    · refine ⟨?_, fun _ => H.mid_le S hS⟩
      have h1 := H.half_mem S
      have h2 := H.chi₁_mem (E S) (H.E_nonneg S)
      simp only [dX, hS, if_true, mul_pow]
      exact mul_le_one₀ (by nlinarith) (by positivity) (by nlinarith)
    · simp [dX, hS]
  have hb3 := hbd (fun S => if S ∈ mid then half R E S * χ₂ (E S) else 0) fun S => by
    by_cases hS : S ∈ mid
    · refine ⟨?_, fun _ => H.mid_le S hS⟩
      have h1 := H.half_mem S
      have h2 := H.chi₂_mem (E S) (H.E_nonneg S)
      simp only [hS, if_true, mul_pow]
      exact mul_le_one₀ (by nlinarith) (by positivity) (by nlinarith)
    · simp [hS]
  rw [hsb, hsc, hms] at h0
  exact arith hR hu h0 (hms ▸ hm0) hm1 hhigh hlow hcb hcc hcol rfl hcomm hb1 hb3 (by linarith)

end Setup

end IMS

end IsingParticleCounting
