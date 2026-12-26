-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripIMS
public import IsingParticleCounting.Proofs.StripLowForm
public import IsingParticleCounting.Proofs.StripSimilar

@[expose] public section

/-!
# The reduction to two fermions for one vector, at one scale

`IMS.Setup.reduction` for the strip: the basis of the free fermions, the field `V_bulk + V_bdry`, and the cutoffs `χ₁, χ₂`.
-/

namespace IsingParticleCounting

open Matrix Finset PartP IMS

variable {R N : ℕ}

theorem mulVec_diagonal_eq (d : (Fin N → Bool) → ℝ) (v : (Fin N → Bool) → ℂ) :
    (Matrix.diagonal fun η => (d η : ℂ)) *ᵥ v = mulf d v := by
  funext η
  rw [Matrix.mulVec_diagonal, mulf]

theorem form_diagonal (d : (Fin N → Bool) → ℝ) (v : (Fin N → Bool) → ℂ) :
    form (Matrix.diagonal fun η => (d η : ℂ)) v = quad d v := by
  rw [form, mulVec_diagonal_eq, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [mulf, Pi.star_apply, mul_left_comm, Complex.re_ofReal_mul, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem form_conj' {Q : Op N} (hQ : Q.IsHermitian) (M : Op N) (v : (Fin N → Bool) → ℂ) : form (Q * M * Q) v = form M (Q *ᵥ v) := by
  unfold form
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, hQ.eq]

theorem abs_form_le (M : Op N) (v : (Fin N → Bool) → ℂ) : |form M v| ≤ opNorm M * mass v := by
  set x : EuclideanSpace ℂ (Fin N → Bool) := WithLp.toLp 2 v with hx
  have h1 : (star v ⬝ᵥ (M *ᵥ v)) = inner ℂ x (Matrix.toEuclideanCLM (𝕜 := ℂ) M x) := by
    rw [hx, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have h2 : mass v = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [form, h1, h2, opNorm]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M x‖ ≤ ‖x‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

theorem opNorm_nonneg (M : Op N) : 0 ≤ opNorm M := norm_nonneg _

theorem fieldSum_split (I : Finset (Fin N)) (η : Fin N → Bool) : fieldSum R univ η = fieldSum R I η + fieldSum R Iᶜ η := by
  unfold fieldSum
  rw [← mul_add, sum_add_sum_compl]

namespace StripFrame

variable (f : StripFrame R N)

theorem form_diagOp (d : EvenSet N → ℝ) (v : (Fin N → Bool) → ℂ) : form (diagOp f.ψ d) v = ∑ S, d S * ‖co f.ψ S v‖ ^ 2 :=
  f.onb.form_eq d v

theorem sqrtB_half (hR : 1 ≤ R) : sqrtB R N = diagOp f.ψ (half R f.energy) := by
  rw [sqrtB_eq f]
  congr 1
  funext S
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  rw [← Real.exp_mul, half, energy]
  congr 1
  field_simp

theorem form_That (hR : 1 ≤ R) (u : ℝ) (v : (Fin N → Bool) → ℂ) : form (That u R N) v =
    ∑ η, Real.exp (u / R * fieldSum R univ η) * ‖(diagOp f.ψ (half R f.energy) *ᵥ v) η‖ ^ 2 := by
  unfold That
  rw [fieldFactor_sq, f.sqrtB_half hR, form_conj' (diagOp_isHermitian _ _), form_diagonal]
  rfl

theorem form_B_rpow (hR : 1 ≤ R) (v : (Fin N → Bool) → ℂ) : form (cfc (fun x : ℝ => x ^ (1 - 1 / 20 : ℝ)) (B R N)) v =
    ∑ S, Real.exp (-(19 / 20 * f.energy S / R)) * ‖co f.ψ S v‖ ^ 2 := by
  rw [f.B_eq, f.onb.cfc_diagOp, f.form_diagOp]
  refine sum_congr rfl fun S _ => ?_
  rw [← Real.exp_mul, energy]
  congr 2
  ring

/-- The middle energies: two fermions with an energy at most `1.9 μ`. -/
noncomputable def midSet : Finset (EvenSet N) := univ.filter fun S => S.val.card = 2 ∧ f.energy S ≤ 1.9 * mu

/-- The ultra energies: two fermions with an energy above `1.9 μ`, and all sectors with at least four fermions. -/
noncomputable def ultSet : Finset (EvenSet N) := univ.filter fun S => (S.val.card = 2 ∧ 1.9 * mu < f.energy S) ∨ 4 ≤ S.val.card

theorem mem_midSet {S : EvenSet N} : S ∈ f.midSet ↔ S.val.card = 2 ∧ f.energy S ≤ 1.9 * mu := by simp [midSet]

theorem mem_ultSet {S : EvenSet N} : S ∈ f.ultSet ↔ (S.val.card = 2 ∧ 1.9 * mu < f.energy S) ∨ 4 ≤ S.val.card := by simp [ultSet]

theorem card_cases (S : EvenSet N) : S = noMode N ∨ S.val.card = 2 ∨ 4 ≤ S.val.card := by
  obtain ⟨j, hj⟩ := S.property
  rcases Nat.lt_or_ge S.val.card 4 with h | h
  · by_cases h0 : S.val.card = 0
    · exact Or.inl (Subtype.ext (card_eq_zero.1 h0))
    · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr h)

theorem energy_four (hκ : 3.9 ≤ kappaR R) {S : EvenSet N} (hS : 4 ≤ S.val.card) : 1.9 * mu < f.energy S := by
  have h1 : (S.val.card : ℝ) * 3.9 ≤ f.energy S := by
    rw [energy, ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun m _ => hκ.trans (f.lt_e m).le
  have h2 : (4 : ℝ) ≤ S.val.card := by exact_mod_cast hS
  unfold mu kappa
  linarith

/-- The double commutator as a localization error. -/
theorem form_doubleComm (hR : 1 ≤ R) {χ₁ χ₂ : ℝ → ℝ} (hχ : IsCutoffPair χ₁ χ₂) (u : ℝ) {v : (Fin N → Bool) → ℂ}
    (hv : ∀ S, S ∉ f.midSet → co f.ψ S v = 0) : form (doubleComm χ₁ χ₂ u R N) v =
      2 * (quad (fieldSum R (bulk u R N)) v - quad (fieldSum R (bulk u R N)) (diagOp f.ψ (fun S => χ₁ (f.energy S)) *ᵥ v) -
        quad (fieldSum R (bulk u R N)) (diagOp f.ψ (fun S => χ₂ (f.energy S)) *ᵥ v)) := by
  have hQ : ∀ d : EvenSet N → ℝ, Qmid R N *ᵥ (diagOp f.ψ d *ᵥ v) = diagOp f.ψ d *ᵥ v := by
    intro d
    rw [f.Qmid_eq hR, diag_diag f.onb]
    refine diag_congr f.onb fun S hS => ?_
    have h1 := f.mem_midSet.1 (by_contra fun h => hS (hv S h))
    rw [ite_eq_left h1.1, ite_eq_left h1.2]
    ring
  have hQ1 : Qmid R N *ᵥ v = v := by
    have h1 := hQ fun _ => 1
    rwa [f.onb.diagOp_one, Matrix.one_mulVec] at h1
  have hQh : (Qmid R N).IsHermitian := by rw [f.Qmid_eq hR]; exact diagOp_isHermitian _ _
  have hone : diagOp f.ψ (fun S => χ₁ (f.energy S)) * diagOp f.ψ (fun S => χ₁ (f.energy S)) +
      diagOp f.ψ (fun S => χ₂ (f.energy S)) * diagOp f.ψ (fun S => χ₂ (f.energy S)) = 1 := by
    rw [f.onb.diagOp_mul, f.onb.diagOp_mul, diagOp_add, ← f.onb.diagOp_one]
    congr 1
    funext S
    have := hχ.sq_add_sq (f.energy S) (f.energy_nonneg hR S)
    linarith
  unfold doubleComm
  rw [f.cfc_H0 hR, f.cfc_H0 hR]
  set D₁ := diagOp f.ψ (fun S => χ₁ (f.energy S)) with hD₁
  set D₂ := diagOp f.ψ (fun S => χ₂ (f.energy S)) with hD₂
  have hH₁ : D₁.IsHermitian := diagOp_isHermitian _ _
  have hH₂ : D₂.IsHermitian := diagOp_isHermitian _ _
  set M : Op N := Qmid R N * Vbulk u R N * Qmid R N with hM
  have hid : PartP.comm D₁ (PartP.comm D₁ M) + PartP.comm D₂ (PartP.comm D₂ M) =
      M + M + (((-2 : ℝ) : ℂ) • (D₁ * M * D₁) + ((-2 : ℝ) : ℂ) • (D₂ * M * D₂)) := by
    have h1 : PartP.comm D₁ (PartP.comm D₁ M) + PartP.comm D₂ (PartP.comm D₂ M) =
        (D₁ * D₁ + D₂ * D₂) * M + M * (D₁ * D₁ + D₂ * D₂) + (((-2 : ℝ) : ℂ) • (D₁ * M * D₁) + ((-2 : ℝ) : ℂ) • (D₂ * M * D₂)) := by
      have h2 : ∀ X : Op N, ((-2 : ℝ) : ℂ) • X = -X - X := fun X => by
        rw [show ((-2 : ℝ) : ℂ) = -1 + -1 by push_cast; ring, add_smul, neg_one_smul, sub_eq_add_neg]
      rw [h2, h2]
      unfold PartP.comm
      noncomm_ring
    rw [h1, hone, Matrix.one_mul, Matrix.mul_one]
  have hsm : ∀ (r : ℝ) (X : Op N), form ((r : ℂ) • X) v = r * form X v := by
    intro r X
    unfold form
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hq : ∀ w : (Fin N → Bool) → ℂ, Qmid R N *ᵥ w = w → form M w = quad (fieldSum R (bulk u R N)) w := by
    intro w hw
    rw [hM, form_conj' hQh, hw]
    exact form_diagonal _ _
  rw [hid, form_add, form_add, form_add, hsm, hsm, form_conj' hH₁, form_conj' hH₂, hq _ hQ1, hq _ (hQ _), hq _ (hQ _)]
  ring

include f in
/-- **The reduction for one vector at one scale.** -/
theorem twoSector_step (hR : 1 ≤ R) {χ₁ χ₂ : ℝ → ℝ} (hχ : IsCutoffPair χ₁ χ₂) {u vmax c k : ℝ} (hu : 0 < u) (hRm : 200 * mu ≤ R)
    (hκ : 3.9 ≤ kappaR R) (hvb : ∀ η, |fieldSum R (bulk u R N) η| ≤ vmax) (hv : ∀ η : Fin N → Bool, |fieldSum R univ η| ≤ vmax)
    (hvm : u * vmax ≤ R) (hk0 : 0 ≤ k) (hk1 : k ≤ 0.005 * mu) (hc : 0 < c)
    (htr : ∀ v, form (That u R N) v ≤ Real.exp (k / R) * form (cfc (fun x : ℝ => x ^ (1 - 1 / 20 : ℝ)) (B R N)) v)
    (h1 : ∀ v, |form (fieldOp R N (bulk u R N)ᶜ) v| ≤ form (H0 R N + (c : ℂ) • 1) v)
    (h2 : ∀ v, form (fieldOp R N (bulk u R N)ᶜ * (H0 R N + (c : ℂ) • 1)⁻¹ * fieldOp R N (bulk u R N)ᶜ) v ≤ form (H0 R N + (c : ℂ) • 1) v)
    {φ : (Fin N → Bool) → ℂ} (h0 : star (vacuum R N) ⬝ᵥ φ = 0) (hφ : normSq φ = 1) :
    form (That u R N) φ ≤ 1 - 1 / R * (1.05 * mu * normSq (opY χ₂ R N *ᵥ φ) + form (H0 R N - (u : ℂ) • Vbulk u R N) (opX χ₁ R N *ᵥ φ) -
        u ^ 2 / 0.05 * form (Vbulk u R N * Pultra R N * PartP.resolvent R N * Pultra R N * Vbulk u R N) (opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ φ))) +
      u / (2 * R) * opNorm (doubleComm χ₁ χ₂ u R N) + 1 / R * err mu R u vmax c := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hE := f.energy_nonneg hR
  -- the weight of the collar bounds
  have hW : H0 R N + (c : ℂ) • 1 = diagOp f.ψ fun S => f.energy S + c := by
    rw [f.H0_eq hR, ← f.onb.diagOp_one, diagOp_smul, diagOp_add]
    simp only [mul_one]
  have hWi : (H0 R N + (c : ℂ) • 1)⁻¹ = diagOp f.ψ fun S => (f.energy S + c)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hW, f.onb.diagOp_mul, ← f.onb.diagOp_one]
    congr 1
    funext S
    exact mul_inv_cancel₀ (by linarith [hE S])
  have hsand : ∀ (V : (Fin N → Bool) → ℝ) (d : EvenSet N → ℝ) (v : (Fin N → Bool) → ℂ),
      form ((Matrix.diagonal fun η => (V η : ℂ)) * diagOp f.ψ d * Matrix.diagonal fun η => (V η : ℂ)) v =
        ∑ S, d S * ‖co f.ψ S (mulf V v)‖ ^ 2 := by
    intro V d v
    rw [form_conj' (diagonal_isHermitian_ofReal _), mulVec_diagonal_eq, f.form_diagOp]
  have H : Setup f.ψ f.energy f.midSet f.ultSet mu R u (fieldSum R (bulk u R N)) (fieldSum R (bulk u R N)ᶜ) vmax c k
      (opNorm (doubleComm χ₁ χ₂ u R N)) χ₁ χ₂ :=
    { onb := f.onb
      disj := by
        rw [Finset.disjoint_left]
        intro S hS hS'
        have a1 := f.mem_midSet.1 hS
        rcases f.mem_ultSet.1 hS' with a2 | a2
        · exact absurd a1.2 (not_le.2 a2.2)
        · omega
      one_le_m := by unfold mu kappa; norm_num
      R_large := hRm
      u_pos := hu
      E_nonneg := hE
      mid_le := fun S hS => (f.mem_midSet.1 hS).2
      ult_gt := fun S hS => (f.mem_ultSet.1 hS).elim (fun a => a.2) (f.energy_four hκ)
      chi₁_mem := hχ.mem₁
      chi₂_mem := hχ.mem₂
      chi_sq := hχ.sq_add_sq
      chi_one := hχ.eq_one
      chi_zero := hχ.eq_zero
      Vb_le := hvb
      V_le := fun η => by rw [← fieldSum_split]; exact hv η
      vmax_small := hvm
      k_nonneg := hk0
      k_small := hk1
      c_nonneg := hc.le
      transfer := fun v => by
        have := htr v
        rw [f.form_That hR, f.form_B_rpow hR] at this
        simpa only [fieldSum_split (R := R) (bulk u R N)] using this
      bdry := fun v => by
        have := h1 v
        rw [hW, f.form_diagOp] at this
        rwa [show form (fieldOp R N (bulk u R N)ᶜ) v = quad (fieldSum R (bulk u R N)ᶜ) v from form_diagonal _ _] at this
      bdry_inv := fun v => by
        have := h2 v
        rw [hWi, hW, f.form_diagOp] at this
        rwa [show form (fieldOp R N (bulk u R N)ᶜ * diagOp f.ψ (fun S => (f.energy S + c)⁻¹) * fieldOp R N (bulk u R N)ᶜ) v = _ from
          hsand _ _ _] at this
      NC_nonneg := opNorm_nonneg _
      comm := fun v hv => by
        have a1 := f.form_doubleComm hR hχ u hv
        have a2 := (le_abs_self _).trans (abs_form_le (doubleComm χ₁ χ₂ u R N) v)
        rw [a1] at a2
        linarith }
  have hsupp : ∀ S, S ∉ f.midSet → S ∉ f.ultSet → co f.ψ S φ = 0 := by
    intro S a1 a2
    rcases card_cases S with a3 | a3 | a3
    · rw [a3]
      rw [f.vacuum_eq, star_smul, smul_dotProduct, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with a4 | a4
      · rw [star_eq_zero] at a4
        have := f.norm_z
        rw [a4, norm_zero] at this
        exact absurd this zero_ne_one
      · exact a4
    · refine absurd ?_ a1
      refine f.mem_midSet.2 ⟨a3, ?_⟩
      by_contra a4
      exact a2 (f.mem_ultSet.2 (Or.inl ⟨a3, not_le.1 a4⟩))
    · exact absurd (f.mem_ultSet.2 (Or.inr a3)) a2
  have key := H.reduction hsupp hφ
  -- the operators of the statement
  have eX : opX χ₁ R N *ᵥ φ = diagOp f.ψ (dX f.energy f.midSet χ₁) *ᵥ φ := by
    rw [f.opX_eq hR]
    refine diag_congr f.onb fun S _ => ?_
    by_cases a1 : S ∈ f.midSet
    · simp [dX, a1, (f.mem_midSet.1 a1).1]
    · simp only [dX, a1, if_false]
      by_cases a2 : S.val.card = 2
      · have a3 : 1.9 * mu < f.energy S := by
          by_contra a4
          exact a1 (f.mem_midSet.2 ⟨a2, not_lt.1 a4⟩)
        rw [hχ.eq_zero _ (by unfold mu kappa at *; linarith), zero_mul]
      · rw [ite_eq_right a2, mul_zero]
  have eY : opY χ₂ R N *ᵥ φ = diagOp f.ψ (dY f.energy f.midSet f.ultSet χ₂) *ᵥ φ := by
    rw [f.opY_eq hR]
    refine diag_congr f.onb fun S hS => ?_
    by_cases a1 : S ∈ f.midSet
    · simp [dY, a1, (f.mem_midSet.1 a1).1]
    · by_cases a2 : S ∈ f.ultSet
      · simp only [dY, a1, a2, if_false, if_true]
        rcases f.mem_ultSet.1 a2 with a3 | a3
        · have a4 := hχ.eq_zero (f.energy S) (by have := a3.2; unfold mu kappa at *; linarith)
          have a5 := hχ.sq_add_sq (f.energy S) (hE S)
          have a6 := hχ.mem₂ (f.energy S) (hE S)
          rw [a4] at a5
          have a7 : χ₂ (f.energy S) = 1 := by nlinarith
          simp [a3.1, a7]
        · simp [a3, show S.val.card ≠ 2 by omega]
      · exact absurd (hsupp S a1 a2) hS
  have eZ : opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ φ) = diagOp f.ψ (dZ R f.energy f.midSet χ₂) *ᵥ φ := by
    rw [eX]
    unfold opEta
    rw [f.cfc_H0 hR, diag_diag f.onb]
    refine diag_congr f.onb fun S _ => ?_
    by_cases a1 : S ∈ f.midSet
    · simp only [dX, dZ, a1, if_true, half]
      have a5 := hχ.sq_add_sq (f.energy S) (hE S)
      have a6 := hχ.mem₂ (f.energy S) (hE S)
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
      linear_combination Real.exp (-f.energy S / (2 * R)) * a5
    · simp [dX, dZ, a1]
  have eH : form (H0 R N - (u : ℂ) • Vbulk u R N) (opX χ₁ R N *ᵥ φ) =
      ∑ S, f.energy S * ‖co f.ψ S (diagOp f.ψ (dX f.energy f.midSet χ₁) *ᵥ φ)‖ ^ 2 -
        u * quad (fieldSum R (bulk u R N)) (diagOp f.ψ (dX f.energy f.midSet χ₁) *ᵥ φ) := by
    rw [form_sub_smul, f.H0_eq hR, f.form_diagOp, eX]
    congr 2
    exact form_diagonal _ _
  have eR : ∑ S ∈ f.ultSet, ker R (f.energy S) * ‖co f.ψ S (mulf (fieldSum R (bulk u R N)) (diagOp f.ψ (dZ R f.energy f.midSet χ₂) *ᵥ φ))‖ ^ 2 ≤
      form (Vbulk u R N * Pultra R N * PartP.resolvent R N * Pultra R N * Vbulk u R N) (opEta χ₁ χ₂ R N *ᵥ (opX χ₁ R N *ᵥ φ)) := by
    have a1 : Pultra R N * PartP.resolvent R N * Pultra R N = diagOp f.ψ fun S =>
        if S ∈ f.ultSet then 2 / R * ∑' n : ℕ, Real.exp (-((n + 1) * f.energy S / R)) else 0 := by
      unfold Pultra PartP.resolvent
      rw [f.cfc_H0 hR, f.Qultra_eq hR, f.sector4_eq, diagOp_add, f.onb.diagOp_mul, f.onb.diagOp_mul]
      congr 1
      funext S
      by_cases a2 : S.val.card = 2
      · by_cases a3 : 1.9 * mu < f.energy S
        · have : S ∈ f.ultSet := f.mem_ultSet.2 (Or.inl ⟨a2, a3⟩)
          simp [this, a2, a3]
        · have : S ∉ f.ultSet := fun h => (f.mem_ultSet.1 h).elim (fun h => a3 h.2) (by omega)
          simp [this, a2, a3]
      · by_cases a3 : 4 ≤ S.val.card
        · have : S ∈ f.ultSet := f.mem_ultSet.2 (Or.inr a3)
          simp [this, a2, a3]
        · have : S ∉ f.ultSet := fun h => (f.mem_ultSet.1 h).elim (fun h => a2 h.1) a3
          simp [this, a2, a3]
    rw [show Vbulk u R N * Pultra R N * PartP.resolvent R N * Pultra R N * Vbulk u R N =
      Vbulk u R N * (Pultra R N * PartP.resolvent R N * Pultra R N) * Vbulk u R N by simp only [Matrix.mul_assoc], a1, eZ,
      show form (Vbulk u R N * diagOp f.ψ _ * Vbulk u R N) _ = _ from hsand _ _ _]
    rw [← sum_filter_add_sum_filter_not univ (fun S => S ∈ f.ultSet)]
    refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun S hS => by rw [ite_eq_right (mem_filter.1 hS).2, zero_mul])
    rw [filter_mem_eq_inter, univ_inter]
    refine sum_le_sum fun S hS => ?_
    rw [ite_eq_left hS]
    refine mul_le_mul_of_nonneg_right (ker_le_resolvent hR0 ?_) (by positivity)
    have := H.ult_gt S hS
    unfold mu kappa at this
    linarith
  rw [f.form_That hR, eH, eY]
  simp only [← fieldSum_split] at key
  refine key.trans ?_
  have a1 : 0 ≤ 1 / (R : ℝ) * (u ^ 2 / 0.05) := by positivity
  have a2 := mul_le_mul_of_nonneg_left eR a1
  change _ ≤ 1 - 1 / (R : ℝ) * (1.05 * mu * mass _ + _ - _) + _ + _
  linarith

end StripFrame

end IsingParticleCounting
