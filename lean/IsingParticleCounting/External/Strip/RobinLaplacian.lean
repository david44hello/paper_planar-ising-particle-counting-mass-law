-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Strip.ReflectionAlgebra
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Robin Laplacian Positivity and Absence of Boundary Zero Modes (Lemma 2.2(ii))

Proves the concrete spectral identities and strict positivity of that paper's Lemma 2.2(ii):
- Exact simplification `ρ_0 = (C + 1)(c - 1) = exp(-2 β) * coth β` for `c = cosh(2 β^*)`,
  `C = cosh(2 β)`, `sinh(2 β) * sinh(2 β^*) = 1`.
- For every `β > β_c`, `0 < ρ_N < ρ_0 < 1`, hence `r_N > r_0 > 0`.
- Exact identity `c * C - 1 = cosh(2 (β - β^*))`.
- Exact sum-of-squares quadratic form of the `(N+1) × (N+1)` Robin Laplacian `L_N`, proving
  strict positive definiteness `0 < ⟨v, L_N v⟩` for all nonzero `v : Fin (N + 1) → ℝ`.
- Strict absence of boundary zero modes: `cosh γ_m = cosh(κ_R / R) + 2 sin²(k_m / 2) > cosh(κ_R / R)`.
- Exact Robin phase derivative bound `0 < (1 - ρ cos k) / (1 - 2 ρ cos k + ρ^2) ≤ 1 / (1 - ρ)`
  for all `ρ ∈ (0, 1)` and `k ∈ ℝ`.

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open Matrix

/-- Exact identity `c * C - 1 = cosh (2 (β - β^*))` when `sinh(2β) sinh(2β^*) = 1`. -/
theorem cosh_mul_cosh_sub_one_eq_cosh_sub {β : ℝ} (hβ : 0 < β) :
    Real.cosh (2 * betaStar β) * Real.cosh (2 * β) - 1 =
      Real.cosh (2 * (β - betaStar β)) := by
  have hss : Real.sinh (2 * β) * Real.sinh (2 * betaStar β) = 1 :=
    sinh_mul_sinh_betaStar hβ
  rw [show 2 * (β - betaStar β) = 2 * β - 2 * betaStar β by ring, Real.cosh_sub]
  linarith

/-- Exact simplification `(cosh(2β) + 1) * (cosh(2β^*) - 1) = exp(-2β) * (cosh β / sinh β)`
for every `β > 0`. -/
theorem rho0_eq_exp_neg_two_mul_coth {β : ℝ} (hβ : 0 < β) :
    (Real.cosh (2 * β) + 1) * (Real.cosh (2 * betaStar β) - 1) =
      Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β) := by
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have hsh2 : 0 < Real.sinh (2 * β) := Real.sinh_pos_iff.mpr (by linarith)
  have hss : Real.sinh (2 * β) * Real.sinh (2 * betaStar β) = 1 := sinh_mul_sinh_betaStar hβ
  have hc_eq : Real.cosh (2 * betaStar β) = Real.cosh (2 * β) / Real.sinh (2 * β) := by
    have hratio : 0 < Real.cosh β / Real.sinh β := div_pos hch hsh
    have hexp : Real.exp (2 * betaStar β) = Real.cosh β / Real.sinh β := by
      unfold betaStar
      rw [show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)) =
        Real.log (Real.cosh β / Real.sinh β) by ring]
      exact Real.exp_log hratio
    rw [Real.cosh_eq, Real.exp_neg, hexp, inv_div, Real.cosh_two_mul, Real.sinh_two_mul]
    field_simp [hsh.ne', hch.ne']
  rw [hc_eq]
  have hC1 : Real.cosh (2 * β) + 1 = 2 * Real.cosh β ^ 2 := by
    have hcs := Real.cosh_sq_sub_sinh_sq β
    rw [Real.cosh_two_mul]; linarith
  have hS2 : Real.sinh (2 * β) = 2 * Real.sinh β * Real.cosh β := Real.sinh_two_mul β
  have hCS : Real.cosh (2 * β) - Real.sinh (2 * β) = Real.exp (-(2 * β)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  field_simp [hsh2.ne', hsh.ne']
  rw [hC1, hS2]
  have hdiff : Real.cosh (2 * β) - 2 * Real.sinh β * Real.cosh β = Real.exp (-(2 * β)) := by
    rw [← hS2]; exact hCS
  rw [hdiff]; ring

/-- For every `β > β_c`, `ρ_0 = exp(-2β) * coth β ∈ (0, 1)` and `ρ_N = (C - 1)(c - 1) ∈ (0, ρ_0)`,
so `r_0 = 1 - ρ_0 > 0` and `r_N = 1 - ρ_N > r_0 > 0`. -/
theorem robin_boundary_params_pos {β : ℝ} (hβ : betaC < β) :
    let C := Real.cosh (2 * β)
    let c := Real.cosh (2 * betaStar β)
    let ρ0 := (C + 1) * (c - 1)
    let ρN := (C - 1) * (c - 1)
    0 < ρN ∧ ρN < ρ0 ∧ ρ0 < 1 := by
  intro C c ρ0 ρN
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have hsh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ0
  have hch : 0 < Real.cosh β := Real.cosh_pos β
  have hsh2 : 0 < Real.sinh (2 * β) := Real.sinh_pos_iff.mpr (by linarith)
  have hss : Real.sinh (2 * β) * Real.sinh (2 * betaStar β) = 1 := sinh_mul_sinh_betaStar hβ0
  have hshstar : 0 < Real.sinh (2 * betaStar β) := by nlinarith
  have hc_gt1 : 1 < c := by
    have hsq : c ^ 2 - Real.sinh (2 * betaStar β) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hc_pos : 0 < c := Real.cosh_pos _
    nlinarith [sq_pos_of_pos hshstar]
  have hC_gt1 : 1 < C := by
    have hsq : C ^ 2 - Real.sinh (2 * β) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have hC_pos : 0 < C := Real.cosh_pos _
    nlinarith [sq_pos_of_pos hsh2]
  have hρN_pos : 0 < ρN := mul_pos (by linarith) (by linarith)
  have hρN_lt : ρN < ρ0 := by
    dsimp [ρN, ρ0]
    nlinarith
  have hρ0_lt1 : ρ0 < 1 := by
    rw [show ρ0 = Real.exp (-(2 * β)) * (Real.cosh β / Real.sinh β) from
      rho0_eq_exp_neg_two_mul_coth hβ0]
    have hmon : Real.exp (2 * betaC) * Real.tanh betaC < Real.exp (2 * β) * Real.tanh β := by
      have hexp_lt : Real.exp (2 * betaC) < Real.exp (2 * β) :=
        Real.exp_strictMono (by linarith)
      have htanh_le : Real.tanh betaC ≤ Real.tanh β := by
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
        have hchC : 0 < Real.cosh betaC := Real.cosh_pos betaC
        rw [div_le_div_iff₀ hchC hch]
        have hsub : 0 ≤ Real.sinh (β - betaC) := Real.sinh_nonneg_iff.mpr (by linarith)
        rw [Real.sinh_sub] at hsub
        linarith
      have htanhC_pos : 0 < Real.tanh betaC := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr betaC_pos) (Real.cosh_pos betaC)
      have hexp_pos : 0 < Real.exp (2 * β) := Real.exp_pos _
      nlinarith
    rw [exp_two_betaC_mul_tanh] at hmon
    rw [Real.tanh_eq_sinh_div_cosh] at hmon
    rw [Real.exp_neg]
    have hexp_pos : 0 < Real.exp (2 * β) := Real.exp_pos _
    rw [inv_mul_lt_iff₀ hexp_pos, mul_one, div_lt_iff₀ hsh]
    have h1 : Real.cosh β < Real.exp (2 * β) * Real.sinh β := by
      have hmul : 1 * Real.cosh β < (Real.exp (2 * β) * (Real.sinh β / Real.cosh β)) * Real.cosh β :=
        mul_lt_mul_of_pos_right hmon hch
      have hsimp : (Real.exp (2 * β) * (Real.sinh β / Real.cosh β)) * Real.cosh β =
          Real.exp (2 * β) * Real.sinh β := by field_simp [hch.ne']
      linarith
    linarith
  exact ⟨hρN_pos, hρN_lt, hρ0_lt1⟩

/-- Exact Robin phase derivative bound (Lemma 2.2(ii)):
For `ρ ∈ (0, 1)` and every `k : ℝ`,
`0 < (1 - ρ cos k) / (1 - 2 ρ cos k + ρ^2) ≤ 1 / (1 - ρ)`. -/
theorem robin_phase_deriv_bounds {ρ k : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) ∧
    (1 - ρ * Real.cos k) / (1 - 2 * ρ * Real.cos k + ρ ^ 2) ≤ 1 / (1 - ρ) := by
  have hcos_le : Real.cos k ≤ 1 := Real.cos_le_one k
  have hcos_ge : -1 ≤ Real.cos k := Real.neg_one_le_cos k
  have hnum_pos : 0 < 1 - ρ * Real.cos k := by nlinarith
  have hden_pos : 0 < 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by
    have : (1 - ρ) ^ 2 ≤ 1 - 2 * ρ * Real.cos k + ρ ^ 2 := by nlinarith
    have : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (by linarith)
    linarith
  constructor
  · exact div_pos hnum_pos hden_pos
  · rw [div_le_div_iff₀ hden_pos (by linarith)]
    nlinarith

/-- Exact sum-of-squares formula for the quadratic form of `robinLaplacian N r0 rN`,
proving strict positive definiteness `0 < ⟨v, L_N v⟩` whenever `r0 > 0`, `rN ≥ 0`, and `v ≠ 0`. -/
theorem robinLaplacian_quad_eq (N : ℕ) (r0 rN : ℝ) (v : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * robinLaplacian N r0 rN i j * v j) =
      (1 / 2 : ℝ) * (∑ j : Fin N, (v j.castSucc - v j.succ) ^ 2) +
      (r0 / 2) * (v ⟨0, Nat.zero_lt_succ N⟩) ^ 2 +
      (rN / 2) * (v ⟨N, Nat.lt_succ_self N⟩) ^ 2 := by
  have hsplit : ∀ i : Fin (N + 1),
      (∑ j : Fin (N + 1), v i * robinLaplacian N r0 rN i j * v j) =
      (if h : i.val < N then (1 / 2 : ℝ) * v i ^ 2 - (1 / 2 : ℝ) * v i * v ⟨i.val + 1, by omega⟩ else 0) +
      (if h : 0 < i.val then (1 / 2 : ℝ) * v i ^ 2 - (1 / 2 : ℝ) * v i * v ⟨i.val - 1, by omega⟩ else 0) +
      (if i.val = 0 then (r0 / 2) * v i ^ 2 else 0) +
      (if i.val = N then (rN / 2) * v i ^ 2 else 0) := by
    intro i
    have hdiag : v i * robinLaplacian N r0 rN i i * v i =
        (if i.val < N then (1 / 2 : ℝ) * v i ^ 2 else 0) +
        (if 0 < i.val then (1 / 2 : ℝ) * v i ^ 2 else 0) +
        (if i.val = 0 then (r0 / 2) * v i ^ 2 else 0) +
        (if i.val = N then (rN / 2) * v i ^ 2 else 0) := by
      simp only [robinLaplacian, Matrix.of_apply, ↓reduceIte]
      split_ifs <;> ring
    have hoff : (∑ j ∈ Finset.univ.erase i, v i * robinLaplacian N r0 rN i j * v j) =
        (if h : i.val < N then -(1 / 2 : ℝ) * v i * v ⟨i.val + 1, by omega⟩ else 0) +
        (if h : 0 < i.val then -(1 / 2 : ℝ) * v i * v ⟨i.val - 1, by omega⟩ else 0) := by
      have h1 : ∀ j ∈ Finset.univ.erase i,
          v i * robinLaplacian N r0 rN i j * v j =
          (if h : i.val < N ∧ j.val = i.val + 1 then -(1 / 2 : ℝ) * v i * v j else 0) +
          (if h : 0 < i.val ∧ j.val + 1 = i.val then -(1 / 2 : ℝ) * v i * v j else 0) := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases ha : i.val + 1 = j.val
        · have hL : robinLaplacian N r0 rN i j = -(1 / 2 : ℝ) := by
            simp [robinLaplacian, hne, ha]
          have hlt : i.val < N := by omega
          have hcond1 : i.val < N ∧ j.val = i.val + 1 := ⟨hlt, ha.symm⟩
          have hcond2 : ¬(0 < i.val ∧ j.val + 1 = i.val) := by omega
          rw [hL, dif_pos hcond1, dif_neg hcond2]; ring
        · by_cases hb : j.val + 1 = i.val
          · have hL : robinLaplacian N r0 rN i j = -(1 / 2 : ℝ) := by
              simp [robinLaplacian, hne, ha, hb]
            have hgt : 0 < i.val := by omega
            have hcond1 : ¬(i.val < N ∧ j.val = i.val + 1) := by omega
            have hcond2 : 0 < i.val ∧ j.val + 1 = i.val := ⟨hgt, hb⟩
            rw [hL, dif_neg hcond1, dif_pos hcond2]; ring
          · have hL : robinLaplacian N r0 rN i j = 0 := by
              simp [robinLaplacian, hne, ha, hb]
            have hcond1 : ¬(i.val < N ∧ j.val = i.val + 1) := by omega
            have hcond2 : ¬(0 < i.val ∧ j.val + 1 = i.val) := by omega
            rw [hL, dif_neg hcond1, dif_neg hcond2]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      · by_cases hlt : i.val < N
        · have hmem : (⟨i.val + 1, by omega⟩ : Fin (N + 1)) ∈ Finset.univ.erase i := by
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq; have := congrArg Fin.val heq; simp at this
          rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
          · simp [hlt]
          · intro b _ hb
            have hne' : b.val ≠ i.val + 1 := fun h => hb (Fin.ext h)
            simp [hlt, hne']
          · intro hnm; exact absurd hmem hnm
        · simp [hlt]
      · by_cases hgt : 0 < i.val
        · have hmem : (⟨i.val - 1, by omega⟩ : Fin (N + 1)) ∈ Finset.univ.erase i := by
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq; have := congrArg Fin.val heq; simp at this; omega
          rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have hplus : (i.val - 1) + 1 = i.val := by omega
            simp [hgt, hplus]
          · intro b _ hb
            have hne' : b.val + 1 ≠ i.val := fun h => hb (Fin.ext (show b.val = i.val - 1 by omega))
            simp [hgt, hne']
          · intro hnm; exact absurd hmem hnm
        · simp [hgt]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag, hoff]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum0 : (∑ i : Fin (N + 1), if i.val = 0 then (r0 / 2) * v i ^ 2 else 0) =
      (r0 / 2) * v ⟨0, Nat.zero_lt_succ N⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ N⟩]
    · simp
    · intro b _ hb; have : b.val ≠ 0 := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumN : (∑ i : Fin (N + 1), if i.val = N then (rN / 2) * v i ^ 2 else 0) =
      (rN / 2) * v ⟨N, Nat.lt_succ_self N⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨N, Nat.lt_succ_self N⟩]
    · simp
    · intro b _ hb; have : b.val ≠ N := fun h => hb (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumL :
      (∑ i : Fin (N + 1),
        if h : i.val < N then (1 / 2 : ℝ) * v i ^ 2 - (1 / 2 : ℝ) * v i * v ⟨i.val + 1, by omega⟩ else 0) =
      ∑ j : Fin N, ((1 / 2 : ℝ) * v j.castSucc ^ 2 - (1 / 2 : ℝ) * v j.castSucc * v j.succ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  have hsumR :
      (∑ i : Fin (N + 1),
        if h : 0 < i.val then (1 / 2 : ℝ) * v i ^ 2 - (1 / 2 : ℝ) * v i * v ⟨i.val - 1, by omega⟩ else 0) =
      ∑ j : Fin N, ((1 / 2 : ℝ) * v j.succ ^ 2 - (1 / 2 : ℝ) * v j.succ * v j.castSucc) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.succ_pos', Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [hsum0, hsumN, hsumL, hsumR, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Strict positive definiteness of `robinLaplacian N r0 rN` for `r0 > 0`, `rN ≥ 0`. -/
theorem robinLaplacian_pos_def {N : ℕ} {r0 rN : ℝ} (hr0 : 0 < r0) (hrN : 0 ≤ rN)
    {v : Fin (N + 1) → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * robinLaplacian N r0 rN i j * v j := by
  rw [robinLaplacian_quad_eq]
  have hnn_sum : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin N, (v j.castSucc - v j.succ) ^ 2 := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hnn_0 : 0 ≤ (r0 / 2) * v ⟨0, Nat.zero_lt_succ N⟩ ^ 2 := by positivity
  have hnn_N : 0 ≤ (rN / 2) * v ⟨N, Nat.lt_succ_self N⟩ ^ 2 := by positivity
  by_contra hle
  push_neg at hle
  have hzero_sum : ∑ j : Fin N, (v j.castSucc - v j.succ) ^ 2 = 0 := by linarith
  have hzero_0 : (r0 / 2) * v ⟨0, Nat.zero_lt_succ N⟩ ^ 2 = 0 := by linarith
  have hv0 : v ⟨0, Nat.zero_lt_succ N⟩ = 0 := by
    have : v ⟨0, Nat.zero_lt_succ N⟩ ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp this
  have hstep : ∀ j : Fin N, v j.castSucc = v j.succ := by
    intro j
    have hsq0 : (v j.castSucc - v j.succ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).mp hzero_sum j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hsq0]
  apply hv
  ext i
  induction i using Fin.induction with
  | zero => exact hv0
  | succ j ih => exact (hstep j).symm.trans ih

end IsingParticleCounting.Proofs
