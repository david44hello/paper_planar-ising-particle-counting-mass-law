-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Exact Reflection Decomposition and Rank-2 Commutators (Lemma 2.5(ii))

Proves the self-contained finite-dimensional linear algebra of that paper's Lemma 2.5(ii):
- Symmetry of `C_x = A_x⁻¹`, skew-symmetry of `K_x = -C_x B_x = B_x C_x`,
- `C_x^2 = I + K_xᵀ K_x` and `A_x + B_x K_x = C_x`,
- Exact reflection decomposition `C_x = (I - K_x) S̃_x = S̃_x (I + K_x)` and
  `S̃_x K_x = -K_x S̃_x = -B_x - B_x C_x B_x` (eq. `str:CS`),
- Exact rank-2 commutator `[L_N, sgn_x] = |e_x - e_{x-1}⟩⟨e_{x-1}| - |e_{x-1}⟩⟨e_x - e_{x-1}|`
  (eq. `str:Lcomm`),
- Exact rank-2 commutator `[S_1, S_x] = [S_x, S_1⁻¹]` (eq. `str:Mcomm`),
- Exact finite telescoping identities for `B_x` (eq. `str:Btel`).

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open Matrix

section ReflectionIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A` is symmetric and `C` is a two-sided inverse of `A`, then `C` is symmetric. -/
theorem symm_inv_of_symm {A C : Matrix n n ℝ}
    (hAsymm : Aᵀ = A) (hCA : C * A = 1) (hAC : A * C = 1) :
    Cᵀ = C := by
  have h1 : A * Cᵀ = 1 := by
    calc A * Cᵀ = Aᵀ * Cᵀ := by rw [hAsymm]
      _ = (C * A)ᵀ := (Matrix.transpose_mul C A).symm
      _ = 1 := by rw [hCA, Matrix.transpose_one]
  calc Cᵀ = 1 * Cᵀ := (Matrix.one_mul _).symm
    _ = (C * A) * Cᵀ := by rw [hCA]
    _ = C * (A * Cᵀ) := Matrix.mul_assoc _ _ _
    _ = C * 1 := by rw [h1]
    _ = C := Matrix.mul_one _

/-- From `A B + B A = 0` and `C = A⁻¹`, we have `B C = -C B`. -/
theorem mul_right_eq_neg_mul_left {A B C : Matrix n n ℝ}
    (hanticomm : A * B + B * A = 0) (hCA : C * A = 1) (hAC : A * C = 1) :
    B * C = -(C * B) := by
  have hAB : A * B = -(B * A) := eq_neg_of_add_eq_zero_left hanticomm
  calc B * C = 1 * (B * C) := (Matrix.one_mul _).symm
    _ = (C * A) * (B * C) := by rw [hCA]
    _ = C * (A * B) * C := by simp [Matrix.mul_assoc]
    _ = C * (-(B * A)) * C := by rw [hAB]
    _ = -(C * B * (A * C)) := by simp [Matrix.mul_assoc]
    _ = -(C * B * 1) := by rw [hAC]
    _ = -(C * B) := by rw [Matrix.mul_one]

/-- Skew-symmetry `Kᵀ = -K` for `K = -(C * B)` when `A, B` are symmetric and anticommute. -/
theorem skew_K {A B C : Matrix n n ℝ}
    (hAsymm : Aᵀ = A) (hBsymm : Bᵀ = B)
    (hanticomm : A * B + B * A = 0) (hCA : C * A = 1) (hAC : A * C = 1) :
    (-(C * B))ᵀ = -(-(C * B)) := by
  have hCsymm : Cᵀ = C := symm_inv_of_symm hAsymm hCA hAC
  have hBC : B * C = -(C * B) := mul_right_eq_neg_mul_left hanticomm hCA hAC
  rw [Matrix.transpose_neg, Matrix.transpose_mul, hBsymm, hCsymm, hBC]

/-- Exact identity `C^2 = 1 + Kᵀ K` where `K = -(C * B)`. -/
theorem sq_C_eq_one_add_K_transpose_mul_K {A B C : Matrix n n ℝ}
    (hAsymm : Aᵀ = A) (hBsymm : Bᵀ = B)
    (hsq : A * A + B * B = 1) (hanticomm : A * B + B * A = 0)
    (hCA : C * A = 1) (hAC : A * C = 1) :
    let K := -(C * B)
    C * C = 1 + Kᵀ * K := by
  intro K
  have hCsymm : Cᵀ = C := symm_inv_of_symm hAsymm hCA hAC
  have hBC : B * C = -(C * B) := mul_right_eq_neg_mul_left hanticomm hCA hAC
  have hKT : Kᵀ = C * B := by
    dsimp [K]
    rw [Matrix.transpose_mul, hBsymm, hCsymm, hBC, neg_neg]
  have h1 : C * (A * A + B * B) * C = C * C := by rw [hsq, Matrix.mul_one]
  have h2 : C * (A * A + B * B) * C = 1 + (C * B) * (B * C) := by
    calc C * (A * A + B * B) * C
        = (C * A) * (A * C) + (C * B) * (B * C) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = 1 * 1 + (C * B) * (B * C) := by rw [hCA, hAC]
      _ = 1 + (C * B) * (B * C) := by rw [Matrix.one_mul]
  calc C * C = 1 + (C * B) * (B * C) := h1.symm.trans h2
    _ = 1 + (C * B) * (-(C * B)) := by rw [hBC]
    _ = 1 + Kᵀ * K := by rw [hKT]

/-- Exact identity `A + B * K = C` where `K = -(C * B)`. -/
theorem add_B_mul_K_eq_C {A B C : Matrix n n ℝ}
    (hsq : A * A + B * B = 1) (hanticomm : A * B + B * A = 0)
    (hCA : C * A = 1) (hAC : A * C = 1) :
    let K := -(C * B)
    A + B * K = C := by
  intro K
  have hBC : B * C = -(C * B) := mul_right_eq_neg_mul_left hanticomm hCA hAC
  have hBK : B * K = C * (B * B) := by
    dsimp [K]
    calc B * (-(C * B)) = -((B * C) * B) := by simp [Matrix.mul_assoc]
      _ = -((-(C * B)) * B) := by rw [hBC]
      _ = C * (B * B) := by simp [Matrix.mul_assoc]
  calc A + B * K = C * (A * A) + C * (B * B) := by
        rw [hBK]; congr 1; rw [← Matrix.mul_assoc, hCA, Matrix.one_mul]
    _ = C * (A * A + B * B) := (Matrix.mul_add _ _ _).symm
    _ = C * 1 := by rw [hsq]
    _ = C := Matrix.mul_one _

/-- **Lemma 2.5(ii) (`str:CS`), exact reflection decomposition:**
From `A + B = S̃`, `S̃^2 = 1`, `Aᵀ = A`, `Bᵀ = B`, `A B + B A = 0`, `C = A⁻¹`, and `K = -(C * B)`:
1. `C = (1 - K) * S̃`
2. `C = S̃ * (1 + K)`
3. `S̃ * K = -(K * S̃)`
4. `S̃ * K = -B - B * C * B` -/
theorem exact_reflection_decomposition {A B C Stilde : Matrix n n ℝ}
    (hAsymm : Aᵀ = A) (hBsymm : Bᵀ = B)
    (hanticomm : A * B + B * A = 0)
    (hCA : C * A = 1) (hAC : A * C = 1)
    (hsum : A + B = Stilde) (hSsq : Stilde * Stilde = 1) :
    let K := -(C * B)
    C = (1 - K) * Stilde ∧
    C = Stilde * (1 + K) ∧
    Stilde * K = -(K * Stilde) ∧
    Stilde * K = -B - B * C * B := by
  intro K
  have hCsymm : Cᵀ = C := symm_inv_of_symm hAsymm hCA hAC
  have hBC : B * C = -(C * B) := mul_right_eq_neg_mul_left hanticomm hCA hAC
  have hSsymm : Stildeᵀ = Stilde := by
    rw [← hsum, Matrix.transpose_add, hAsymm, hBsymm]
  have h1mK : 1 - K = C * Stilde := by
    dsimp [K]
    calc 1 - -(C * B) = 1 + C * B := by rw [sub_neg_eq_add]
      _ = C * A + C * B := by rw [hCA]
      _ = C * (A + B) := (Matrix.mul_add _ _ _).symm
      _ = C * Stilde := by rw [hsum]
  have h1pK : 1 + K = Stilde * C := by
    dsimp [K]
    calc 1 + -(C * B) = 1 + B * C := by rw [← hBC]
      _ = A * C + B * C := by rw [hAC]
      _ = (A + B) * C := (Matrix.add_mul _ _ _).symm
      _ = Stilde * C := by rw [hsum]
  have hC_left : C = (1 - K) * Stilde := by
    rw [h1mK, Matrix.mul_assoc, hSsq, Matrix.mul_one]
  have hC_right : C = Stilde * (1 + K) := by
    rw [h1pK, ← Matrix.mul_assoc, hSsq, Matrix.one_mul]
  have hSK_comm : Stilde * K = -(K * Stilde) := by
    have hdiff : Stilde + Stilde * K = Stilde - K * Stilde := by
      calc Stilde + Stilde * K = Stilde * (1 + K) := by rw [Matrix.mul_add, Matrix.mul_one]
        _ = C := hC_right.symm
        _ = (1 - K) * Stilde := hC_left
        _ = Stilde - K * Stilde := by rw [Matrix.sub_mul, Matrix.one_mul]
    have hadd : Stilde * K = -K * Stilde := by
      have := congrArg (fun M => M - Stilde) hdiff
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    simpa [Matrix.neg_mul] using hadd
  have hSK_expand : Stilde * K = -B - B * C * B := by
    have hKdef : K = -(C * B) := rfl
    calc Stilde * K = Stilde * (-(C * B)) := by rw [hKdef]
      _ = -(Stilde * C * B) := by simp [Matrix.mul_assoc]
      _ = -((1 + K) * B) := by rw [← h1pK]
      _ = -(B + K * B) := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = -(B + B * C * B) := by
          have : K = B * C := hBC.symm
          rw [this]
      _ = -B - B * C * B := by abel
  exact ⟨hC_left, hC_right, hSK_comm, hSK_expand⟩

end ReflectionIdentities

section RobinLaplacianCommutator

/-- Diagonal reflection `sgn_x(j) = -1` for `j < x` and `+1` for `j ≥ x`. -/
def sgnVal (x j : ℕ) : ℝ := if j < x then -1 else 1

/-- Diagonal reflection matrix `sgn_x` on `Fin (N + 1)`. -/
def sgnMat (N x : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal (fun j : Fin (N + 1) => sgnVal x j.val)

/-- Exact `(N+1) × (N+1)` Robin Laplacian `L_N` of Lemma 2.2(ii):
`L_N = (1/2) ∑_{j=0}^{N-1} |e_j - e_{j+1}⟩⟨e_j - e_{j+1}| + (r0/2) |e_0⟩⟨e_0| + (rN/2) |e_N⟩⟨e_N|`. -/
noncomputable def robinLaplacian (N : ℕ) (r0 rN : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j =>
    (if i = j then
      ((if i.val < N then (1 / 2 : ℝ) else 0) +
       (if 0 < i.val then (1 / 2 : ℝ) else 0) +
       (if i.val = 0 then r0 / 2 else 0) +
       (if i.val = N then rN / 2 else 0))
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -(1 / 2 : ℝ)
    else 0)

/-- Rank-1 matrix `|u⟩⟨v|` on `Fin n`. -/
def rankOne {n : Type*} (u v : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => u i * v j

/-- **Lemma 2.5(ii) eq. `(2.10)` (`str:Lcomm`):**
For every `1 ≤ x ≤ N`, the commutator `[L_N, sgn_x]` has exact rank 2:
`L_N * sgn_x - sgn_x * L_N = |e_x - e_{x-1}⟩⟨e_{x-1}| - |e_{x-1}⟩⟨e_x - e_{x-1}|`. -/
theorem robinLaplacian_comm_sgnMat (N x : ℕ) (r0 rN : ℝ) (hx1 : 1 ≤ x) (_hxN : x ≤ N) :
    let ex : Fin (N + 1) → ℝ := fun i => if i.val = x then 1 else 0
    let exm : Fin (N + 1) → ℝ := fun i => if i.val = x - 1 then 1 else 0
    robinLaplacian N r0 rN * sgnMat N x - sgnMat N x * robinLaplacian N r0 rN =
      rankOne (ex - exm) exm - rankOne exm (ex - exm) := by
  intro ex exm
  ext i j
  have hlhs : (robinLaplacian N r0 rN * sgnMat N x - sgnMat N x * robinLaplacian N r0 rN) i j =
      robinLaplacian N r0 rN i j * (sgnVal x j.val - sgnVal x i.val) := by
    simp only [Matrix.sub_apply, sgnMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hrhs : (rankOne (ex - exm) exm - rankOne exm (ex - exm)) i j =
      ex i * exm j - exm i * ex j := by
    simp only [Matrix.sub_apply, rankOne, Matrix.of_apply, Pi.sub_apply]
    ring
  rw [hlhs, hrhs]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases h1 : i.val + 1 = j.val
    · have hL : robinLaplacian N r0 rN i j = -(1 / 2 : ℝ) := by
        simp [robinLaplacian, hij, h1]
      rw [hL]
      by_cases hixm : i.val = x - 1
      · have hjx : j.val = x := by omega
        have hix : i.val ≠ x := by omega
        have hjxm : j.val ≠ x - 1 := by omega
        have hilt : i.val < x := by omega
        have hjlt : ¬(j.val < x) := by omega
        have hL1 : sgnVal x j.val = 1 := by simp [sgnVal, hjlt]
        have hL2 : sgnVal x i.val = -1 := by simp [sgnVal, hilt]
        have hE1 : ex i = 0 := by simp [ex, hix]
        have hE2 : exm j = 0 := by simp [exm, hjxm]
        have hE3 : exm i = 1 := by simp [exm, hixm]
        have hE4 : ex j = 1 := by simp [ex, hjx]
        rw [hL1, hL2, hE1, hE2, hE3, hE4]; ring
      · have hsame : sgnVal x j.val = sgnVal x i.val := by
          unfold sgnVal
          by_cases hlt : i.val < x
          · have : j.val < x := by omega
            simp [hlt, this]
          · have : ¬(j.val < x) := by omega
            simp [hlt, this]
        have h_rhs0 : ex i * exm j - exm i * ex j = 0 := by
          have hE3 : exm i = 0 := by simp [exm, hixm]
          have h12 : ex i = 0 ∨ exm j = 0 := by
            by_cases hix : i.val = x
            · right; have : j.val ≠ x - 1 := by omega
              dsimp [exm]; simp [this]
            · left; dsimp [ex]; simp [hix]
          rw [hE3, zero_mul, sub_zero]
          rcases h12 with h | h <;> simp [h]
        rw [hsame, sub_self, mul_zero, h_rhs0]
    · by_cases h2 : j.val + 1 = i.val
      · have hL : robinLaplacian N r0 rN i j = -(1 / 2 : ℝ) := by
          simp [robinLaplacian, hij, h1, h2]
        rw [hL]
        by_cases hjxm : j.val = x - 1
        · have hix : i.val = x := by omega
          have hjx : j.val ≠ x := by omega
          have hixm : i.val ≠ x - 1 := by omega
          have hjlt : j.val < x := by omega
          have hilt : ¬(i.val < x) := by omega
          have hL1 : sgnVal x j.val = -1 := by simp [sgnVal, hjlt]
          have hL2 : sgnVal x i.val = 1 := by simp [sgnVal, hilt]
          have hE1 : ex i = 1 := by simp [ex, hix]
          have hE2 : exm j = 1 := by simp [exm, hjxm]
          have hE3 : exm i = 0 := by simp [exm, hixm]
          have hE4 : ex j = 0 := by simp [ex, hjx]
          rw [hL1, hL2, hE1, hE2, hE3, hE4]; ring
        · have hsame : sgnVal x j.val = sgnVal x i.val := by
            unfold sgnVal
            by_cases hlt : j.val < x
            · have : i.val < x := by omega
              simp [hlt, this]
            · have : ¬(i.val < x) := by omega
              simp [hlt, this]
          have h_rhs0 : ex i * exm j - exm i * ex j = 0 := by
            have hE2 : exm j = 0 := by simp [exm, hjxm]
            have h34 : exm i = 0 ∨ ex j = 0 := by
              by_cases hjx : j.val = x
              · left; have : i.val ≠ x - 1 := by omega
                dsimp [exm]; simp [this]
              · right; dsimp [ex]; simp [hjx]
            rw [hE2, mul_zero, zero_sub, neg_eq_zero]
            rcases h34 with h | h <;> simp [h]
          rw [hsame, sub_self, mul_zero, h_rhs0]
      · have hL : robinLaplacian N r0 rN i j = 0 := by
          simp [robinLaplacian, hij, h1, h2]
        have h_rhs0 : ex i * exm j - exm i * ex j = 0 := by
          have hn1 : ¬(i.val = x ∧ j.val = x - 1) := by omega
          have hn2 : ¬(i.val = x - 1 ∧ j.val = x) := by omega
          by_cases a : i.val = x <;> by_cases b : j.val = x - 1 <;>
          by_cases c : i.val = x - 1 <;> by_cases d : j.val = x <;>
          simp [ex, exm, a, b, c, d] at hn1 hn2 ⊢
        rw [hL, zero_mul, h_rhs0]

end RobinLaplacianCommutator

section FiniteTelescoping

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Lemma 2.5(ii) eq. `(2.12)` (`str:Btel`), exact finite telescoping identity (first form):**
If `B1 * (B1_inv * B - B * Bm) = B - B1 * B * Bm`, then for every `M : ℕ`,
`∑ r ∈ Finset.range M, B1^(r+1) * (B1_inv * B - B * Bm) * Bm^r = B1 * B - B1^(M+1) * B * Bm^M`
(and with `B1 * B1_inv = 1`, `∑_{r<M} B1^(r+1) * C * Bm^r = B - B1^M * B * Bm^M`). -/
theorem telescoping_B_first {B B1 B1inv Bm : Matrix n n ℝ} (hB1 : B1 * B1inv = 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, B1 ^ (r + 1) * (B1inv * B - B * Bm) * Bm ^ r =
      B - B1 ^ M * B * Bm ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : B1 ^ (k + 1) * (B1inv * B - B * Bm) * Bm ^ k =
        B1 ^ k * B * Bm ^ k - B1 ^ (k + 1) * B * Bm ^ (k + 1) := by
      have hpow1 : B1 ^ (k + 1) * B1inv = B1 ^ k := by
        rw [pow_succ, Matrix.mul_assoc, hB1, Matrix.mul_one]
      have hpow2 : Bm * Bm ^ k = Bm ^ (k + 1) := (pow_succ' Bm k).symm
      calc B1 ^ (k + 1) * (B1inv * B - B * Bm) * Bm ^ k
          = (B1 ^ (k + 1) * B1inv) * B * Bm ^ k - B1 ^ (k + 1) * B * (Bm * Bm ^ k) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = B1 ^ k * B * Bm ^ k - B1 ^ (k + 1) * B * Bm ^ (k + 1) := by
            rw [hpow1, hpow2]
    rw [hstep]
    abel

/-- **Lemma 2.5(ii) eq. `(2.12)` (`str:Btel`), exact finite telescoping identity (second form):**
With `Bminv * Bm = 1`, for every `M : ℕ`,
`∑ r ∈ Finset.range M, B1^r * (B * Bminv - B1 * B) * Bm^(r+1) = B - B1^M * B * Bm^M`. -/
theorem telescoping_B_second {B B1 Bm Bminv : Matrix n n ℝ} (hBm : Bminv * Bm = 1) (M : ℕ) :
    ∑ r ∈ Finset.range M, B1 ^ r * (B * Bminv - B1 * B) * Bm ^ (r + 1) =
      B - B1 ^ M * B * Bm ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : B1 ^ k * (B * Bminv - B1 * B) * Bm ^ (k + 1) =
        B1 ^ k * B * Bm ^ k - B1 ^ (k + 1) * B * Bm ^ (k + 1) := by
      have hpow1 : Bminv * Bm ^ (k + 1) = Bm ^ k := by
        rw [pow_succ', ← Matrix.mul_assoc, hBm, Matrix.one_mul]
      have hpow2 : B1 ^ k * B1 = B1 ^ (k + 1) := (pow_succ B1 k).symm
      calc B1 ^ k * (B * Bminv - B1 * B) * Bm ^ (k + 1)
          = B1 ^ k * B * (Bminv * Bm ^ (k + 1)) - (B1 ^ k * B1) * B * Bm ^ (k + 1) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = B1 ^ k * B * Bm ^ k - B1 ^ (k + 1) * B * Bm ^ (k + 1) := by
            rw [hpow1, hpow2]
    rw [hstep]
    abel

end FiniteTelescoping

end IsingParticleCounting.Proofs
