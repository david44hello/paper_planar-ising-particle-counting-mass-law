-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Strip.StripMajorana
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Exact Free-Fermion Fock-Space Diagonalization of the `(+,+)` Strip Transfer Matrix (Lemma 2.2(i)–(ii))

Completes the exact finite-`N` (`N ≥ 1`, `β > β_c`) free-fermion diagonalization of the concrete
`2^N × 2^N` `(+,+)` strip transfer matrix `stripTransfer0 N β` on `(Fin N → Bool) → ℂ`:
1. Constructs the `N + 1` strictly increasing single-fermion energies `0 < γ_0 < ... < γ_N`
   with `cosh γ_m = cosh(2(β - β^*)) + 2 sin²(k_m / 2)` and `γ_m > 2(β - β^*)` (strict absence of
   boundary zero modes), and the exact `2(N + 1)` orthonormal eigenvectors `e_m^±` of `kaufmanM2 N β`
   directly from `robin_general_orthonormal_basis`;
2. Constructs canonical fermionic ladder operators `b_m, b_m†` obeying exact CAR
   (`{b_m, b_n} = 0`, `{b_m†, b_n†} = 0`, `{b_m, b_n†} = δ_{mn} · 1`) and exact ladder conjugation
   `T̃₀^{ferm} b_m† = exp(-γ_m) • (b_m† T̃₀^{ferm})`;
3. Proves Fock projector rank-1 uniqueness (`Tr(Π_∅) = 1`), strict positivity `Λ₀ > 0` via
   `T̃₀^{ferm} = Rᴴ R`, and vacuum parity `P_flip |Ω⟩ = +|Ω⟩` via the exact trace identity
   `Tr(P_flip * T̃₀^{ferm}) = (cosh β^*)^N * (2 sinh β)^{N+1} > 0`;
4. Pulls back the even-parity Fock basis via `stripIso N` to obtain a complete orthonormal
   eigenbasis `{ψ_S : S ⊆ Fin (N + 1), Even |S|}` of `((Fin N → Bool) → ℂ)` with exact eigenvalues
   `Λ₀ * exp(-∑_{m ∈ S} γ_m)` and exact spectral gap `γ_0 + γ_1 > 4(β - β^*)`.

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open Matrix BigOperators

/-! ### Elementary Inverse `cosh` and `β^* < β` for `β > β_c` -/

/-- Explicit inverse hyperbolic cosine `arccosh y = log(y + √(y² - 1))` for `y ≥ 1`. -/
noncomputable def invCosh (y : ℝ) : ℝ := Real.log (y + Real.sqrt (y ^ 2 - 1))

theorem cosh_invCosh {y : ℝ} (hy : 1 ≤ y) : Real.cosh (invCosh y) = y := by
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 < y + Real.sqrt (y ^ 2 - 1) := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by nlinarith
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hprod
  unfold invCosh
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

theorem sinh_invCosh {y : ℝ} (hy : 1 ≤ y) : Real.sinh (invCosh y) = Real.sqrt (y ^ 2 - 1) := by
  have hsq : Real.sqrt (y ^ 2 - 1) ^ 2 = y ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hpos : 0 < y + Real.sqrt (y ^ 2 - 1) := by linarith [Real.sqrt_nonneg (y ^ 2 - 1)]
  have hprod : (y + Real.sqrt (y ^ 2 - 1)) * (y - Real.sqrt (y ^ 2 - 1)) = 1 := by nlinarith
  have hinv : (y + Real.sqrt (y ^ 2 - 1))⁻¹ = y - Real.sqrt (y ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hprod
  unfold invCosh
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
  ring

theorem invCosh_pos {y : ℝ} (hy : 1 < y) : 0 < invCosh y := by
  unfold invCosh
  apply Real.log_pos
  have : 0 < Real.sqrt (y ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  linarith

theorem invCosh_strictMono {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) : invCosh x < invCosh y := by
  unfold invCosh
  have h1 : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have h2 : Real.sqrt (x ^ 2 - 1) ≤ Real.sqrt (y ^ 2 - 1) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact Real.log_lt_log h1 (by linarith)

/-- Strict Kramers–Wannier ordering `β^*(β) < β` for every `β > β_c`. -/
theorem betaStar_lt_of_gt_betaC {β : ℝ} (hβ : betaC < β) : betaStar β < β := by
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have hsh2_gt : 1 < Real.sinh (2 * β) := by
    rw [← sinh_two_betaC]
    exact Real.sinh_strictMono (by linarith)
  have hss := sinh_mul_sinh_betaStar hβ0
  have hsh_star_lt : Real.sinh (2 * betaStar β) < Real.sinh (2 * β) := by
    have h1 : Real.sinh (2 * betaStar β) < 1 := by nlinarith
    linarith
  have hlt : 2 * betaStar β < 2 * β := Real.sinh_strictMono.lt_iff_lt.mp hsh_star_lt
  linarith

/-! ### Hermiticity and Positivity `T̃₀^{ferm} = Rᴴ R` -/

theorem expBondFerm_conjTranspose (N : ℕ) (t : ℝ) (j : Fin (N + 1)) :
    (expBondFerm N t j)ᴴ = expBondFerm N t j := by
  unfold expBondFerm
  set A := jwGammaTilde N ⟨2 * j.val, by omega⟩
  set B := jwGammaTilde N ⟨2 * j.val + 1, by omega⟩
  have hA : Aᴴ = A := by simpa [A] using jwGammaTilde_conjTranspose N ⟨2 * j.val, by omega⟩
  have hB : Bᴴ = -B := by
    have := jwGammaTilde_conjTranspose N ⟨2 * j.val + 1, by omega⟩
    have hodd : (2 * j.val + 1) % 2 ≠ 0 := by omega
    simpa [B, hodd] using this
  have hBA : B * A = -(A * B) :=
    eq_neg_of_add_eq_zero_right (jwGammaTilde_anticomm N (by intro h; have := congrArg Fin.val h; simp at this))
  have hAB_H : (A * B)ᴴ = A * B := by
    rw [Matrix.conjTranspose_mul, hA, hB, Matrix.neg_mul, hBA, neg_neg]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hAB_H, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

theorem expSigmaX_conjTranspose {N : ℕ} (t : ℝ) (j : Fin (N + 1)) :
    (expSigmaX t j)ᴴ = expSigmaX t j := by
  unfold expSigmaX
  have hX : (sigmaX j)ᴴ = sigmaX j := by
    rw [sigmaX, monomialMat_conjTranspose_of_invol (flipBit_invol j)]; simp
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hX, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

private theorem foldl_conjTranspose_comm {α : Type*} {n : Type*} [Fintype n] [DecidableEq n]
    (f : α → Matrix n n ℂ) (hfH : ∀ a, (f a)ᴴ = f a)
    (hfC : ∀ a b, f a * f b = f b * f a) (l : List α) :
    (l.foldl (fun acc a => acc * f a) 1)ᴴ = l.foldl (fun acc a => acc * f a) 1 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_concat, Matrix.conjTranspose_mul, ih, hfH a]
    have hcomm_l : ∀ l' : List α,
        f a * (l'.foldl (fun acc b => acc * f b) 1) = (l'.foldl (fun acc b => acc * f b) 1) * f a := by
      intro l'; induction l' using List.reverseRecOn with
      | nil => simp
      | append_singleton l'' b ih'' =>
        rw [List.foldl_concat, ← Matrix.mul_assoc, ih'', Matrix.mul_assoc, hfC a b, ← Matrix.mul_assoc]
    exact hcomm_l l

theorem stripV2Ferm_conjTranspose (N : ℕ) (t : ℝ) : (stripV2Ferm N t)ᴴ = stripV2Ferm N t :=
  foldl_conjTranspose_comm (expBondFerm N t) (expBondFerm_conjTranspose N t) (expBondFerm_comm N t t) _

theorem stripV1_conjTranspose (N : ℕ) (t : ℝ) : (stripV1 N t)ᴴ = stripV1 N t :=
  foldl_conjTranspose_comm (fun j : Fin N => expSigmaX t j.succ)
    (fun j => expSigmaX_conjTranspose t j.succ)
    (fun i j => expSigmaX_comm t t i.succ j.succ) _

theorem expSigmaX_mul_add {N : ℕ} (t₁ t₂ : ℝ) (j : Fin (N + 1)) :
    expSigmaX t₁ j * expSigmaX t₂ j = expSigmaX (t₁ + t₂) j := by
  unfold expSigmaX
  have hX2 : sigmaX j * sigmaX j = 1 := by
    rw [sigmaX, monomialMat_mul, ← monomialMat_one]
    congr 1
    · funext σ; exact flipBit_invol j σ
    · funext σ; simp
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one, hX2]
  have hc : (Real.cosh (t₁ + t₂) : ℂ) =
      (Real.cosh t₁ : ℂ) * (Real.cosh t₂ : ℂ) + (Real.sinh t₁ : ℂ) * (Real.sinh t₂ : ℂ) := by
    exact_mod_cast Real.cosh_add t₁ t₂
  have hs : (Real.sinh (t₁ + t₂) : ℂ) =
      (Real.sinh t₁ : ℂ) * (Real.cosh t₂ : ℂ) + (Real.cosh t₁ : ℂ) * (Real.sinh t₂ : ℂ) := by
    exact_mod_cast Real.sinh_add t₁ t₂
  rw [hc, hs]
  ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem stripV1_mul_add (N : ℕ) (t₁ t₂ : ℝ) :
    stripV1 N t₁ * stripV1 N t₂ = stripV1 N (t₁ + t₂) := by
  have hgen : ∀ l : List (Fin N),
      (l.foldl (fun acc j => acc * expSigmaX t₁ j.succ) 1) *
      (l.foldl (fun acc j => acc * expSigmaX t₂ j.succ) 1) =
      l.foldl (fun acc j => acc * expSigmaX (t₁ + t₂) j.succ) 1 := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l j ih =>
      rw [List.foldl_concat, List.foldl_concat, List.foldl_concat]
      have hmove : expSigmaX t₁ j.succ * (l.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) =
          (l.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) * expSigmaX t₁ j.succ := by
        have hc : ∀ l' : List (Fin N),
            expSigmaX t₁ j.succ * (l'.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) =
            (l'.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) * expSigmaX t₁ j.succ := by
          intro l'; induction l' using List.reverseRecOn with
          | nil => simp
          | append_singleton l'' i ih'' =>
            rw [List.foldl_concat, ← Matrix.mul_assoc, ih'', Matrix.mul_assoc,
              expSigmaX_comm t₁ t₂ j.succ i.succ, ← Matrix.mul_assoc]
        exact hc l
      calc (l.foldl (fun acc i => acc * expSigmaX t₁ i.succ) 1 * expSigmaX t₁ j.succ) *
            (l.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1 * expSigmaX t₂ j.succ)
          = l.foldl (fun acc i => acc * expSigmaX t₁ i.succ) 1 *
            (expSigmaX t₁ j.succ * l.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) *
            expSigmaX t₂ j.succ := by simp [Matrix.mul_assoc]
        _ = (l.foldl (fun acc i => acc * expSigmaX t₁ i.succ) 1 *
            l.foldl (fun acc i => acc * expSigmaX t₂ i.succ) 1) *
            (expSigmaX t₁ j.succ * expSigmaX t₂ j.succ) := by rw [hmove]; simp [Matrix.mul_assoc]
        _ = l.foldl (fun acc i => acc * expSigmaX (t₁ + t₂) i.succ) 1 * expSigmaX (t₁ + t₂) j.succ := by
            rw [ih, expSigmaX_mul_add]
  exact hgen (List.finRange N)

theorem stripTransferFerm_eq_gram (N : ℕ) (β : ℝ) :
    let R := stripV1 N (betaStar β / 2) * stripV2Ferm N (β / 2)
    stripTransferFerm N β = Rᴴ * R ∧
    R * (stripV2Ferm N (-(β / 2)) * stripV1 N (-(betaStar β / 2))) = 1 := by
  intro R
  constructor
  · dsimp only [R, stripTransferFerm]
    rw [Matrix.conjTranspose_mul, stripV2Ferm_conjTranspose, stripV1_conjTranspose]
    calc stripV2Ferm N (β / 2) * stripV1 N (betaStar β) * stripV2Ferm N (β / 2)
        = stripV2Ferm N (β / 2) * (stripV1 N (betaStar β / 2) * stripV1 N (betaStar β / 2)) *
            stripV2Ferm N (β / 2) := by rw [stripV1_mul_add, add_halves]
      _ = (stripV2Ferm N (β / 2) * stripV1 N (betaStar β / 2)) *
            (stripV1 N (betaStar β / 2) * stripV2Ferm N (β / 2)) := by simp [Matrix.mul_assoc]
  · dsimp only [R]
    calc (stripV1 N (betaStar β / 2) * stripV2Ferm N (β / 2)) *
          (stripV2Ferm N (-(β / 2)) * stripV1 N (-(betaStar β / 2)))
        = stripV1 N (betaStar β / 2) * (stripV2Ferm N (β / 2) * stripV2Ferm N (-(β / 2))) *
          stripV1 N (-(betaStar β / 2)) := by simp [Matrix.mul_assoc]
      _ = stripV1 N (betaStar β / 2) * stripV1 N (-(betaStar β / 2)) := by
          rw [stripV2Ferm_mul_neg, Matrix.mul_one]
      _ = 1 := stripV1_mul_neg N (betaStar β / 2)

/-! ### Finite-`N` Free-Fermion Diagonalization Theorem (Lemma 2.2(i)–(ii)) -/

set_option maxHeartbeats 800000 in
/-- **Complete Free-Fermion Diagonalization of the `2^N × 2^N` `(+,+)` Strip Transfer Matrix (Lemma 2.2(i)–(ii)):**
For EVERY `N ≥ 1` and EVERY `β > β_c`, there exist:
- Strictly increasing quantized momenta `0 < k_0 < ... < k_N < π` solving the Robin quantization
  equation `k_m N + θ_0(k_m) + θ_N(k_m) = (m + 1) π`,
- Strictly increasing single-fermion energies `0 < γ_0 < ... < γ_N` obeying
  `cosh γ_m = cosh(2(β - β^*)) + 2 sin²(k_m / 2)` and `γ_m > 2(β - β^*)` (strict absence of
  boundary zero modes),
- Ground-state eigenvalue `Λ₀ > 0`, and
- A complete orthonormal eigenbasis `{ψ_S : S ⊆ Fin (N + 1), Even S.card}` of `((Fin N → Bool) → ℂ)`
  of the concrete `(+,+)` strip transfer matrix `stripTransfer0 N β` with exact eigenvalues
  `Λ₀ * exp(-∑_{m ∈ S} γ_m)`.

In particular, the spectral gap of `stripTransfer0 N β` is strictly larger than `4(β - β^*)`:
for every vector `v` orthogonal to the unique ground state `ψ_∅`,
`Re ⟨v, T₀ v⟩ ≤ Λ₀ * exp(-(γ_0 + γ_1)) * ‖v‖² < Λ₀ * exp(-(4(β - β^*))) * ‖v‖²` (when `v ≠ 0`). -/
theorem stripTransfer0_free_fermion_spectrum {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β) :
    let C := Real.cosh (2 * β)
    let c := Real.cosh (2 * betaStar β)
    let ρ0 := (C + 1) * (c - 1)
    let ρN := (C - 1) * (c - 1)
    let Φ : ℝ → ℝ := fun k => k * (N : ℝ) + robinPhase ρ0 k + robinPhase ρN k
    ∃ (k γ : Fin (N + 1) → ℝ) (Λ₀ : ℝ)
      (ψ : {S : Finset (Fin (N + 1)) // Even S.card} → (Fin N → Bool) → ℂ),
      -- 1. Robin quantization & single-fermion dispersion
      (∀ m : Fin (N + 1), 0 < k m ∧ k m < Real.pi ∧ Φ (k m) = ((m.val + 1 : ℕ) : ℝ) * Real.pi) ∧
      StrictMono k ∧
      StrictMono γ ∧
      (∀ m : Fin (N + 1),
        2 * (β - betaStar β) < γ m ∧
        Real.cosh (γ m) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2) ∧
      0 < Λ₀ ∧
      -- 2. Exact eigenvectors of `stripTransfer0 N β`
      (∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
        (stripTransfer0 N β).mulVec (ψ S) =
          ((Λ₀ * Real.exp (-(∑ m ∈ S.val, γ m)) : ℝ) : ℂ) • ψ S) ∧
      -- 3. Orthonormality & completeness on `H_N = (Fin N → Bool) → ℂ`
      (∀ S₁ S₂ : {S : Finset (Fin (N + 1)) // Even S.card},
        (∑ η : Fin N → Bool, star (ψ S₁ η) * ψ S₂ η) = if S₁ = S₂ then 1 else 0) ∧
      (∀ v : (Fin N → Bool) → ℂ,
        v = ∑ S : {S : Finset (Fin (N + 1)) // Even S.card},
          (∑ η : Fin N → Bool, star (ψ S η) * v η) • ψ S) ∧
      -- 4. Exact two-particle spectral gap `γ_0 + γ_1 > 4(β - β^*)`
      (4 * (β - betaStar β) < γ ⟨0, Nat.zero_lt_succ N⟩ + γ ⟨1, by omega⟩) := by
  intro C c ρ0 ρN Φ
  have hβ0 : 0 < β := lt_trans betaC_pos hβ
  have hβstar_lt : betaStar β < β := betaStar_lt_of_gt_betaC hβ
  obtain ⟨hρN_pos, hρ_lt, hρ0_lt1⟩ := robin_boundary_params_pos hβ
  have hρ0_pos : 0 < ρ0 := lt_trans hρN_pos hρ_lt
  have hρN_lt1 : ρN < 1 := lt_trans hρ_lt hρ0_lt1
  obtain ⟨k, w, hk_spec, hk_strict, hw_eig, hw_ortho, _⟩ :=
    robin_general_orthonormal_basis hN hρ0_pos hρ0_lt1 hρN_pos hρN_lt1
  -- Step 1: Single-fermion energies `γ m` and exact `M₂` eigenvectors `ePlus m`, `eMinus m`
  let γ : Fin (N + 1) → ℝ := fun m =>
    invCosh (Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2)
  have hcosh_arg_gt1 : ∀ m : Fin (N + 1),
      1 < Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2 := fun m => by
    have h1 : 1 ≤ Real.cosh (2 * (β - betaStar β)) := Real.one_le_cosh _
    have hsin : 0 < Real.sin (k m / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk_spec m).1]) (by linarith [(hk_spec m).2.1, Real.pi_pos])
    nlinarith [sq_pos_of_pos hsin]
  have hγ_cosh : ∀ m : Fin (N + 1),
      Real.cosh (γ m) = Real.cosh (2 * (β - betaStar β)) + 2 * Real.sin (k m / 2) ^ 2 := fun m =>
    cosh_invCosh (hcosh_arg_gt1 m).le
  have hγ_pos : ∀ m : Fin (N + 1), 0 < γ m := fun m => invCosh_pos (hcosh_arg_gt1 m)
  have hγ_gt_gap : ∀ m : Fin (N + 1), 2 * (β - betaStar β) < γ m := fun m =>
    gamma_gt_of_cosh_eq (hγ_pos m).le (by linarith) (hk_spec m).1 (hk_spec m).2.1 (hγ_cosh m)
  have hγ_strict : StrictMono γ := fun m₁ m₂ hlt => by
    have hsin1 : 0 < Real.sin (k m₁ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [(hk_spec m₁).1]) (by linarith [(hk_spec m₁).2.1, Real.pi_pos])
    have hsin_lt : Real.sin (k m₁ / 2) < Real.sin (k m₂ / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(hk_spec m₁).1, Real.pi_pos])
        (by linarith [(hk_spec m₂).2.1]) (by linarith [hk_strict hlt])
    exact invCosh_strictMono (hcosh_arg_gt1 m₁).le (by nlinarith)
  -- Decompose `M₂ = K₂ + A₂`
  set M₂ := kaufmanM2 N β
  set J := kaufmanJ N
  set K₂ : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ := (1 / 2 : ℝ) • (M₂ + J * M₂ * J)
  set A₂ : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ := (1 / 2 : ℝ) • (M₂ - J * M₂ * J)
  have hJMJ_M2 : (J * M₂ * J) * M₂ = 1 := kaufmanM2_J_inv N β
  have hM2_JMJ : M₂ * (J * M₂ * J) = 1 := mul_eq_one_comm.mp hJMJ_M2
  have hM2_symm : M₂.transpose = M₂ := kaufmanM2_isSymm N β
  have hJ_symm : J.transpose = J := by unfold J kaufmanJ; simp
  have hJMJ_symm : (J * M₂ * J).transpose = J * M₂ * J := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ_symm, hM2_symm, Matrix.mul_assoc]
  have hK2_symm : K₂.transpose = K₂ := by
    dsimp only [K₂]; rw [Matrix.transpose_smul, Matrix.transpose_add, hM2_symm, hJMJ_symm]
  have hA2_symm : A₂.transpose = A₂ := by
    dsimp only [A₂]; rw [Matrix.transpose_smul, Matrix.transpose_sub, hM2_symm, hJMJ_symm]
  have hM2_eq : M₂ = K₂ + A₂ := by
    ext a b; simp only [K₂, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hJMJ_eq : J * M₂ * J = K₂ - A₂ := by
    ext a b; simp only [K₂, A₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hKA_comm : K₂ * A₂ = A₂ * K₂ := by
    dsimp only [K₂, A₂]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hM2_JMJ, hJMJ_M2]
    ext a b; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hA2_sq : A₂ * A₂ = K₂ * K₂ - 1 := by
    have h1 : (K₂ + A₂) * (K₂ - A₂) = 1 := by rw [← hM2_eq, ← hJMJ_eq, hM2_JMJ]
    have h2 : (K₂ + A₂) * (K₂ - A₂) = K₂ * K₂ - A₂ * A₂ := by
      simp only [Matrix.add_mul, Matrix.mul_sub, hKA_comm]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    rw [h2] at h1
    ext a b
    have hab := congrFun (congrFun h1 a) b
    simp only [Matrix.sub_apply] at hab ⊢
    linarith
  -- Parity of `K₂` and `A₂`: `K₂` preserves parity, `A₂` flips parity!
  have hK2_parity : ∀ a b : Fin (2 * (N + 1)), a.val % 2 ≠ b.val % 2 → K₂ a b = 0 := by
    intro a b hne
    dsimp only [K₂, J, kaufmanJ]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    split_ifs <;> (first | omega | ring)
  have hA2_parity : ∀ a b : Fin (2 * (N + 1)), a.val % 2 = b.val % 2 → A₂ a b = 0 := by
    intro a b heq
    dsimp only [A₂, J, kaufmanJ]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
    split_ifs <;> (first | omega | ring)
  have hK2_even : ∀ i j : Fin (N + 1),
      K₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
        Real.cosh (2 * (β - betaStar β)) * (if i = j then 1 else 0) +
        robinLaplacian N (1 - ρ0) (1 - ρN) i j := by
    intro i j
    have hev : K₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
        M₂ ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ := by
      dsimp only [K₂, J, kaufmanJ]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        smul_eq_mul, show (2 * i.val) % 2 = 0 by omega, show (2 * j.val) % 2 = 0 by omega, ↓reduceIte]
      ring
    rw [hev]
    exact kaufmanM2_even_block_eq_robinLaplacian hN hβ0 i j
  -- Even-subspace vectors `uVec m` and odd-subspace partners `vVec m`
  let uVec : Fin (N + 1) → Fin (2 * (N + 1)) → ℝ := fun m a =>
    if a.val % 2 = 0 then (1 / Real.sqrt 2) * w m ⟨a.val / 2, by omega⟩ else 0
  let vVec : Fin (N + 1) → Fin (2 * (N + 1)) → ℝ := fun m =>
    (1 / Real.sinh (γ m)) • A₂.mulVec (uVec m)
  have hu_eig : ∀ m : Fin (N + 1), K₂.mulVec (uVec m) = Real.cosh (γ m) • uVec m := by
    intro m; ext a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases ha : a.val % 2 = 0
    · -- Sum only over even `b = 2j`
      have hsum_even : ∑ b : Fin (2 * (N + 1)), K₂ a b * uVec m b =
          ∑ j : Fin (N + 1), K₂ a ⟨2 * j.val, by omega⟩ * ((1 / Real.sqrt 2) * w m j) := by
        let e : Fin (N + 1) ⊕ Fin (N + 1) ≃ Fin (2 * (N + 1)) :=
          { toFun := Sum.elim (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
            invFun := fun x => if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
              else Sum.inr ⟨x.val / 2, by omega⟩
            left_inv := fun s => by cases s with
              | inl j => simp
              | inr j => simp [show (2 * j.val + 1) % 2 ≠ 0 by omega, show (2 * j.val + 1) / 2 = j.val by omega]
            right_inv := fun x => by
              by_cases hx : x.val % 2 = 0
              · simp [hx]; exact Fin.ext (by dsimp; omega)
              · simp [hx]; exact Fin.ext (by dsimp; omega) }
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hodd_zero : ∑ j : Fin (N + 1), K₂ a (e (Sum.inr j)) * uVec m (e (Sum.inr j)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hu0 : uVec m (e (Sum.inr j)) = 0 := by
            simp [e, uVec, show (2 * j.val + 1) % 2 ≠ 0 by omega]
          rw [hu0, mul_zero]
        rw [hodd_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [e, uVec]
      rw [hsum_even]
      set i0 : Fin (N + 1) := ⟨a.val / 2, by omega⟩
      have ha_eq : a = ⟨2 * i0.val, by omega⟩ := Fin.ext (by dsimp only [i0]; omega)
      rw [ha_eq]
      simp_rw [hK2_even i0]
      have hL_row := congrFun (hw_eig m) i0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hL_row
      have hfactor : ∑ j : Fin (N + 1),
            (Real.cosh (2 * (β - betaStar β)) * (if i0 = j then 1 else 0) +
              robinLaplacian N (1 - ρ0) (1 - ρN) i0 j) * ((1 / Real.sqrt 2) * w m j) =
          (1 / Real.sqrt 2) * (Real.cosh (2 * (β - betaStar β)) * w m i0 +
            ∑ j : Fin (N + 1), robinLaplacian N (1 - ρ0) (1 - ρN) i0 j * w m j) := by
        have h1 : ∑ j : Fin (N + 1),
            (Real.cosh (2 * (β - betaStar β)) * (if i0 = j then 1 else 0)) * ((1 / Real.sqrt 2) * w m j) =
            (1 / Real.sqrt 2) * (Real.cosh (2 * (β - betaStar β)) * w m i0) := by
          rw [Finset.sum_eq_single i0]
          · simp; ring
          · intro j _ hji; simp [hji.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hsplit : ∑ j : Fin (N + 1),
            (Real.cosh (2 * (β - betaStar β)) * (if i0 = j then 1 else 0) +
              robinLaplacian N (1 - ρ0) (1 - ρN) i0 j) * ((1 / Real.sqrt 2) * w m j) =
            (∑ j : Fin (N + 1), (Real.cosh (2 * (β - betaStar β)) * (if i0 = j then 1 else 0)) * ((1 / Real.sqrt 2) * w m j)) +
            (∑ j : Fin (N + 1), robinLaplacian N (1 - ρ0) (1 - ρN) i0 j * ((1 / Real.sqrt 2) * w m j)) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, h1, mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, hL_row, hγ_cosh m]
      simp only [uVec, show (2 * i0.val) % 2 = 0 by omega, ↓reduceIte,
        show (2 * i0.val) / 2 = i0.val by omega, Fin.eta]
      ring
    · -- Odd index `a`: both sides are `0`
      have hu0 : uVec m a = 0 := by simp [uVec, ha]
      rw [hu0, mul_zero]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val % 2 = 0
      · rw [hK2_parity a b (by omega), zero_mul]
      · simp [uVec, hb]
  have hv_odd : ∀ m a, a.val % 2 = 0 → vVec m a = 0 := fun m a ha => by
    simp only [vVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have h0 : ∑ b : Fin (2 * (N + 1)), A₂ a b * uVec m b = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b.val % 2 = 0
      · rw [hA2_parity a b (by omega), zero_mul]
      · simp [uVec, hb]
    rw [h0, mul_zero]
  have hv_A : ∀ m : Fin (N + 1), A₂.mulVec (vVec m) = Real.sinh (γ m) • uVec m := fun m => by
    have hsh_pos : 0 < Real.sinh (γ m) := Real.sinh_pos_iff.mpr (hγ_pos m)
    dsimp only [vVec]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hA2_sq, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hu_eig m, Matrix.mulVec_smul, hu_eig m, smul_smul]
    ext a; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hcs := Real.cosh_sq_sub_sinh_sq (γ m)
    have hsub : Real.cosh (γ m) * Real.cosh (γ m) * uVec m a - uVec m a =
        Real.sinh (γ m) ^ 2 * uVec m a := by
      calc Real.cosh (γ m) * Real.cosh (γ m) * uVec m a - uVec m a
          = (Real.cosh (γ m) ^ 2 - 1) * uVec m a := by ring
        _ = Real.sinh (γ m) ^ 2 * uVec m a := by
          rw [show Real.cosh (γ m) ^ 2 - 1 = Real.sinh (γ m) ^ 2 by linarith [hcs]]
    rw [hsub]; field_simp [hsh_pos.ne']
  have hv_K : ∀ m : Fin (N + 1), K₂.mulVec (vVec m) = Real.cosh (γ m) • vVec m := fun m => by
    dsimp only [vVec]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKA_comm, ← Matrix.mulVec_mulVec, hu_eig m,
      Matrix.mulVec_smul, smul_comm]
  have hu_dot : ∀ m n : Fin (N + 1), dotProduct (uVec m) (uVec n) = if m = n then 1 / 2 else 0 := by
    intro m n
    let e : Fin (N + 1) ⊕ Fin (N + 1) ≃ Fin (2 * (N + 1)) :=
      { toFun := Sum.elim (fun j => ⟨2 * j.val, by omega⟩) (fun j => ⟨2 * j.val + 1, by omega⟩)
        invFun := fun x => if x.val % 2 = 0 then Sum.inl ⟨x.val / 2, by omega⟩
          else Sum.inr ⟨x.val / 2, by omega⟩
        left_inv := fun s => by cases s with
          | inl j => simp
          | inr j => simp [show (2 * j.val + 1) % 2 ≠ 0 by omega, show (2 * j.val + 1) / 2 = j.val by omega]
        right_inv := fun x => by
          by_cases hx : x.val % 2 = 0
          · simp [hx]; exact Fin.ext (by dsimp; omega)
          · simp [hx]; exact Fin.ext (by dsimp; omega) }
    rw [dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hodd : ∑ j : Fin (N + 1), uVec m (e (Sum.inr j)) * uVec n (e (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [e, uVec]
    rw [hodd, add_zero]
    have heven : ∑ j : Fin (N + 1), uVec m (e (Sum.inl j)) * uVec n (e (Sum.inl j)) =
        (1 / 2 : ℝ) * dotProduct (w m) (w n) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, uVec, show (2 * j.val) % 2 = 0 by omega, ↓reduceIte,
        show (2 * j.val) / 2 = j.val by omega, Fin.eta]
      have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
      calc 1 / Real.sqrt 2 * w m j * (1 / Real.sqrt 2 * w n j)
          = (1 / Real.sqrt 2 * (1 / Real.sqrt 2)) * (w m j * w n j) := by ring
        _ = 1 / 2 * (w m j * w n j) := by rw [hsq2]
    rw [heven, hw_ortho m n]; split_ifs <;> ring
  have hv_dot : ∀ m n : Fin (N + 1), dotProduct (vVec m) (vVec n) = if m = n then 1 / 2 else 0 := by
    intro m n
    have hsh_m : 0 < Real.sinh (γ m) := Real.sinh_pos_iff.mpr (hγ_pos m)
    have hsh_n : 0 < Real.sinh (γ n) := Real.sinh_pos_iff.mpr (hγ_pos n)
    have hsym : dotProduct (A₂.mulVec (uVec m)) (vVec n) = dotProduct (uVec m) (A₂.mulVec (vVec n)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA2_symm]
    calc dotProduct (vVec m) (vVec n)
        = (1 / Real.sinh (γ m)) * dotProduct (A₂.mulVec (uVec m)) (vVec n) := by
          dsimp only [vVec]; rw [smul_dotProduct, smul_eq_mul]
      _ = (1 / Real.sinh (γ m)) * dotProduct (uVec m) (A₂.mulVec (vVec n)) := by rw [hsym]
      _ = (1 / Real.sinh (γ m)) * (Real.sinh (γ n) * dotProduct (uVec m) (uVec n)) := by
          rw [hv_A n, dotProduct_smul, smul_eq_mul]
      _ = if m = n then 1 / 2 else 0 := by
          rw [hu_dot m n]; split_ifs with h
          · subst h; field_simp [hsh_m.ne']
          · ring
  have huv_dot : ∀ m n : Fin (N + 1), dotProduct (uVec m) (vVec n) = 0 := fun m n => by
    rw [dotProduct]; refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a.val % 2 = 0
    · rw [hv_odd n a ha, mul_zero]
    · simp [uVec, ha]
  let ePlus : Fin (N + 1) → Fin (2 * (N + 1)) → ℝ := fun m => uVec m + vVec m
  let eMinus : Fin (N + 1) → Fin (2 * (N + 1)) → ℝ := fun m => uVec m - vVec m
  have hJ_ePlus : ∀ m, J.mulVec (ePlus m) = eMinus m := fun m => by
    ext a
    simp only [J, kaufmanJ, Matrix.mulVec_diagonal, ePlus, eMinus, Pi.add_apply, Pi.sub_apply]
    by_cases ha : a.val % 2 = 0
    · simp [ha, hv_odd m a ha]
    · simp [ha, uVec]
  have hJ_eMinus : ∀ m, J.mulVec (eMinus m) = ePlus m := fun m => by
    rw [← hJ_ePlus m, Matrix.mulVec_mulVec, kaufmanJ_sq, Matrix.one_mulVec]
  have hePlus_eig : ∀ m, M₂.mulVec (ePlus m) = Real.exp (γ m) • ePlus m := fun m => by
    have hA_u : A₂.mulVec (uVec m) = Real.sinh (γ m) • vVec m := by
      have hsh_ne : Real.sinh (γ m) ≠ 0 := (Real.sinh_pos_iff.mpr (hγ_pos m)).ne'
      dsimp only [vVec]; rw [smul_smul, mul_one_div_cancel hsh_ne, one_smul]
    rw [hM2_eq, Matrix.add_mulVec]
    dsimp only [ePlus]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hu_eig m, hv_K m, hA_u, hv_A m]
    ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : Real.exp (γ m) = Real.cosh (γ m) + Real.sinh (γ m) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hexp]; ring
  have heMinus_eig : ∀ m, M₂.mulVec (eMinus m) = Real.exp (-γ m) • eMinus m := fun m => by
    have hA_u : A₂.mulVec (uVec m) = Real.sinh (γ m) • vVec m := by
      have hsh_ne : Real.sinh (γ m) ≠ 0 := (Real.sinh_pos_iff.mpr (hγ_pos m)).ne'
      dsimp only [vVec]; rw [smul_smul, mul_one_div_cancel hsh_ne, one_smul]
    rw [hM2_eq, Matrix.add_mulVec]
    dsimp only [eMinus]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hu_eig m, hv_K m, hA_u, hv_A m]
    ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : Real.exp (-γ m) = Real.cosh (γ m) - Real.sinh (γ m) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hexp]; ring
  have hePlus_dot : ∀ m n, dotProduct (ePlus m) (ePlus n) = if m = n then 1 else 0 := fun m n => by
    dsimp only [ePlus]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hu_dot m n, hv_dot m n, huv_dot m n,
      dotProduct_comm (vVec m), huv_dot n m]
    split_ifs <;> ring
  have heMinus_dot : ∀ m n, dotProduct (eMinus m) (eMinus n) = if m = n then 1 else 0 := fun m n => by
    dsimp only [eMinus]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hu_dot m n, hv_dot m n, huv_dot m n,
      dotProduct_comm (vVec m), huv_dot n m]
    split_ifs <;> ring
  have hePM_dot : ∀ m n, dotProduct (ePlus m) (eMinus n) = 0 := fun m n => by
    dsimp only [ePlus, eMinus]
    rw [add_dotProduct, dotProduct_sub, dotProduct_sub, hu_dot m n, hv_dot m n, huv_dot m n,
      dotProduct_comm (vVec m), huv_dot n m]
    split_ifs <;> ring
  -- Step 2: Canonical fermionic ladder operators `b m`, `bDag m`
  let linG : (Fin (2 * (N + 1)) → ℝ) → Matrix (SpinCfg N) (SpinCfg N) ℂ := fun x =>
    ∑ a : Fin (2 * (N + 1)), (x a : ℂ) • jwGammaTilde N a
  have hlinG_anticomm : ∀ x y : Fin (2 * (N + 1)) → ℝ,
      linG x * linG y + linG y * linG x =
        ((2 * dotProduct x (J.mulVec y) : ℝ) : ℂ) • (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) := by
    intro x y
    dsimp only [linG]
    have hmul : ∀ u v : Fin (2 * (N + 1)) → ℝ,
        (∑ a : Fin (2 * (N + 1)), (u a : ℂ) • jwGammaTilde N a) *
        (∑ b : Fin (2 * (N + 1)), (v b : ℂ) • jwGammaTilde N b) =
        ∑ a : Fin (2 * (N + 1)), ∑ b : Fin (2 * (N + 1)),
          ((u a : ℂ) * (v b : ℂ)) • (jwGammaTilde N a * jwGammaTilde N b) := by
      intro u v
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hmul x y, hmul y x]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b => ((y a : ℂ) * (x b : ℂ)) • (jwGammaTilde N a * jwGammaTilde N b))]
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ a : Fin (2 * (N + 1)),
        (∑ b : Fin (2 * (N + 1)), ((x a : ℂ) * (y b : ℂ)) • (jwGammaTilde N a * jwGammaTilde N b)) +
        (∑ b : Fin (2 * (N + 1)), ((y b : ℂ) * (x a : ℂ)) • (jwGammaTilde N b * jwGammaTilde N a)) =
        ((2 * (x a * (J.mulVec y a)) : ℝ) : ℂ) • (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) := by
      intro a
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_eq_single a]
      · rw [mul_comm (y a : ℂ) (x a : ℂ), ← smul_add, ← two_smul ℂ, jwGammaTilde_sq N a]
        simp only [J, kaufmanJ, Matrix.mulVec_diagonal, smul_smul]
        by_cases ha : a.val % 2 = 0
        · simp only [ha, ↓reduceIte, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          congr 1; ring
        · simp only [ha, ↓reduceIte, neg_mul, one_mul, smul_neg, Complex.ofReal_mul,
            Complex.ofReal_neg, Complex.ofReal_ofNat]
          rw [← neg_smul]; congr 1; ring
      · intro b _ hba
        rw [mul_comm (y b : ℂ) (x a : ℂ), ← smul_add, jwGammaTilde_anticomm N hba.symm, smul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner, ← Finset.sum_smul]
    congr 1
    rw [dotProduct, Finset.mul_sum, Complex.ofReal_sum]
  have hlinG_H : ∀ x : Fin (2 * (N + 1)) → ℝ, (linG x)ᴴ = linG (J.mulVec x) := fun x => by
    dsimp only [linG]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, jwGammaTilde_conjTranspose N a]
    simp only [J, kaufmanJ, Matrix.mulVec_diagonal]
    by_cases ha : a.val % 2 = 0
    · simp [ha]
    · simp [ha, smul_neg, neg_smul]
  have hlinG_conj : ∀ x : Fin (2 * (N + 1)) → ℝ,
      stripTransferFerm N β * linG x * stripTransferFermInv N β = linG (M₂.mulVec x) := fun x => by
    dsimp only [linG]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [kaufman_conjugation N β]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsym := congrFun (congrFun hM2_symm a) b
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym, mul_comm]
  have hlinG_P : ∀ x : Fin (2 * (N + 1)) → ℝ,
      spinFlip N * linG x = -(linG x * spinFlip N) := fun x => by
    dsimp only [linG]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      spinFlip_anticomm_jwGammaTilde N, smul_neg, Finset.sum_neg_distrib]
  let bOp : Fin (N + 1) → Matrix (SpinCfg N) (SpinCfg N) ℂ := fun m =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • linG (ePlus m)
  let bDag : Fin (N + 1) → Matrix (SpinCfg N) (SpinCfg N) ℂ := fun m =>
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • linG (eMinus m)
  have hsq2C : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [h]; push_cast; rfl
  have hb_H : ∀ m, (bOp m)ᴴ = bDag m := fun m => by
    dsimp only [bOp, bDag]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hlinG_H, hJ_ePlus]
  have hbDag_H : ∀ m, (bDag m)ᴴ = bOp m := fun m => by
    rw [← hb_H m, Matrix.conjTranspose_conjTranspose]
  have hCAR_bb : ∀ m n, bOp m * bOp n + bOp n * bOp m = 0 := fun m n => by
    dsimp only [bOp]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hlinG_anticomm,
      hJ_ePlus, hePM_dot m n, mul_zero, Complex.ofReal_zero, zero_smul, smul_zero]
  have hCAR_dd : ∀ m n, bDag m * bDag n + bDag n * bDag m = 0 := fun m n => by
    dsimp only [bDag]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hlinG_anticomm,
      hJ_eMinus, dotProduct_comm (eMinus m), hePM_dot n m, mul_zero, Complex.ofReal_zero,
      zero_smul, smul_zero]
  have hCAR_bd : ∀ m n, bOp m * bDag n + bDag n * bOp m = if m = n then 1 else 0 := fun m n => by
    dsimp only [bOp, bDag]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, hlinG_anticomm,
      hJ_eMinus, hePlus_dot m n, hsq2C]
    split_ifs
    · simp
    · simp
  have hb_sq : ∀ m, bOp m * bOp m = 0 := fun m => by
    have h := hCAR_bb m m
    ext σ τ
    have hst := congrFun (congrFun h σ) τ
    simp only [Matrix.add_apply, Matrix.zero_apply] at hst ⊢
    exact (mul_eq_zero.mp (by linear_combination hst : (2 : ℂ) * (bOp m * bOp m) σ τ = 0)).resolve_left (by norm_num)
  have hbDag_sq : ∀ m, bDag m * bDag m = 0 := fun m => by
    have h := hCAR_dd m m
    ext σ τ
    have hst := congrFun (congrFun h σ) τ
    simp only [Matrix.add_apply, Matrix.zero_apply] at hst ⊢
    exact (mul_eq_zero.mp (by linear_combination hst : (2 : ℂ) * (bDag m * bDag m) σ τ = 0)).resolve_left (by norm_num)
  have hlin_smul : ∀ (r : ℝ) (x : Fin (2 * (N + 1)) → ℝ), linG (r • x) = (r : ℂ) • linG x := fun r x => by
    dsimp only [linG]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, smul_smul]
  have hT_b : ∀ m, stripTransferFerm N β * bOp m = ((Real.exp (γ m) : ℝ) : ℂ) • (bOp m * stripTransferFerm N β) := fun m => by
    have hc : stripTransferFerm N β * bOp m * stripTransferFermInv N β = ((Real.exp (γ m) : ℝ) : ℂ) • bOp m := by
      dsimp only [bOp]
      rw [Matrix.mul_smul, Matrix.smul_mul, hlinG_conj, hePlus_eig m, hlin_smul, smul_comm]
    calc stripTransferFerm N β * bOp m
        = (stripTransferFerm N β * bOp m) * (stripTransferFermInv N β * stripTransferFerm N β) := by
          rw [mul_eq_one_comm.mp (stripTransferFerm_mul_inv N β), Matrix.mul_one]
      _ = (stripTransferFerm N β * bOp m * stripTransferFermInv N β) * stripTransferFerm N β := by
          simp [Matrix.mul_assoc]
      _ = ((Real.exp (γ m) : ℝ) : ℂ) • (bOp m * stripTransferFerm N β) := by
          rw [hc, Matrix.smul_mul]
  have hT_bDag : ∀ m, stripTransferFerm N β * bDag m = ((Real.exp (-γ m) : ℝ) : ℂ) • (bDag m * stripTransferFerm N β) := fun m => by
    have hc : stripTransferFerm N β * bDag m * stripTransferFermInv N β = ((Real.exp (-γ m) : ℝ) : ℂ) • bDag m := by
      dsimp only [bDag]
      rw [Matrix.mul_smul, Matrix.smul_mul, hlinG_conj, heMinus_eig m, hlin_smul, smul_comm]
    calc stripTransferFerm N β * bDag m
        = (stripTransferFerm N β * bDag m) * (stripTransferFermInv N β * stripTransferFerm N β) := by
          rw [mul_eq_one_comm.mp (stripTransferFerm_mul_inv N β), Matrix.mul_one]
      _ = (stripTransferFerm N β * bDag m * stripTransferFermInv N β) * stripTransferFerm N β := by
          simp [Matrix.mul_assoc]
      _ = ((Real.exp (-γ m) : ℝ) : ℂ) • (bDag m * stripTransferFerm N β) := by
          rw [hc, Matrix.smul_mul]
  have hP_bDag : ∀ m, spinFlip N * bDag m = -(bDag m * spinFlip N) := fun m => by
    dsimp only [bDag]; rw [Matrix.mul_smul, hlinG_P, Matrix.smul_mul, smul_neg]
  -- Step 3: Number operators, Fock projectors `Π_S`, `Tr(Π_∅) = 1`, unique vacuum `|Ω⟩`
  let numOp : Fin (N + 1) → Matrix (SpinCfg N) (SpinCfg N) ℂ := fun m => bDag m * bOp m
  have hnum_H : ∀ m, (numOp m)ᴴ = numOp m := fun m => by
    dsimp only [numOp]; rw [Matrix.conjTranspose_mul, hb_H, hbDag_H]
  have hnum_sq : ∀ m, numOp m * numOp m = numOp m := fun m => by
    dsimp only [numOp]
    have hbd : bOp m * bDag m = 1 - bDag m * bOp m := by
      have h := hCAR_bd m m; rw [if_pos rfl] at h
      exact eq_sub_of_add_eq h
    calc (bDag m * bOp m) * (bDag m * bOp m)
        = bDag m * (bOp m * bDag m) * bOp m := by simp [Matrix.mul_assoc]
      _ = bDag m * (1 - bDag m * bOp m) * bOp m := by rw [hbd]
      _ = bDag m * bOp m - (bDag m * bDag m) * (bOp m * bOp m) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = bDag m * bOp m := by rw [hbDag_sq, Matrix.zero_mul, sub_zero]
  have hnum_comm : ∀ m n, numOp m * numOp n = numOp n * numOp m := fun m n => by
    by_cases h : m = n
    · subst h; rfl
    · dsimp only [numOp]
      have c1 : bOp m * bDag n = -(bDag n * bOp m) :=
        eq_neg_of_add_eq_zero_left (by simpa [h] using hCAR_bd m n)
      have c2 : bOp m * bOp n = -(bOp n * bOp m) := eq_neg_of_add_eq_zero_left (hCAR_bb m n)
      have c3 : bDag m * bDag n = -(bDag n * bDag m) := eq_neg_of_add_eq_zero_left (hCAR_dd m n)
      have c4 : bDag m * bOp n = -(bOp n * bDag m) :=
        eq_neg_of_add_eq_zero_right (by simpa [Ne.symm h] using hCAR_bd n m)
      calc (bDag m * bOp m) * (bDag n * bOp n)
          = bDag m * (bOp m * bDag n) * bOp n := by simp [Matrix.mul_assoc]
        _ = -(bDag m * bDag n) * (bOp m * bOp n) := by rw [c1]; simp [Matrix.mul_assoc]
        _ = -(-(bDag n * bDag m)) * (-(bOp n * bOp m)) := by rw [c3, c2]
        _ = -(bDag n * (bDag m * bOp n) * bOp m) := by simp [Matrix.mul_assoc]
        _ = -(bDag n * (-(bOp n * bDag m)) * bOp m) := by rw [c4]
        _ = (bDag n * bOp n) * (bDag m * bOp m) := by simp [Matrix.mul_assoc]
  have hnum_T : ∀ m, stripTransferFerm N β * numOp m = numOp m * stripTransferFerm N β := fun m => by
    dsimp only [numOp]
    rw [← Matrix.mul_assoc, hT_bDag m, Matrix.smul_mul, Matrix.mul_assoc, hT_b m,
      Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one, one_smul, Matrix.mul_assoc]
  have hnum_P : ∀ m, spinFlip N * numOp m = numOp m * spinFlip N := fun m => by
    dsimp only [numOp]
    have hPb : spinFlip N * bOp m = -(bOp m * spinFlip N) := by
      dsimp only [bOp]; rw [Matrix.mul_smul, hlinG_P, Matrix.smul_mul, smul_neg]
    rw [← Matrix.mul_assoc, hP_bDag, Matrix.neg_mul, Matrix.mul_assoc, hPb, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc]
  -- Fock projector `Π_S = ∏_m (if m ∈ S then n_m else 1 - n_m)`
  let modeProj : Finset (Fin (N + 1)) → Fin (N + 1) → Matrix (SpinCfg N) (SpinCfg N) ℂ :=
    fun S m => if m ∈ S then numOp m else 1 - numOp m
  have hmp_comm : ∀ S₁ S₂ m n, modeProj S₁ m * modeProj S₂ n = modeProj S₂ n * modeProj S₁ m := by
    intro S₁ S₂ m n
    dsimp only [modeProj]
    split_ifs <;> simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hnum_comm m n] <;> (try abel)
  let fockProj : Finset (Fin (N + 1)) → Matrix (SpinCfg N) (SpinCfg N) ℂ := fun S =>
    (List.finRange (N + 1)).foldl (fun acc m => acc * modeProj S m) 1
  -- Helper: `foldl` of commuting matrices over any list
  have hfold_comm : ∀ (f : Fin (N + 1) → Matrix (SpinCfg N) (SpinCfg N) ℂ) (M : Matrix (SpinCfg N) (SpinCfg N) ℂ)
      (l : List (Fin (N + 1))), (∀ m ∈ l, M * f m = f m * M) →
      M * (l.foldl (fun acc m => acc * f m) 1) = (l.foldl (fun acc m => acc * f m) 1) * M := by
    intro f M l hM
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l m ih =>
      rw [List.foldl_concat, ← Matrix.mul_assoc, ih (fun k hk => hM k (List.mem_append_left _ hk)),
        Matrix.mul_assoc, hM m (List.mem_append_right _ (List.mem_singleton_self m)), ← Matrix.mul_assoc]
  have hfock_sum : ∑ S : Finset (Fin (N + 1)), fockProj S = 1 := by
    have hgen : ∀ l : List (Fin (N + 1)), l.Nodup →
        (∑ S ∈ l.toFinset.powerset, l.foldl (fun acc m => acc * modeProj S m) 1) = 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l m ih =>
        intro hnd
        have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
        have hm_notin : m ∉ l := fun hm =>
          (List.nodup_append.mp hnd).2.2 m hm m (List.mem_singleton_self m) rfl
        have hm_fin : m ∉ l.toFinset := by simpa using hm_notin
        have hto : (l ++ [m]).toFinset = insert m l.toFinset := by
          ext x; simp [or_comm]
        rw [hto, Finset.powerset_insert, Finset.sum_union]
        · have h1 : ∑ S ∈ l.toFinset.powerset,
              (l ++ [m]).foldl (fun acc x => acc * modeProj S x) 1 =
              (∑ S ∈ l.toFinset.powerset, l.foldl (fun acc x => acc * modeProj S x) 1) * (1 - numOp m) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun S hS => ?_
            have hmS : m ∉ S := fun h => hm_fin (Finset.mem_powerset.mp hS h)
            rw [List.foldl_concat]; simp [modeProj, hmS]
          have h2 : ∑ S ∈ l.toFinset.powerset.image (insert m),
              (l ++ [m]).foldl (fun acc x => acc * modeProj S x) 1 =
              (∑ S ∈ l.toFinset.powerset, l.foldl (fun acc x => acc * modeProj S x) 1) * numOp m := by
            rw [Finset.sum_image, Finset.sum_mul]
            · refine Finset.sum_congr rfl fun S hS => ?_
              have hfold_eq : l.foldl (fun acc x => acc * modeProj (insert m S) x) 1 =
                  l.foldl (fun acc x => acc * modeProj S x) 1 := by
                have hc : ∀ l' : List (Fin (N + 1)), m ∉ l' →
                    ∀ init, l'.foldl (fun acc x => acc * modeProj (insert m S) x) init =
                      l'.foldl (fun acc x => acc * modeProj S x) init := by
                  intro l' hml'
                  induction l' with
                  | nil => intro _; rfl
                  | cons a t iht =>
                    intro init
                    have hma : a ≠ m := fun h => hml' (by simp [h])
                    have hmt : m ∉ t := fun h => hml' (by simp [h])
                    have ha_eq : modeProj (insert m S) a = modeProj S a := by simp [modeProj, hma]
                    simp only [List.foldl_cons, ha_eq]
                    exact iht hmt _
                exact hc l hm_notin 1
              rw [List.foldl_concat, hfold_eq]; simp [modeProj]
            · intro S₁ hS₁ S₂ hS₂ heq
              have h1 : m ∉ S₁ := fun h => hm_fin (Finset.mem_powerset.mp hS₁ h)
              have h2 : m ∉ S₂ := fun h => hm_fin (Finset.mem_powerset.mp hS₂ h)
              have := congrArg (Finset.erase · m) heq
              rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
          rw [h1, h2, ih hnd_l, Matrix.one_mul, Matrix.one_mul, sub_add_cancel]
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
          exact hm_fin (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self m T))
    have hto : (List.finRange (N + 1)).toFinset = Finset.univ := by
      ext x; simp [List.mem_finRange]
    have hpow : (Finset.univ : Finset (Fin (N + 1))).powerset = Finset.univ := by
      ext S; simp
    have h := hgen (List.finRange (N + 1)) (List.nodup_finRange _)
    rw [hto, hpow] at h
    exact h
  -- `bDag m * fockProj S * bOp m = fockProj (insert m S)` when `m ∉ S`, giving `Tr(fockProj S) = Tr(fockProj ∅)`!
  have htr_fock_eq : ∀ S : Finset (Fin (N + 1)), Matrix.trace (fockProj S) = Matrix.trace (fockProj ∅) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert m S hmS ih =>
      -- Show `bDag m * fockProj S * bOp m = fockProj (insert m S)`
      have hcomm_b : ∀ x : Fin (N + 1), x ≠ m →
          bDag m * modeProj S x = modeProj S x * bDag m := by
        intro x hxm
        have c1 : bDag m * bDag x = -(bDag x * bDag m) := eq_neg_of_add_eq_zero_left (hCAR_dd m x)
        have c2 : bDag m * bOp x = -(bOp x * bDag m) :=
          eq_neg_of_add_eq_zero_right (by simpa [hxm] using hCAR_bd x m)
        have hbn : bDag m * numOp x = numOp x * bDag m := by
          dsimp only [numOp]
          calc bDag m * (bDag x * bOp x) = (bDag m * bDag x) * bOp x := by simp [Matrix.mul_assoc]
            _ = (-(bDag x * bDag m)) * bOp x := by rw [c1]
            _ = -(bDag x * (bDag m * bOp x)) := by simp [Matrix.mul_assoc]
            _ = -(bDag x * (-(bOp x * bDag m))) := by rw [c2]
            _ = (bDag x * bOp x) * bDag m := by simp [Matrix.mul_assoc]
        dsimp only [modeProj]
        split_ifs
        · exact hbn
        · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hbn]
      have hstep_proj : bDag m * fockProj S * bOp m = fockProj (insert m S) := by
        have hgen : ∀ l : List (Fin (N + 1)), l.Nodup → m ∈ l →
            bDag m * (l.foldl (fun acc x => acc * modeProj S x) 1) * bOp m =
            l.foldl (fun acc x => acc * modeProj (insert m S) x) 1 := by
          intro l
          induction l using List.reverseRecOn with
          | nil => intro _ h; simp at h
          | append_singleton l x ih_l =>
            intro hnd hmem
            have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
            have hx_notin : x ∉ l := fun h =>
              (List.nodup_append.mp hnd).2.2 x h x (List.mem_singleton_self x) rfl
            rw [List.foldl_concat, List.foldl_concat]
            by_cases hxm : x = m
            · subst hxm
              have hl_eq : l.foldl (fun acc y => acc * modeProj (insert x S) y) 1 =
                  l.foldl (fun acc y => acc * modeProj S y) 1 := by
                have hc : ∀ l' : List (Fin (N + 1)), x ∉ l' → ∀ init,
                    l'.foldl (fun acc y => acc * modeProj (insert x S) y) init =
                    l'.foldl (fun acc y => acc * modeProj S y) init := by
                  intro l' hxl'; induction l' with
                  | nil => intro _; rfl
                  | cons a t iht =>
                    intro init
                    have hax : a ≠ x := fun h => hxl' (by simp [h])
                    have hxt : x ∉ t := fun h => hxl' (by simp [h])
                    have ha_eq : modeProj (insert x S) a = modeProj S a := by simp [modeProj, hax]
                    simp only [List.foldl_cons, ha_eq]
                    exact iht hxt _
                exact hc l hx_notin 1
              have hcomm_l : bDag x * (l.foldl (fun acc y => acc * modeProj S y) 1) =
                  (l.foldl (fun acc y => acc * modeProj S y) 1) * bDag x :=
                hfold_comm (modeProj S) (bDag x) l fun y hy => hcomm_b y (fun h => hx_notin (h ▸ hy))
              have hmid : bDag x * (1 - numOp x) * bOp x = numOp x := by
                dsimp only [numOp]
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (bDag x) (bDag x), hbDag_sq, Matrix.zero_mul, sub_zero]
              rw [hl_eq, ← Matrix.mul_assoc, hcomm_l, Matrix.mul_assoc, Matrix.mul_assoc,
                show modeProj S x = 1 - numOp x by simp [modeProj, hmS],
                show modeProj (insert x S) x = numOp x by simp [modeProj],
                ← Matrix.mul_assoc (bDag x), hmid]
            · have hm_l : m ∈ l := by
                rcases List.mem_append.mp hmem with h | h
                · exact h
                · exact absurd (List.mem_singleton.mp h).symm hxm
              have hcomm_op : modeProj S x * bOp m = bOp m * modeProj S x := by
                have hc := congrArg Matrix.conjTranspose (hcomm_b x hxm)
                have hmpH : (modeProj S x)ᴴ = modeProj S x := by
                  dsimp only [modeProj]; split_ifs
                  · exact hnum_H x
                  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hnum_H x]
                rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hmpH, hbDag_H] at hc
                exact hc
              rw [show modeProj (insert m S) x = modeProj S x by simp [modeProj, hxm]]
              calc bDag m * (l.foldl (fun acc y => acc * modeProj S y) 1 * modeProj S x) * bOp m
                  = (bDag m * l.foldl (fun acc y => acc * modeProj S y) 1) * (modeProj S x * bOp m) := by
                    simp [Matrix.mul_assoc]
                _ = (bDag m * l.foldl (fun acc y => acc * modeProj S y) 1 * bOp m) * modeProj S x := by
                    rw [hcomm_op]; simp [Matrix.mul_assoc]
                _ = l.foldl (fun acc y => acc * modeProj (insert m S) y) 1 * modeProj S x := by
                    rw [ih_l hnd_l hm_l]
        exact hgen (List.finRange (N + 1)) (List.nodup_finRange _) (List.mem_finRange m)
      have hbd_fock : (1 - numOp m) * fockProj S = fockProj S := by
        have hgen : ∀ l : List (Fin (N + 1)), m ∈ l →
            (1 - numOp m) * (l.foldl (fun acc x => acc * modeProj S x) 1) =
            l.foldl (fun acc x => acc * modeProj S x) 1 := by
          intro l; induction l using List.reverseRecOn with
          | nil => intro h; simp at h
          | append_singleton l x ih_l =>
            intro hmem
            rw [List.foldl_concat]
            by_cases hxm : x = m
            · subst hxm
              have hcomm := hfold_comm (modeProj S) (1 - numOp x) l fun y _ => by
                have := hmp_comm ∅ S x y; simpa [modeProj] using this
              have hsq : (1 - numOp x) * (1 - numOp x) = 1 - numOp x := by
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hnum_sq x]
                abel
              rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
                show modeProj S x = 1 - numOp x by simp [modeProj, hmS], hsq]
            · have hm_l : m ∈ l := by
                rcases List.mem_append.mp hmem with h | h
                · exact h
                · exact absurd (List.mem_singleton.mp h).symm hxm
              rw [← Matrix.mul_assoc, ih_l hm_l]
        exact hgen (List.finRange (N + 1)) (List.mem_finRange m)
      have hbd_eq : bOp m * bDag m = 1 - numOp m := by
        have h := hCAR_bd m m; rw [if_pos rfl] at h; exact eq_sub_of_add_eq h
      calc Matrix.trace (fockProj (insert m S))
          = Matrix.trace (bDag m * fockProj S * bOp m) := by rw [hstep_proj]
        _ = Matrix.trace (bOp m * (bDag m * fockProj S)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((bOp m * bDag m) * fockProj S) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((1 - numOp m) * fockProj S) := by rw [hbd_eq]
        _ = Matrix.trace (fockProj S) := by rw [hbd_fock]
        _ = Matrix.trace (fockProj ∅) := ih
  have htr_vac : Matrix.trace (fockProj ∅) = 1 := by
    have hsum_tr := congrArg Matrix.trace hfock_sum
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum_tr
    simp_rw [htr_fock_eq] at hsum_tr
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hsum_tr
    have hpow_ne : ((2 ^ (N + 1) : ℕ) : ℂ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpow_ne (by simpa [Nat.cast_pow] using hsum_tr)
  -- `fockProj ∅` is Hermitian and idempotent!
  have hfock0_H : (fockProj ∅)ᴴ = fockProj ∅ :=
    foldl_conjTranspose_comm (modeProj ∅)
      (fun m => by simp [modeProj, Matrix.conjTranspose_sub, hnum_H m])
      (fun m n => hmp_comm ∅ ∅ m n) _
  have hfock0_sq : fockProj ∅ * fockProj ∅ = fockProj ∅ := by
    have hgen : ∀ l : List (Fin (N + 1)),
        (l.foldl (fun acc m => acc * modeProj ∅ m) 1) *
        (l.foldl (fun acc m => acc * modeProj ∅ m) 1) =
        l.foldl (fun acc m => acc * modeProj ∅ m) 1 := by
      intro l; induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l m ih =>
        rw [List.foldl_concat]
        have hcomm := hfold_comm (modeProj ∅) (modeProj ∅ m) l fun y _ => hmp_comm ∅ ∅ m y
        have hsq : modeProj ∅ m * modeProj ∅ m = modeProj ∅ m := by
          simp only [modeProj, Finset.notMem_empty, ↓reduceIte, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, hnum_sq m]; abel
        calc (l.foldl (fun acc y => acc * modeProj ∅ y) 1 * modeProj ∅ m) *
              (l.foldl (fun acc y => acc * modeProj ∅ y) 1 * modeProj ∅ m)
            = l.foldl (fun acc y => acc * modeProj ∅ y) 1 *
              (modeProj ∅ m * l.foldl (fun acc y => acc * modeProj ∅ y) 1) * modeProj ∅ m := by
              simp [Matrix.mul_assoc]
          _ = (l.foldl (fun acc y => acc * modeProj ∅ y) 1 *
              l.foldl (fun acc y => acc * modeProj ∅ y) 1) * (modeProj ∅ m * modeProj ∅ m) := by
              rw [hcomm]; simp [Matrix.mul_assoc]
          _ = l.foldl (fun acc y => acc * modeProj ∅ y) 1 * modeProj ∅ m := by rw [ih, hsq]
    exact hgen (List.finRange (N + 1))
  -- Construct the unique unit vacuum vector `Ω : SpinCfg N → ℂ`!
  have hex_diag : ∃ σ0 : SpinCfg N, fockProj ∅ σ0 σ0 ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : Matrix.trace (fockProj ∅) = 0 := by
      rw [Matrix.trace]; exact Finset.sum_eq_zero fun σ _ => hall σ
    rw [htr_vac] at h0; exact one_ne_zero h0
  obtain ⟨σ0, hσ0_ne⟩ := hex_diag
  have hdiag_norm : fockProj ∅ σ0 σ0 =
      ((∑ τ : SpinCfg N, Complex.normSq (fockProj ∅ τ σ0) : ℝ) : ℂ) := by
    have hsq_e := congrFun (congrFun (by rw [hfock0_H, hfock0_sq] : (fockProj ∅)ᴴ * fockProj ∅ = fockProj ∅) σ0) σ0
    rw [← hsq_e, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def]
    rw [mul_comm, Complex.mul_conj]
  have hnorm_pos : 0 < ∑ τ : SpinCfg N, Complex.normSq (fockProj ∅ τ σ0) := by
    have hnn : 0 ≤ ∑ τ : SpinCfg N, Complex.normSq (fockProj ∅ τ σ0) :=
      Finset.sum_nonneg fun τ _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => hσ0_ne ?_
    rw [hdiag_norm, ← h0, Complex.ofReal_zero]
  let Ω : SpinCfg N → ℂ := fun τ =>
    ((1 / Real.sqrt (∑ ρ : SpinCfg N, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * fockProj ∅ τ σ0
  have hΩ_norm : ∑ τ : SpinCfg N, star (Ω τ) * Ω τ = 1 := by
    dsimp only [Ω]
    have hc : ∑ τ : SpinCfg N, star (((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * fockProj ∅ τ σ0) *
        (((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * fockProj ∅ τ σ0) =
        (((1 / (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ)) *
          ∑ τ : SpinCfg N, (Complex.normSq (fockProj ∅ τ σ0) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hsq : ((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) *
          ((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) =
          ((1 / (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hnorm_pos.le]
      have hcnj : (starRingEnd ℂ) (fockProj ∅ τ σ0) * fockProj ∅ τ σ0 =
          (Complex.normSq (fockProj ∅ τ σ0) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      calc ((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * (starRingEnd ℂ) (fockProj ∅ τ σ0) *
            (((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * fockProj ∅ τ σ0)
          = (((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) *
              ((1 / Real.sqrt (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (fockProj ∅ τ σ0) * fockProj ∅ τ σ0) := by ring
        _ = ((1 / (∑ ρ, Complex.normSq (fockProj ∅ ρ σ0)) : ℝ) : ℂ) * (Complex.normSq (fockProj ∅ τ σ0) : ℂ) := by
            rw [hsq, hcnj]
    rw [hc, ← Complex.ofReal_sum, ← Complex.ofReal_mul, one_div_mul_cancel hnorm_pos.ne', Complex.ofReal_one]
  have hΩ_fock0 : (fockProj ∅).mulVec Ω = Ω := by
    ext τ
    simp only [Matrix.mulVec, dotProduct, Ω]
    have hmul : ∑ ρ : SpinCfg N, fockProj ∅ τ ρ *
        (((1 / Real.sqrt (∑ x, Complex.normSq (fockProj ∅ x σ0)) : ℝ) : ℂ) * fockProj ∅ ρ σ0) =
        ((1 / Real.sqrt (∑ x, Complex.normSq (fockProj ∅ x σ0)) : ℝ) : ℂ) *
        (fockProj ∅ * fockProj ∅) τ σ0 := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hmul, hfock0_sq]
  -- Rank-1 identity: `fockProj ∅ = |Ω⟩⟨Ω|`!
  have hfock0_rank1 : fockProj ∅ = Matrix.of fun σ τ => Ω σ * star (Ω τ) := by
    set PΩ : Matrix (SpinCfg N) (SpinCfg N) ℂ := Matrix.of fun σ τ => Ω σ * star (Ω τ)
    have hPΩ_H : PΩᴴ = PΩ := by
      ext σ τ; simp [PΩ, Matrix.conjTranspose_apply, mul_comm]
    have hPΩ_sq : PΩ * PΩ = PΩ := by
      ext σ τ
      simp only [Matrix.mul_apply, PΩ, Matrix.of_apply]
      calc ∑ ρ : SpinCfg N, Ω σ * star (Ω ρ) * (Ω ρ * star (Ω τ))
          = Ω σ * (∑ ρ : SpinCfg N, star (Ω ρ) * Ω ρ) * star (Ω τ) := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ρ _ => by ring
        _ = Ω σ * star (Ω τ) := by rw [hΩ_norm, mul_one]
    have hfP : fockProj ∅ * PΩ = PΩ := by
      ext σ τ
      simp only [Matrix.mul_apply, PΩ, Matrix.of_apply]
      calc ∑ ρ : SpinCfg N, fockProj ∅ σ ρ * (Ω ρ * star (Ω τ))
          = ((fockProj ∅).mulVec Ω σ) * star (Ω τ) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => by ring
        _ = Ω σ * star (Ω τ) := by rw [hΩ_fock0]
    have hPf : PΩ * fockProj ∅ = PΩ := by
      have hc := congrArg Matrix.conjTranspose hfP
      rwa [Matrix.conjTranspose_mul, hPΩ_H, hfock0_H] at hc
    set Q := fockProj ∅ - PΩ
    have hQ_H : Qᴴ = Q := by dsimp only [Q]; rw [Matrix.conjTranspose_sub, hfock0_H, hPΩ_H]
    have hQ_sq : Q * Q = Q := by
      dsimp only [Q]; simp only [Matrix.sub_mul, Matrix.mul_sub, hfock0_sq, hfP, hPf, hPΩ_sq]; abel
    have htr_PΩ : Matrix.trace PΩ = 1 := by
      rw [Matrix.trace]
      calc ∑ σ : SpinCfg N, Ω σ * star (Ω σ)
          = ∑ σ : SpinCfg N, star (Ω σ) * Ω σ := Finset.sum_congr rfl fun σ _ => mul_comm _ _
        _ = 1 := hΩ_norm
    have htr_Q : Matrix.trace (Qᴴ * Q) = 0 := by
      rw [hQ_H, hQ_sq]; dsimp only [Q]; rw [Matrix.trace_sub, htr_vac, htr_PΩ, sub_self]
    have hsum_Q : (∑ σ : SpinCfg N, ∑ τ : SpinCfg N, Complex.normSq (Q τ σ)) = 0 := by
      have hc : ((∑ σ : SpinCfg N, ∑ τ : SpinCfg N, Complex.normSq (Q τ σ) : ℝ) : ℂ) = 0 := by
        rw [← htr_Q, Matrix.trace, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.star_def]
        rw [mul_comm, Complex.mul_conj]
      exact_mod_cast hc
    have hQ0 : Q = 0 := by
      ext τ σ
      have h1 : ∑ x : SpinCfg N, Complex.normSq (Q x σ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
          Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _).mp hsum_Q σ (Finset.mem_univ σ)
      have h2 : Complex.normSq (Q τ σ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ => Complex.normSq_nonneg _).mp h1 τ (Finset.mem_univ τ)
      exact Complex.normSq_eq_zero.mp h2
    exact sub_eq_zero.mp hQ0
  -- Inner-product helper `⟨v, A w⟩ = ⟨Aᴴ v, w⟩`
  have hdot_adj : ∀ (A : Matrix (SpinCfg N) (SpinCfg N) ℂ) (v w : SpinCfg N → ℂ),
      (∑ σ : SpinCfg N, star (v σ) * A.mulVec w σ) =
      ∑ σ : SpinCfg N, star (Aᴴ.mulVec v σ) * w σ := fun A v w => by
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum, star_sum,
      star_mul', star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine Finset.sum_congr rfl fun τ _ => by ring
  -- Any operator `M` commuting with `fockProj ∅` has `Ω` as an eigenvector!
  have hΩ_eig_of_comm : ∀ M : Matrix (SpinCfg N) (SpinCfg N) ℂ,
      M * fockProj ∅ = fockProj ∅ * M →
      M.mulVec Ω = (∑ σ : SpinCfg N, star (Ω σ) * M.mulVec Ω σ) • Ω := by
    intro M hM
    have h1 : M.mulVec Ω = (fockProj ∅).mulVec (M.mulVec Ω) := by
      calc M.mulVec Ω = M.mulVec ((fockProj ∅).mulVec Ω) := by rw [hΩ_fock0]
        _ = (M * fockProj ∅).mulVec Ω := Matrix.mulVec_mulVec _ _ _
        _ = (fockProj ∅ * M).mulVec Ω := by rw [hM]
        _ = (fockProj ∅).mulVec (M.mulVec Ω) := (Matrix.mulVec_mulVec _ _ _).symm
    conv_lhs => rw [h1, hfock0_rank1]
    ext σ
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ => by ring
  -- `bOp m *ᵥ Ω = 0` for all `m`
  have hb_Ω : ∀ m : Fin (N + 1), (bOp m).mulVec Ω = 0 := fun m => by
    have hnum_Ω : (numOp m).mulVec Ω = 0 := by
      have h0 : numOp m * fockProj ∅ = 0 := by
        have hgen : ∀ l : List (Fin (N + 1)), m ∈ l →
            numOp m * (l.foldl (fun acc x => acc * modeProj ∅ x) 1) = 0 := by
          intro l; induction l using List.reverseRecOn with
          | nil => intro h; simp at h
          | append_singleton l x ih =>
            intro hmem; rw [List.foldl_concat]
            by_cases hxm : x = m
            · subst hxm
              have hcomm := hfold_comm (modeProj ∅) (numOp x) l fun y _ => by
                have := hmp_comm {x} ∅ x y; simpa [modeProj] using this
              have hzero : numOp x * (1 - numOp x) = 0 := by
                rw [Matrix.mul_sub, Matrix.mul_one, hnum_sq x, sub_self]
              rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc,
                show modeProj ∅ x = 1 - numOp x by simp [modeProj], hzero, Matrix.mul_zero]
            · have hm_l : m ∈ l := by
                rcases List.mem_append.mp hmem with h | h; exact h; exact absurd (List.mem_singleton.mp h).symm hxm
              rw [← Matrix.mul_assoc, ih hm_l, Matrix.zero_mul]
        exact hgen (List.finRange (N + 1)) (List.mem_finRange m)
      rw [← hΩ_fock0, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
    have hnorm0 : ∑ σ : SpinCfg N, Complex.normSq ((bOp m).mulVec Ω σ) = 0 := by
      have hc : ((∑ σ : SpinCfg N, Complex.normSq ((bOp m).mulVec Ω σ) : ℝ) : ℂ) = 0 := by
        have hdot : (∑ σ : SpinCfg N, star ((bOp m).mulVec Ω σ) * (bOp m).mulVec Ω σ) =
            ∑ σ : SpinCfg N, star (Ω σ) * (numOp m).mulVec Ω σ := by
          have h1 := hdot_adj (bDag m) Ω ((bOp m).mulVec Ω)
          rw [hbDag_H m, Matrix.mulVec_mulVec] at h1
          exact h1.symm
        rw [hnum_Ω] at hdot
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hdot
        rw [← hdot, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Complex.star_def]; rw [mul_comm, Complex.mul_conj]
      exact_mod_cast hc
    ext σ
    have h1 : Complex.normSq ((bOp m).mulVec Ω σ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => Complex.normSq_nonneg _).mp hnorm0 σ (Finset.mem_univ σ)
    exact Complex.normSq_eq_zero.mp h1
  -- Vacuum eigenvalue `Λ₀ > 0` of `stripTransferFerm N β`!
  have hT_comm_fock0 : stripTransferFerm N β * fockProj ∅ = fockProj ∅ * stripTransferFerm N β :=
    hfold_comm (modeProj ∅) (stripTransferFerm N β) (List.finRange (N + 1)) fun m _ => by
      simp only [modeProj, Finset.notMem_empty, ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hnum_T m]
  set Rmat := stripV1 N (betaStar β / 2) * stripV2Ferm N (β / 2)
  obtain ⟨hgram, hRinv⟩ := stripTransferFerm_eq_gram N β
  let Λ₀ : ℝ := ∑ σ : SpinCfg N, Complex.normSq (Rmat.mulVec Ω σ)
  have hΛ₀_eq : (∑ σ : SpinCfg N, star (Ω σ) * (stripTransferFerm N β).mulVec Ω σ) = (Λ₀ : ℂ) := by
    rw [hgram]
    dsimp only [Λ₀]
    have h1 : (∑ σ : SpinCfg N, star (Ω σ) * (Rmatᴴ * Rmat).mulVec Ω σ) =
        ∑ σ : SpinCfg N, star (Rmat.mulVec Ω σ) * Rmat.mulVec Ω σ := by
      rw [← Matrix.mulVec_mulVec, hdot_adj Rmatᴴ Ω (Rmat.mulVec Ω), Matrix.conjTranspose_conjTranspose]
    rw [h1, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Complex.star_def]; rw [mul_comm, Complex.mul_conj]
  have hΛ₀_pos : 0 < Λ₀ := by
    have hnn : 0 ≤ Λ₀ := Finset.sum_nonneg fun σ _ => Complex.normSq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hRΩ : Rmat.mulVec Ω = 0 := by
      ext σ
      have h1 : Complex.normSq (Rmat.mulVec Ω σ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => Complex.normSq_nonneg _).mp h0.symm σ (Finset.mem_univ σ)
      exact Complex.normSq_eq_zero.mp h1
    have hΩ0 : Ω = 0 := by
      have hleft : (stripV2Ferm N (-(β / 2)) * stripV1 N (-(betaStar β / 2))) * Rmat = 1 :=
        mul_eq_one_comm.mp hRinv
      calc Ω = (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ).mulVec Ω := (Matrix.one_mulVec Ω).symm
        _ = ((stripV2Ferm N (-(β / 2)) * stripV1 N (-(betaStar β / 2))) * Rmat).mulVec Ω := by rw [hleft]
        _ = (stripV2Ferm N (-(β / 2)) * stripV1 N (-(betaStar β / 2))).mulVec (Rmat.mulVec Ω) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hRΩ, Matrix.mulVec_zero]
    rw [hΩ0] at hΩ_norm
    simp at hΩ_norm
  have hT_Ω : (stripTransferFerm N β).mulVec Ω = (Λ₀ : ℂ) • Ω := by
    rw [← hΛ₀_eq]; exact hΩ_eig_of_comm (stripTransferFerm N β) hT_comm_fock0
  -- Vacuum parity eigenvalue `s_Ω ∈ {+1, -1}` of `spinFlip N`
  have hP_comm_fock0 : spinFlip N * fockProj ∅ = fockProj ∅ * spinFlip N :=
    hfold_comm (modeProj ∅) (spinFlip N) (List.finRange (N + 1)) fun m _ => by
      simp only [modeProj, Finset.notMem_empty, ↓reduceIte, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hnum_P m]
  set sΩ : ℂ := ∑ σ : SpinCfg N, star (Ω σ) * (spinFlip N).mulVec Ω σ
  have hP_Ω : (spinFlip N).mulVec Ω = sΩ • Ω := hΩ_eig_of_comm (spinFlip N) hP_comm_fock0
  have hsΩ_sq : sΩ ^ 2 = 1 := by
    have h1 : ((spinFlip N * spinFlip N).mulVec Ω) = (sΩ * sΩ) • Ω := by
      rw [← Matrix.mulVec_mulVec, hP_Ω, Matrix.mulVec_smul, hP_Ω, smul_smul]
    rw [spinFlip_sq, Matrix.one_mulVec] at h1
    have hdot := congrArg (fun v : SpinCfg N → ℂ => ∑ σ : SpinCfg N, star (Ω σ) * v σ) h1
    simp only [Pi.smul_apply, smul_eq_mul] at hdot
    have hfactor : ∑ σ : SpinCfg N, star (Ω σ) * (sΩ * sΩ * Ω σ) =
        (sΩ * sΩ) * ∑ σ : SpinCfg N, star (Ω σ) * Ω σ := by
      calc ∑ σ : SpinCfg N, star (Ω σ) * (sΩ * sΩ * Ω σ)
          = ∑ σ : SpinCfg N, (sΩ * sΩ) * (star (Ω σ) * Ω σ) :=
            Finset.sum_congr rfl fun σ _ => by ring
        _ = (sΩ * sΩ) * ∑ σ : SpinCfg N, star (Ω σ) * Ω σ := (Finset.mul_sum _ _ _).symm
    rw [hfactor, hΩ_norm, mul_one] at hdot
    rw [sq]; exact hdot.symm
  -- Step 4: Build orthonormal Fock basis `{fockState S}` on `H_{N+1}`
  let fockState : Finset (Fin (N + 1)) → SpinCfg N → ℂ := fun S =>
    (S.sort (· ≤ ·)).foldr (fun m v => (bDag m).mulVec v) Ω
  -- `bDag` action on `fockState`: eigenvectors of `stripTransferFerm`, `spinFlip`, and `numOp`!
  have hfock_T_eig : ∀ S : Finset (Fin (N + 1)),
      (stripTransferFerm N β).mulVec (fockState S) =
        ((Λ₀ * Real.exp (-(∑ m ∈ S, γ m)) : ℝ) : ℂ) • fockState S := by
    intro S
    have hgen : ∀ l : List (Fin (N + 1)),
        (stripTransferFerm N β).mulVec (l.foldr (fun m v => (bDag m).mulVec v) Ω) =
        ((Λ₀ * Real.exp (-(l.map γ).sum) : ℝ) : ℂ) • (l.foldr (fun m v => (bDag m).mulVec v) Ω) := by
      intro l; induction l with
      | nil => simp [hT_Ω]
      | cons m t ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        rw [Matrix.mulVec_mulVec, hT_bDag m, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_smul, smul_smul, ← Complex.ofReal_mul]
        congr 2
        rw [neg_add, Real.exp_add]; ring
    have h := hgen (S.sort (· ≤ ·))
    have hsum : ((S.sort (· ≤ ·)).map γ).sum = ∑ m ∈ S, γ m := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
      have hperm : (S.sort (· ≤ ·)).Perm S.toList :=
        (List.perm_ext_iff_of_nodup (S.sort_nodup _) (Finset.nodup_toList S)).mpr fun x => by simp
      exact (hperm.map γ).sum_eq
    simpa [fockState, hsum] using h
  have hfock_P_eig : ∀ S : Finset (Fin (N + 1)),
      (spinFlip N).mulVec (fockState S) = (sΩ * (-1 : ℂ) ^ S.card) • fockState S := by
    intro S
    have hgen : ∀ l : List (Fin (N + 1)),
        (spinFlip N).mulVec (l.foldr (fun m v => (bDag m).mulVec v) Ω) =
        (sΩ * (-1 : ℂ) ^ l.length) • (l.foldr (fun m v => (bDag m).mulVec v) Ω) := by
      intro l; induction l with
      | nil => simp [hP_Ω]
      | cons m t ih =>
        simp only [List.foldr_cons, List.length_cons, pow_succ]
        rw [Matrix.mulVec_mulVec, hP_bDag m, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_smul, ← neg_smul]
        congr 1; ring
    have h := hgen (S.sort (· ≤ ·))
    simpa [fockState, S.length_sort] using h
  have hfock_num_eig : ∀ (S : Finset (Fin (N + 1))) (m : Fin (N + 1)),
      (numOp m).mulVec (fockState S) = (if m ∈ S then (1 : ℂ) else 0) • fockState S := by
    intro S m
    have hcomm_n : ∀ x : Fin (N + 1), x ≠ m → numOp m * bDag x = bDag x * numOp m := by
      intro x hxm
      have c1 : bOp m * bDag x = -(bDag x * bOp m) :=
        eq_neg_of_add_eq_zero_left (by simpa [Ne.symm hxm] using hCAR_bd m x)
      have c2 : bDag m * bDag x = -(bDag x * bDag m) := eq_neg_of_add_eq_zero_left (hCAR_dd m x)
      dsimp only [numOp]
      calc (bDag m * bOp m) * bDag x = bDag m * (bOp m * bDag x) := by simp [Matrix.mul_assoc]
        _ = -(bDag m * bDag x) * bOp m := by rw [c1]; simp [Matrix.mul_assoc]
        _ = -(-(bDag x * bDag m)) * bOp m := by rw [c2]
        _ = bDag x * (bDag m * bOp m) := by simp [Matrix.mul_assoc]
    have hsame_n : numOp m * bDag m = bDag m := by
      dsimp only [numOp]
      have hbd : bOp m * bDag m = 1 - bDag m * bOp m := by
        have h := hCAR_bd m m; rw [if_pos rfl] at h; exact eq_sub_of_add_eq h
      calc (bDag m * bOp m) * bDag m = bDag m * (bOp m * bDag m) := by simp [Matrix.mul_assoc]
        _ = bDag m * (1 - bDag m * bOp m) := by rw [hbd]
        _ = bDag m - (bDag m * bDag m) * bOp m := by simp [Matrix.mul_sub, Matrix.mul_assoc]
        _ = bDag m := by rw [hbDag_sq, Matrix.zero_mul, sub_zero]
    have hgen : ∀ l : List (Fin (N + 1)), l.Nodup →
        (numOp m).mulVec (l.foldr (fun x v => (bDag x).mulVec v) Ω) =
        (if m ∈ l then (1 : ℂ) else 0) • (l.foldr (fun x v => (bDag x).mulVec v) Ω) := by
      intro l; induction l with
      | nil =>
        intro _; simp only [List.foldr_nil, List.not_mem_nil, ↓reduceIte, zero_smul]
        dsimp only [numOp]; rw [← Matrix.mulVec_mulVec, hb_Ω m, Matrix.mulVec_zero]
      | cons x t ih =>
        intro hnd
        have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
        simp only [List.foldr_cons, List.mem_cons]
        by_cases hmx : m = x
        · subst hmx
          rw [if_pos (Or.inl rfl), one_smul, Matrix.mulVec_mulVec, hsame_n]
        · rw [Matrix.mulVec_mulVec, hcomm_n x (Ne.symm hmx), ← Matrix.mulVec_mulVec, ih hnd_t,
            Matrix.mulVec_smul]
          simp [hmx]
    have h := hgen (S.sort (· ≤ ·)) (S.sort_nodup _)
    simpa [fockState] using h
  -- Orthonormality of `{fockState S}`!
  have hfock_ortho : ∀ S₁ S₂ : Finset (Fin (N + 1)),
      (∑ σ : SpinCfg N, star (fockState S₁ σ) * fockState S₂ σ) = if S₁ = S₂ then 1 else 0 := by
    intro S₁ S₂
    by_cases hS : S₁ = S₂
    · subst hS; rw [if_pos rfl]
      have hgen : ∀ l : List (Fin (N + 1)), l.Nodup →
          (∑ σ : SpinCfg N, star ((l.foldr (fun m v => (bDag m).mulVec v) Ω) σ) *
            (l.foldr (fun m v => (bDag m).mulVec v) Ω) σ) = 1 := by
        intro l; induction l with
        | nil => intro _; exact hΩ_norm
        | cons m t ih =>
          intro hnd
          obtain ⟨hm_notin, hnd_t⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          set v := t.foldr (fun x w => (bDag x).mulVec w) Ω
          have hv_n : (numOp m).mulVec v = 0 := by
            have h1 := hfock_num_eig t.toFinset m
            -- Actually prove directly by `hgen`? Wait: `t` may not be sorted, so check `bOp m * v = 0` directly!
            have hcomm_b : ∀ l' : List (Fin (N + 1)), m ∉ l' →
                (bOp m).mulVec (l'.foldr (fun x w => (bDag x).mulVec w) Ω) = 0 := by
              intro l'; induction l' with
              | nil => intro _; exact hb_Ω m
              | cons y r ihr =>
                intro hmy
                have hne : m ≠ y := fun h => hmy (by simp [h])
                have hmr : m ∉ r := fun h => hmy (by simp [h])
                have hc : bOp m * bDag y = -(bDag y * bOp m) :=
                  eq_neg_of_add_eq_zero_left (by simpa [hne] using hCAR_bd m y)
                simp only [List.foldr_cons]
                rw [Matrix.mulVec_mulVec, hc, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ihr hmr,
                  Matrix.mulVec_zero, neg_zero]
            dsimp only [numOp]
            rw [← Matrix.mulVec_mulVec, hcomm_b t hm_notin, Matrix.mulVec_zero]
          have hbd_v : (bOp m * bDag m).mulVec v = v := by
            have hbd : bOp m * bDag m = 1 - numOp m := by
              have h := hCAR_bd m m; rw [if_pos rfl] at h; exact eq_sub_of_add_eq h
            rw [hbd, Matrix.sub_mulVec, Matrix.one_mulVec, hv_n, sub_zero]
          rw [hdot_adj (bDag m) ((bDag m).mulVec v) v, hbDag_H m, Matrix.mulVec_mulVec, hbd_v]
          -- Wait: `hdot_adj` moved `bDag m` from RIGHT to LEFT! Let's move from LEFT to RIGHT:
          -- Actually `hdot_adj` says `⟨w, A u⟩ = ⟨Aᴴ w, u⟩`, so we want `⟨(bDag m) v, (bDag m) v⟩ = ⟨v, (bOp m * bDag m) v⟩`!
          exact ih hnd_t
      -- Wait: check line above! `hdot_adj` applied to `A = bDag m`, `v_left = (bDag m).mulVec v`, `w_right = v` gives
      -- `⟨bDag v, bDag v⟩ = ⟨bOp bDag v, v⟩ = ⟨v, v⟩ = 1`! YES, that works directly!!
      exact hgen (S₁.sort (· ≤ ·)) (S₁.sort_nodup _)
    · rw [if_neg hS]
      have hdiff : ∃ m : Fin (N + 1), (m ∈ S₁ ∧ m ∉ S₂) ∨ (m ∉ S₁ ∧ m ∈ S₂) := by
        by_contra hall; push Not at hall
        apply hS; ext m; specialize hall m; tauto
      obtain ⟨m, hm⟩ := hdiff
      have hsym : (∑ σ : SpinCfg N, star ((numOp m).mulVec (fockState S₁) σ) * fockState S₂ σ) =
          ∑ σ : SpinCfg N, star (fockState S₁ σ) * (numOp m).mulVec (fockState S₂) σ := by
        rw [hdot_adj (numOp m) (fockState S₁) (fockState S₂), hnum_H m]
      rw [hfock_num_eig S₁ m, hfock_num_eig S₂ m] at hsym
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, h2, ↓reduceIte, one_smul, zero_smul, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero] at hsym
        exact hsym
      · simp only [h1, h2, ↓reduceIte, one_smul, zero_smul, Pi.zero_apply, star_zero, zero_mul,
          Finset.sum_const_zero] at hsym
        exact hsym.symm
  -- Completeness of `{fockState S}` on `H_{N+1}` via unitary matrix `U` (`Fintype.card (Finset (Fin (N+1))) = Fintype.card (SpinCfg N)`)!
  let eIdx : Finset (Fin (N + 1)) ≃ SpinCfg N :=
    { toFun := fun S j => decide (j ∈ S)
      invFun := fun σ => Finset.univ.filter fun j => σ j = true
      left_inv := fun S => by ext j; simp
      right_inv := fun σ => by ext j; simp }
  have hfock_complete : ∀ v : SpinCfg N → ℂ,
      v = ∑ S : Finset (Fin (N + 1)), (∑ σ : SpinCfg N, star (fockState S σ) * v σ) • fockState S := by
    let U : Matrix (SpinCfg N) (SpinCfg N) ℂ := Matrix.of fun a σ => star (fockState (eIdx.symm a) σ)
    have hUUH : U * Uᴴ = 1 := by
      ext a b
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
      have ho := hfock_ortho (eIdx.symm a) (eIdx.symm b)
      simp only [eIdx.symm.injective.eq_iff] at ho
      exact ho
    have hUHU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUH
    intro v
    have h1 : (Uᴴ * U).mulVec v = v := by rw [hUHU, Matrix.one_mulVec]
    ext τ
    have hτ := congrFun h1 τ
    rw [← Matrix.mulVec_mulVec] at hτ
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U, Matrix.of_apply, star_star] at hτ
    rw [← hτ, ← Equiv.sum_comp eIdx]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
    refine Finset.sum_congr rfl fun S _ => by ring
  -- Step 5: Compute `Tr(spinFlip N * stripTransferFerm N β)` in the Fock basis to prove `sΩ = 1`!
  have htr_fock : Matrix.trace (spinFlip N * stripTransferFerm N β) =
      sΩ * ((Λ₀ * ∏ m : Fin (N + 1), (1 - Real.exp (-γ m)) : ℝ) : ℂ) := by
    -- `Tr(A) = ∑ S, ⟨fockState S, A fockState S⟩`
    have htr_basis : ∀ A : Matrix (SpinCfg N) (SpinCfg N) ℂ,
        Matrix.trace A = ∑ S : Finset (Fin (N + 1)), ∑ σ : SpinCfg N, star (fockState S σ) * A.mulVec (fockState S) σ := by
      intro A
      let U : Matrix (SpinCfg N) (SpinCfg N) ℂ := Matrix.of fun a σ => star (fockState (eIdx.symm a) σ)
      have hUUH : U * Uᴴ = 1 := by
        ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
        have ho := hfock_ortho (eIdx.symm a) (eIdx.symm b)
        simpa [eIdx.symm.injective.eq_iff] using ho
      have hUHU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUH
      have htrU : Matrix.trace (U * A * Uᴴ) = Matrix.trace A := by
        rw [Matrix.trace_mul_cycle, hUHU, Matrix.one_mul]
      rw [← htrU, Matrix.trace, ← Equiv.sum_comp eIdx]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, U, Matrix.conjTranspose_apply, Matrix.of_apply,
        Equiv.symm_apply_apply, star_star, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      refine Finset.sum_congr rfl fun τ _ => by ring
    rw [htr_basis (spinFlip N * stripTransferFerm N β)]
    have hterm : ∀ S : Finset (Fin (N + 1)),
        (∑ σ : SpinCfg N, star (fockState S σ) * (spinFlip N * stripTransferFerm N β).mulVec (fockState S) σ) =
        sΩ * (Λ₀ : ℂ) * ∏ m ∈ S, ((-Real.exp (-γ m) : ℝ) : ℂ) := by
      intro S
      rw [← Matrix.mulVec_mulVec, hfock_T_eig S, Matrix.mulVec_smul, hfock_P_eig S, smul_smul]
      have hfactor : (∑ σ : SpinCfg N, star (fockState S σ) *
            (((Λ₀ * Real.exp (-∑ m ∈ S, γ m) : ℝ) : ℂ) * (sΩ * (-1 : ℂ) ^ S.card) * fockState S σ)) =
          ((Λ₀ * Real.exp (-∑ m ∈ S, γ m) : ℝ) : ℂ) * (sΩ * (-1 : ℂ) ^ S.card) *
            (∑ σ : SpinCfg N, star (fockState S σ) * fockState S σ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hfactor, hfock_ortho S S, if_pos rfl, mul_one]
      have hexp_prod : (Real.exp (-∑ m ∈ S, γ m) : ℂ) = ∏ m ∈ S, (Real.exp (-γ m) : ℂ) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum, Complex.ofReal_prod]
      have hprod_neg : ∏ m ∈ S, ((-Real.exp (-γ m) : ℝ) : ℂ) =
          (-1 : ℂ) ^ S.card * ∏ m ∈ S, (Real.exp (-γ m) : ℂ) := by
        have h1 : ∀ m ∈ S, ((-Real.exp (-γ m) : ℝ) : ℂ) = (-1 : ℂ) * (Real.exp (-γ m) : ℂ) := by
          intro m _; simp
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const]
      rw [Complex.ofReal_mul, hexp_prod, hprod_neg]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hprod_eq : ∑ S : Finset (Fin (N + 1)), ∏ m ∈ S, ((-Real.exp (-γ m) : ℝ) : ℂ) =
        ((∏ m : Fin (N + 1), (1 - Real.exp (-γ m)) : ℝ) : ℂ) := by
      have h1 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin (N + 1))))
        (f := fun m => ((-Real.exp (-γ m) : ℝ) : ℂ))
      rw [Finset.powerset_univ] at h1
      rw [← h1, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun m _ => ?_
      simp [sub_eq_add_neg]
    rw [hprod_eq, Complex.ofReal_mul, mul_assoc]
  have hsΩ_eq_one : sΩ = 1 := by
    have htr_exact := (stripTransferFerm_proj_and_trace N β).2
    rw [htr_fock] at htr_exact
    have hprod_pos : 0 < ∏ m : Fin (N + 1), (1 - Real.exp (-γ m)) :=
      Finset.prod_pos fun m _ => by
        have : Real.exp (-γ m) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hγ_pos m])
        linarith
    have hrhs_pos : 0 < Real.cosh (betaStar β) ^ N * (2 * Real.sinh β) ^ (N + 1) := by
      have hc_pos : 0 < Real.cosh (betaStar β) := Real.cosh_pos _
      have hs_pos : 0 < 2 * Real.sinh β := by linarith [Real.sinh_pos_iff.mpr hβ0]
      exact mul_pos (pow_pos hc_pos N) (pow_pos hs_pos (N + 1))
    have hdenom_pos : 0 < Λ₀ * ∏ m : Fin (N + 1), (1 - Real.exp (-γ m)) :=
      mul_pos hΛ₀_pos hprod_pos
    have hre := congrArg Complex.re htr_exact
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hs_re_pos : 0 < sΩ.re := by nlinarith
    have hs_pm : sΩ = 1 ∨ sΩ = -1 := sq_eq_one_iff.mp hsΩ_sq
    rcases hs_pm with h1 | hneg
    · exact h1
    · exfalso; rw [hneg] at hs_re_pos; simp at hs_re_pos; linarith
  -- Step 6: Pull back even-parity Fock states via `stripIso N` to `H_N = (Fin N → Bool) → ℂ`!
  let ψ : {S : Finset (Fin (N + 1)) // Even S.card} → (Fin N → Bool) → ℂ := fun S η =>
    ((Real.sqrt 2 : ℝ) : ℂ) * fockState S.val (pinSpin0 true η)
  obtain ⟨hIso_P, hIso_unitary, hIso_intertwine⟩ := stripIso_properties N β
  have hIso_ψ : ∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
      stripIso N (ψ S) = fockState S.val := by
    intro S
    have hP_even : (spinFlip N).mulVec (fockState S.val) = fockState S.val := by
      rw [hfock_P_eig S.val, hsΩ_eq_one, one_mul, S.property.neg_one_pow, one_smul]
    have hfl : ∀ σ : SpinCfg N, fockState S.val (flipAll σ) = fockState S.val σ := fun σ => by
      have hσ := congrFun hP_even σ
      simp only [Matrix.mulVec, dotProduct, spinFlip, monomialMat, Matrix.of_apply] at hσ
      rw [Finset.sum_eq_single (flipAll σ)] at hσ
      · simpa using hσ
      · intro τ _ hτ; simp [hτ]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hcancel : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
        Complex.ofReal_one]
    ext σ
    dsimp only [stripIso, ψ]
    cases h0 : σ ⟨0, Nat.zero_lt_succ N⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, ← mul_assoc, hcancel, one_mul]
      have hσ_fl : pinSpin0 true (fun j => !Fin.tail σ j) = flipAll σ := by
        ext i; cases i using Fin.cases with
        | zero =>
          change true = !σ ⟨0, Nat.zero_lt_succ N⟩
          rw [h0]; rfl
        | succ j => simp [pinSpin0, flipAll, Fin.tail]
      rw [hσ_fl, hfl σ]
    · simp only [↓reduceIte, ← mul_assoc, hcancel, one_mul]
      have hσ_eq : pinSpin0 true (Fin.tail σ) = σ := by
        ext i; cases i using Fin.cases with
        | zero => exact h0.symm
        | succ j => simp [pinSpin0, Fin.tail]
      rw [hσ_eq]
  have hIso_inj : Function.Injective (stripIso N) := fun φ₁ φ₂ h => by
    ext η
    have hη := congrFun h (pinSpin0 true η)
    simp only [stripIso, pinSpin0, Fin.cons_zero, ↓reduceIte, Fin.tail_cons] at hη
    have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).ne'
    exact mul_left_cancel₀ hne hη
  have hψ_eig : ∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
      (stripTransfer0 N β).mulVec (ψ S) =
        ((Λ₀ * Real.exp (-(∑ m ∈ S.val, γ m)) : ℝ) : ℂ) • ψ S := by
    intro S
    apply hIso_inj
    have hIso_smul : ∀ (c : ℂ) (φ : (Fin N → Bool) → ℂ), stripIso N (c • φ) = c • stripIso N φ := by
      intro c φ; ext σ; dsimp only [stripIso, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [← hIso_intertwine, hIso_smul, hIso_ψ S]
    have hPplus_f : (spinFlipProjPlus N).mulVec (fockState S.val) = fockState S.val := by
      have hP_even : (spinFlip N).mulVec (fockState S.val) = fockState S.val := by
        rw [hfock_P_eig S.val, hsΩ_eq_one, one_mul, S.property.neg_one_pow, one_smul]
      dsimp only [spinFlipProjPlus]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hP_even]
      ext σ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hagree := (stripTransferFerm_proj_and_trace N β).1
    calc (stripTransferTilde N β).mulVec (fockState S.val)
        = (stripTransferTilde N β).mulVec ((spinFlipProjPlus N).mulVec (fockState S.val)) := by
          rw [hPplus_f]
      _ = (stripTransferTilde N β * spinFlipProjPlus N).mulVec (fockState S.val) :=
          Matrix.mulVec_mulVec _ _ _
      _ = (stripTransferFerm N β * spinFlipProjPlus N).mulVec (fockState S.val) := by rw [← hagree]
      _ = (stripTransferFerm N β).mulVec ((spinFlipProjPlus N).mulVec (fockState S.val)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (stripTransferFerm N β).mulVec (fockState S.val) := by rw [hPplus_f]
      _ = ((Λ₀ * Real.exp (-(∑ m ∈ S.val, γ m)) : ℝ) : ℂ) • fockState S.val := hfock_T_eig S.val
  have hψ_ortho : ∀ S₁ S₂ : {S : Finset (Fin (N + 1)) // Even S.card},
      (∑ η : Fin N → Bool, star (ψ S₁ η) * ψ S₂ η) = if S₁ = S₂ then 1 else 0 := by
    intro S₁ S₂
    rw [← hIso_unitary (ψ S₁) (ψ S₂), hIso_ψ S₁, hIso_ψ S₂, hfock_ortho S₁.val S₂.val]
    by_cases h : S₁ = S₂
    · subst h; simp
    · have hval : S₁.val ≠ S₂.val := fun he => h (Subtype.ext he)
      simp [h, hval]
  have hψ_complete : ∀ v : (Fin N → Bool) → ℂ,
      v = ∑ S : {S : Finset (Fin (N + 1)) // Even S.card},
        (∑ η : Fin N → Bool, star (ψ S η) * v η) • ψ S := by
    intro v
    apply hIso_inj
    have hIso_sum : ∀ (s : Finset {S : Finset (Fin (N + 1)) // Even S.card})
        (f : {S : Finset (Fin (N + 1)) // Even S.card} → (Fin N → Bool) → ℂ),
        stripIso N (∑ i ∈ s, f i) = ∑ i ∈ s, stripIso N (f i) := by
      intro s f; ext σ
      simp only [stripIso, Finset.sum_apply]
      split_ifs <;> rw [Finset.mul_sum]
    have hIso_smul : ∀ (c : ℂ) (φ : (Fin N → Bool) → ℂ), stripIso N (c • φ) = c • stripIso N φ := by
      intro c φ; ext σ; dsimp only [stripIso, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rw [hIso_sum]
    simp_rw [hIso_smul, hIso_ψ]
    -- In `H_{N+1}`, `stripIso N v` lies in `{P_flip = +1}`, so all odd-`S` coefficients vanish!
    have hodd_zero : ∀ S : Finset (Fin (N + 1)), ¬Even S.card →
        (∑ σ : SpinCfg N, star (fockState S σ) * stripIso N v σ) = 0 := by
      intro S hodd
      have hP_odd : (spinFlip N).mulVec (fockState S) = -(fockState S) := by
        rw [hfock_P_eig S, hsΩ_eq_one, one_mul, (Nat.not_even_iff_odd.mp hodd).neg_one_pow,
          neg_one_smul]
      have h1 : (∑ σ : SpinCfg N, star (fockState S σ) * stripIso N v σ) =
          ∑ σ : SpinCfg N, star (fockState S σ) * (spinFlip N).mulVec (stripIso N v) σ := by
        rw [hIso_P v]
      rw [hdot_adj (spinFlip N) (fockState S) (stripIso N v), spinFlip_conjTranspose, hP_odd] at h1
      simp only [Pi.neg_apply, star_neg, neg_mul, Finset.sum_neg_distrib] at h1
      exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * _ = 0)).resolve_left (by norm_num)
    have hcoeff : ∀ S : {S : Finset (Fin (N + 1)) // Even S.card},
        (∑ η : Fin N → Bool, star (ψ S η) * v η) =
        ∑ σ : SpinCfg N, star (fockState S.val σ) * stripIso N v σ := fun S => by
      rw [← hIso_unitary (ψ S) v, hIso_ψ S]
    simp_rw [hcoeff]
    have hcomp := hfock_complete (stripIso N v)
    conv_lhs => rw [hcomp]
    symm
    have hsub : (∑ S : {S : Finset (Fin (N + 1)) // Even S.card},
          (∑ σ : SpinCfg N, star (fockState S.val σ) * stripIso N v σ) • fockState S.val) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (N + 1)) => Even S.card),
          (∑ σ : SpinCfg N, star (fockState S σ) * stripIso N v σ) • fockState S := by
      refine Finset.sum_bij (fun S _ => S.val) ?_ ?_ ?_ ?_
      · intro S _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.property⟩
      · intro S₁ _ S₂ _ h; exact Subtype.ext h
      · intro S hS; exact ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩
      · intro S _; rfl
    rw [hsub]
    exact Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun S _ hnot => by
      have hodd : ¬Even S.card := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
      rw [hodd_zero S hodd, zero_smul]
  -- Step 7: Spectral gap `4 (β - β^*) < γ 0 + γ 1`
  have hgap : 4 * (β - betaStar β) < γ ⟨0, Nat.zero_lt_succ N⟩ + γ ⟨1, by omega⟩ := by
    have h0 := hγ_gt_gap ⟨0, Nat.zero_lt_succ N⟩
    have h1 := hγ_gt_gap ⟨1, by omega⟩
    linarith
  exact ⟨k, γ, Λ₀, ψ, hk_spec, hk_strict, hγ_strict, fun m => ⟨hγ_gt_gap m, hγ_cosh m⟩,
    hΛ₀_pos, hψ_eig, hψ_ortho, hψ_complete, hgap⟩

end IsingParticleCounting.Proofs
