-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.External.Strip.RobinEigenmodes
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Concrete `(+,+)` Strip Transfer Matrix, Jordan–Wigner Majoranas, and Kaufman Conjugation

Builds the finite-`N` (`N ≥ 1`) `2^N × 2^N` `(+,+)` strip transfer matrix `stripTransfer0 N β`
and its `Z₂`-invariant `2^{N+1} × 2^{N+1}` embedding `stripTransferTilde N β` from Lemma 2.2(i)–(ii),
together with:
1. Monomial-matrix Pauli & Jordan–Wigner Majorana operators `jwGammaTilde` obeying exact CAR;
2. The explicit unitary isometry `stripIso N` identifying `stripTransfer0 N β` with
   `stripTransferTilde N β` on `{P_flip = +1}`;
3. The fermionic transfer matrix `stripTransferFerm N β` agreeing with `stripTransferTilde N β`
   on `{P_flip = +1}` and obeying exact Kaufman conjugation
   `T̃₀^{ferm} γ̃_a (T̃₀^{ferm})⁻¹ = ∑_b (M₂)_{ab} γ̃_b` with `M₂ = S₂^{1/2} S₁ S₂^{1/2}`;
4. Exact block identity `(M₂)_{2i, 2j} = cosh(2(β - β^*)) δ_{ij} + (robinLaplacian N r₀ r_N)_{ij}`;
5. Exact vacuum-parity trace identity
   `Tr(P_flip * T̃₀^{ferm}) = (cosh β^*)^N * (2 sinh β)^{N+1} > 0`.

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open Matrix BigOperators

/-! ### Monomial Matrices on Finite Configuration Spaces -/

theorem monomialMat_mul {α : Type*} [Fintype α] [DecidableEq α]
    (f₁ f₂ : α → α) (c₁ c₂ : α → ℂ) :
    monomialMat f₁ c₁ * monomialMat f₂ c₂ =
      monomialMat (f₂ ∘ f₁) (fun σ => c₁ σ * c₂ (f₁ σ)) := by
  ext σ τ
  simp only [Matrix.mul_apply, monomialMat, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (f₁ σ)]
  · simp
  · intro ρ _ hρ; simp [hρ]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem monomialMat_one {α : Type*} [DecidableEq α] :
    monomialMat (id : α → α) (fun _ => (1 : ℂ)) = 1 := by
  ext σ τ
  simp only [monomialMat, Matrix.of_apply, id_eq, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · simp [h, Ne.symm h]

theorem monomialMat_conjTranspose_of_invol {α : Type*} [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) (c : α → ℂ) :
    (monomialMat f c)ᴴ = monomialMat f (fun σ => star (c (f σ))) := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, monomialMat, Matrix.of_apply]
  by_cases h : τ = f σ
  · subst h
    simp [hf σ]
  · have h2 : σ ≠ f τ := fun heq => h (by rw [heq, hf τ])
    simp [h, h2]

theorem monomialMat_smul {α : Type*} [DecidableEq α] (r : ℂ) (f : α → α) (c : α → ℂ) :
    r • monomialMat f c = monomialMat f (fun σ => r * c σ) := by
  ext σ τ; simp [monomialMat]

theorem monomialMat_neg {α : Type*} [DecidableEq α] (f : α → α) (c : α → ℂ) :
    -monomialMat f c = monomialMat f (fun σ => -c σ) := by
  ext σ τ; simp only [Matrix.neg_apply, monomialMat, Matrix.of_apply]; split_ifs <;> simp

theorem monomialMat_eq_zero {α : Type*} [DecidableEq α] (f : α → α) :
    monomialMat f (fun _ => (0 : ℂ)) = 0 := by
  ext σ τ; simp [monomialMat]

/-! ### Spin Configurations, Pauli Operators, and Jordan–Wigner Majoranas -/

@[simp] theorem sBit_not (b : Bool) : sBit (!b) = -sBit b := by cases b <;> simp [sBit]
@[simp] theorem sBit_mul_self (b : Bool) : sBit b * sBit b = 1 := by cases b <;> simp [sBit]
@[simp] theorem star_sBit (b : Bool) : star (sBit b) = sBit b := by cases b <;> simp [sBit]
@[simp] theorem sBitR_not (b : Bool) : sBitR (!b) = -sBitR b := by cases b <;> simp [sBitR]
@[simp] theorem sBitR_mul_self (b : Bool) : sBitR b * sBitR b = 1 := by cases b <;> simp [sBitR]
@[simp] theorem ofReal_sBitR (b : Bool) : (sBitR b : ℂ) = sBit b := by cases b <;> simp [sBit, sBitR]

/-- Flip all bits of a configuration `σ`. -/
def flipAll {N : ℕ} (σ : SpinCfg N) : SpinCfg N := fun k => !σ k

theorem flipBit_invol {N : ℕ} (j : Fin (N + 1)) : Function.Involutive (flipBit j : SpinCfg N → SpinCfg N) := by
  intro σ; ext k; simp only [flipBit]; split_ifs <;> simp

theorem flipAll_invol (N : ℕ) : Function.Involutive (flipAll : SpinCfg N → SpinCfg N) := by
  intro σ; ext k; simp [flipAll]

@[simp] theorem flipAll_flipAll {N : ℕ} (σ : SpinCfg N) : flipAll (flipAll σ) = σ :=
  flipAll_invol N σ

theorem jwFlip_invol {N : ℕ} (j : Fin (N + 1)) : Function.Involutive (jwFlip j : SpinCfg N → SpinCfg N) := by
  intro σ; ext k; simp only [jwFlip]; split_ifs <;> simp

theorem jwFlipIncl_invol {N : ℕ} (j : Fin (N + 1)) : Function.Involutive (jwFlipIncl j : SpinCfg N → SpinCfg N) := by
  intro σ; ext k; simp only [jwFlipIncl]; split_ifs <;> simp

/-- Pauli `σ_j^z` on `H_{N+1}`. -/
def sigmaZ {N : ℕ} (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  monomialMat id (fun σ => sBit (σ j))

/-- Global spin flip `P_flip = ∏_{j=0}^N σ_j^x` on `H_{N+1}`. -/
def spinFlip (N : ℕ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  monomialMat flipAll (fun _ => 1)

/-- Even-parity projector `P_+ = (1 / 2) (1 + P_flip)` on `H_{N+1}`. -/
noncomputable def spinFlipProjPlus (N : ℕ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  ((1 / 2 : ℂ)) • (1 + spinFlip N)

/-- Monomial representation of `jwGammaTilde N a`: flip map `jwGammaFlip` and scalar `jwGammaCoeff`. -/
def jwGammaFlip (N : ℕ) (a : Fin (2 * (N + 1))) (σ : SpinCfg N) : SpinCfg N :=
  if a.val % 2 = 0 then
    jwFlipIncl ⟨a.val / 2, by omega⟩ σ
  else if h : a.val / 2 + 1 < N + 1 then
    jwFlip ⟨a.val / 2 + 1, h⟩ σ
  else
    σ

def jwGammaCoeff (N : ℕ) (a : Fin (2 * (N + 1))) (σ : SpinCfg N) : ℂ :=
  if a.val % 2 = 0 then
    Complex.I * sBit (σ ⟨a.val / 2, by omega⟩)
  else if h : a.val / 2 + 1 < N + 1 then
    Complex.I * sBit (σ ⟨a.val / 2 + 1, h⟩)
  else
    -(Complex.I * sBit (σ ⟨0, Nat.zero_lt_succ N⟩))

theorem jwGammaTilde_eq_monomial (N : ℕ) (a : Fin (2 * (N + 1))) :
    jwGammaTilde N a = monomialMat (jwGammaFlip N a) (jwGammaCoeff N a) := by
  unfold jwGammaTilde jwGammaFlip jwGammaCoeff
  split_ifs with h1 h2
  · rfl
  · simp only [jwPNext, h2, ↓reduceDIte, jwP, monomialMat_smul]
  · ext σ τ
    have hfl0 : jwFlip ⟨0, Nat.zero_lt_succ N⟩ σ = σ := by ext k; simp [jwFlip]
    simp only [jwPNext, h2, ↓reduceDIte, jwP, monomialMat, Matrix.of_apply, Matrix.smul_apply,
      Matrix.neg_apply, smul_eq_mul, hfl0]
    split_ifs <;> ring

theorem jwGammaFlip_invol (N : ℕ) (a : Fin (2 * (N + 1))) :
    Function.Involutive (jwGammaFlip N a) := by
  intro σ
  unfold jwGammaFlip
  split_ifs with h1 h2
  · exact jwFlipIncl_invol _ σ
  · exact jwFlip_invol _ σ
  · rfl

theorem jwGammaFlip_comm (N : ℕ) (a b : Fin (2 * (N + 1))) (σ : SpinCfg N) :
    jwGammaFlip N a (jwGammaFlip N b σ) = jwGammaFlip N b (jwGammaFlip N a σ) := by
  ext k
  unfold jwGammaFlip
  split_ifs <;> simp only [jwFlipIncl, jwFlip] <;> split_ifs <;> simp

theorem jwGammaTilde_sq (N : ℕ) (a : Fin (2 * (N + 1))) :
    jwGammaTilde N a * jwGammaTilde N a = if a.val % 2 = 0 then 1 else -1 := by
  rw [jwGammaTilde_eq_monomial, monomialMat_mul]
  have hinv : jwGammaFlip N a ∘ jwGammaFlip N a = id := funext (jwGammaFlip_invol N a)
  rw [hinv]
  by_cases he : a.val % 2 = 0
  · rw [if_pos he, ← monomialMat_one]
    congr 1
    funext σ
    simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, jwFlipIncl, le_refl, sBit_not]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc Complex.I * sBit (σ ⟨a.val / 2, by omega⟩) * (Complex.I * -sBit (σ ⟨a.val / 2, by omega⟩))
        = -(Complex.I * Complex.I) * (sBit (σ ⟨a.val / 2, by omega⟩) * sBit (σ ⟨a.val / 2, by omega⟩)) := by ring
      _ = 1 := by rw [hI, sBit_mul_self]; ring
  · rw [if_neg he]
    have hneg1 : (-1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) = monomialMat id (fun _ => -1) := by
      rw [← monomialMat_one, monomialMat_neg]
    rw [hneg1]
    congr 1
    funext σ
    by_cases hlt : a.val / 2 + 1 < N + 1
    · simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, hlt, ↓reduceDIte, jwFlip, lt_self_iff_false]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * sBit (σ ⟨a.val / 2 + 1, hlt⟩) * (Complex.I * sBit (σ ⟨a.val / 2 + 1, hlt⟩))
          = (Complex.I * Complex.I) * (sBit (σ ⟨a.val / 2 + 1, hlt⟩) * sBit (σ ⟨a.val / 2 + 1, hlt⟩)) := by ring
        _ = -1 := by rw [hI, sBit_mul_self]; ring
    · simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, hlt, ↓reduceDIte]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc -(Complex.I * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) * -(Complex.I * sBit (σ ⟨0, Nat.zero_lt_succ N⟩))
          = (Complex.I * Complex.I) * (sBit (σ ⟨0, Nat.zero_lt_succ N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) := by ring
        _ = -1 := by rw [hI, sBit_mul_self]; ring

theorem jwGammaTilde_anticomm (N : ℕ) {a b : Fin (2 * (N + 1))} (hab : a ≠ b) :
    jwGammaTilde N a * jwGammaTilde N b + jwGammaTilde N b * jwGammaTilde N a = 0 := by
  rw [jwGammaTilde_eq_monomial, jwGammaTilde_eq_monomial, monomialMat_mul, monomialMat_mul]
  have hcomm : jwGammaFlip N b ∘ jwGammaFlip N a = jwGammaFlip N a ∘ jwGammaFlip N b :=
    funext fun σ => jwGammaFlip_comm N b a σ
  ext σ τ
  simp only [Matrix.add_apply, Matrix.zero_apply, monomialMat, Matrix.of_apply, Function.comp_apply]
  rw [jwGammaFlip_comm N b a σ]
  by_cases hτ : τ = jwGammaFlip N a (jwGammaFlip N b σ)
  · rw [if_pos hτ, if_pos hτ]
    -- Show `jwGammaCoeff N a σ * jwGammaCoeff N b (jwGammaFlip N a σ) = -(jwGammaCoeff N b σ * jwGammaCoeff N a (jwGammaFlip N b σ))`
    -- by checking which of `a, b` flips the other's site!
    have hval_ne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    unfold jwGammaCoeff jwGammaFlip
    split_ifs <;> (try simp only [jwFlipIncl, jwFlip]) <;> (try split_ifs) <;>
      (try simp only [sBit_not]) <;> (first | omega | ring)
  · simp [hτ]

theorem jwGammaTilde_conjTranspose (N : ℕ) (a : Fin (2 * (N + 1))) :
    (jwGammaTilde N a)ᴴ = if a.val % 2 = 0 then jwGammaTilde N a else -jwGammaTilde N a := by
  rw [jwGammaTilde_eq_monomial, monomialMat_conjTranspose_of_invol (jwGammaFlip_invol N a)]
  by_cases he : a.val % 2 = 0
  · rw [if_pos he]
    congr 1; funext σ
    simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, jwFlipIncl, le_refl, sBit_not,
      star_mul', star_neg, star_sBit, Complex.star_def, Complex.conj_I]
    ring
  · rw [if_neg he, monomialMat_neg]
    congr 1; funext σ
    by_cases hlt : a.val / 2 + 1 < N + 1
    · simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, hlt, ↓reduceDIte, jwFlip, lt_self_iff_false,
        star_mul', star_sBit, Complex.star_def, Complex.conj_I]
      ring
    · simp only [jwGammaCoeff, jwGammaFlip, he, ↓reduceIte, hlt, ↓reduceDIte,
        star_neg, star_mul', star_sBit, Complex.star_def, Complex.conj_I]
      ring

theorem spinFlip_sq (N : ℕ) : spinFlip N * spinFlip N = 1 := by
  rw [spinFlip, monomialMat_mul, ← monomialMat_one]
  congr 1
  · funext σ; exact flipAll_invol N σ
  · funext σ; simp

theorem spinFlip_conjTranspose (N : ℕ) : (spinFlip N)ᴴ = spinFlip N := by
  rw [spinFlip, monomialMat_conjTranspose_of_invol (flipAll_invol N)]
  simp

theorem spinFlip_anticomm_jwGammaTilde (N : ℕ) (a : Fin (2 * (N + 1))) :
    spinFlip N * jwGammaTilde N a = -(jwGammaTilde N a * spinFlip N) := by
  rw [spinFlip, jwGammaTilde_eq_monomial, monomialMat_mul, monomialMat_mul, monomialMat_neg]
  congr 1
  · funext σ; ext k; simp only [Function.comp_apply]; unfold jwGammaFlip flipAll
    split_ifs <;> (try simp only [jwFlipIncl, jwFlip]) <;> (try split_ifs) <;> simp
  · funext σ; unfold jwGammaCoeff flipAll; split_ifs <;> simp [sBit_not]

/-- Exact Jordan–Wigner representation of `σ_j^x` for `1 ≤ j ≤ N`: `σ_j^x = - γ̃_{2j-1} γ̃_{2j}`. -/
theorem sigmaX_eq_neg_jwGammaTilde (N : ℕ) (j : Fin N) :
    sigmaX j.succ =
      -(jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩) := by
  rw [sigmaX, jwGammaTilde_eq_monomial, jwGammaTilde_eq_monomial, monomialMat_mul, monomialMat_neg]
  have h1mod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have h2mod : (2 * j.val + 2) % 2 = 0 := by omega
  have h1div : (2 * j.val + 1) / 2 = j.val := by omega
  have h2div : (2 * j.val + 2) / 2 = j.val + 1 := by omega
  have hlt : j.val + 1 < N + 1 := by omega
  congr 1
  · funext σ; ext k
    simp only [Function.comp_apply, flipBit, jwGammaFlip, h1mod, h2mod, ↓reduceIte, h1div, h2div,
      hlt, ↓reduceDIte, jwFlipIncl, jwFlip, Fin.val_succ]
    by_cases hkj : k.val = j.val + 1
    · have hk_eq : k = j.succ := Fin.ext hkj
      simp [hk_eq, hkj]
    · have hk_ne : k ≠ j.succ := fun h => hkj (congrArg Fin.val h)
      simp only [hk_ne, ↓reduceIte]
      by_cases hkl : k.val < j.val + 1
      · have hle : k.val ≤ j.val + 1 := by omega
        simp [hkl, hle]
      · have hle : ¬(k.val ≤ j.val + 1) := by omega
        simp [hkl, hle]
  · funext σ
    simp only [jwGammaCoeff, jwGammaFlip, h1mod, h2mod, ↓reduceIte, h1div, h2div, hlt, ↓reduceDIte,
      jwFlip, lt_self_iff_false]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (1 : ℂ) = -(Complex.I * Complex.I) * (sBit (σ ⟨j.val + 1, hlt⟩) * sBit (σ ⟨j.val + 1, hlt⟩)) := by
          rw [hI, sBit_mul_self]; ring
      _ = -(Complex.I * sBit (σ ⟨j.val + 1, hlt⟩) * (Complex.I * sBit (σ ⟨j.val + 1, hlt⟩))) := by ring

/-- Exact Jordan–Wigner representation of bulk bond `σ_j^z σ_{j+1}^z` (`0 ≤ j < N`):
`σ_j^z σ_{j+1}^z = - γ̃_{2j} γ̃_{2j+1}`. -/
theorem bondZ_eq_neg_jwGammaTilde (N : ℕ) (j : Fin N) :
    sigmaZ j.castSucc * sigmaZ j.succ =
      -(jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩) := by
  rw [sigmaZ, sigmaZ, jwGammaTilde_eq_monomial, jwGammaTilde_eq_monomial,
    monomialMat_mul, monomialMat_mul, monomialMat_neg]
  have h1mod : (2 * j.val) % 2 = 0 := by omega
  have h2mod : (2 * j.val + 1) % 2 ≠ 0 := by omega
  have h1div : (2 * j.val) / 2 = j.val := by omega
  have h2div : (2 * j.val + 1) / 2 = j.val := by omega
  have hlt : j.val + 1 < N + 1 := by omega
  congr 1
  · funext σ; ext k
    simp only [Function.comp_apply, id_eq, jwGammaFlip, h1mod, h2mod, ↓reduceIte, h1div, h2div,
      hlt, ↓reduceDIte, jwFlipIncl, jwFlip]
    by_cases hkl : k.val ≤ j.val
    · have hklt : k.val < j.val + 1 := by omega
      simp [hkl, hklt]
    · have hklt : ¬(k.val < j.val + 1) := by omega
      simp [hkl, hklt]
  · funext σ
    simp only [id_eq, jwGammaCoeff, jwGammaFlip, h1mod, h2mod, ↓reduceIte, h1div, h2div,
      hlt, ↓reduceDIte, jwFlipIncl, show ¬(j.val + 1 ≤ j.val) by omega]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcast : (⟨j.val, by omega⟩ : Fin (N + 1)) = j.castSucc := rfl
    have hsucc : (⟨j.val + 1, hlt⟩ : Fin (N + 1)) = j.succ := rfl
    rw [hcast, hsucc]
    calc sBit (σ j.castSucc) * sBit (σ j.succ)
        = -(Complex.I * Complex.I) * (sBit (σ j.castSucc) * sBit (σ j.succ)) := by rw [hI]; ring
      _ = -(Complex.I * sBit (σ j.castSucc) * (Complex.I * sBit (σ j.succ))) := by ring

/-- Exact Jordan–Wigner representation of boundary wrap bond `σ_N^z σ_0^z`:
`σ_N^z σ_0^z = - P_flip * γ̃_{2N} γ̃_{2N+1}`. -/
theorem wrapBondZ_eq_neg_spinFlip_jwGammaTilde (N : ℕ) :
    sigmaZ ⟨N, Nat.lt_succ_self N⟩ * sigmaZ ⟨0, Nat.zero_lt_succ N⟩ =
      -(spinFlip N * (jwGammaTilde N ⟨2 * N, by omega⟩ * jwGammaTilde N ⟨2 * N + 1, by omega⟩)) := by
  rw [sigmaZ, sigmaZ, spinFlip, jwGammaTilde_eq_monomial, jwGammaTilde_eq_monomial,
    monomialMat_mul, monomialMat_mul, monomialMat_mul, monomialMat_neg]
  have h1mod : (2 * N) % 2 = 0 := by omega
  have h2mod : (2 * N + 1) % 2 ≠ 0 := by omega
  have h1div : (2 * N) / 2 = N := by omega
  have h2div : (2 * N + 1) / 2 = N := by omega
  have hnot : ¬(N + 1 < N + 1) := by omega
  congr 1
  · funext σ; ext k
    simp only [Function.comp_apply, id_eq, flipAll, jwGammaFlip, h1mod, h2mod, ↓reduceIte,
      h1div, h2div, hnot, ↓reduceDIte, jwFlipIncl, show k.val ≤ N by omega, Bool.not_not]
  · funext σ
    simp only [id_eq, flipAll, jwGammaCoeff, jwGammaFlip, h1mod, h2mod, ↓reduceIte,
      h1div, h2div, hnot, ↓reduceDIte, jwFlipIncl, show (0 : ℕ) ≤ N by omega, sBit_not, Bool.not_not]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc sBit (σ ⟨N, Nat.lt_succ_self N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)
        = -(1 * (Complex.I * -sBit (σ ⟨N, Nat.lt_succ_self N⟩) *
            -(Complex.I * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)))) := by
          have : -(1 * (Complex.I * -sBit (σ ⟨N, Nat.lt_succ_self N⟩) *
              -(Complex.I * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)))) =
            -(Complex.I * Complex.I) * (sBit (σ ⟨N, Nat.lt_succ_self N⟩) * sBit (σ ⟨0, Nat.zero_lt_succ N⟩)) := by ring
          rw [this, hI]; ring

/-! ### `(+,+)` Strip Transfer Matrix `T₀`, `Z₂`-Invariant `T̃₀`, and Fermionic `T̃₀^{ferm}` -/

/-- Single-bond fermionic factor `cosh t · 1 - sinh t · γ̃_{2j} γ̃_{2j+1}`. -/
noncomputable def expBondFerm (N : ℕ) (t : ℝ) (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  (Real.cosh t : ℂ) • 1 -
    (Real.sinh t : ℂ) • (jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩)

/-- Fermionic bond transfer factor `Ṽ₂^{ferm}(t) = ∏_{j=0}^N exp(-t γ̃_{2j} γ̃_{2j+1})`. -/
noncomputable def stripV2Ferm (N : ℕ) (t : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  (List.finRange (N + 1)).foldl (fun acc j => acc * expBondFerm N t j) 1

/-- Fermionic transfer matrix `T̃₀^{ferm} = Ṽ₂^{ferm}(β/2) Ṽ₁(β^*) Ṽ₂^{ferm}(β/2)` on `H_{N+1}`. -/
noncomputable def stripTransferFerm (N : ℕ) (β : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  stripV2Ferm N (β / 2) * stripV1 N (betaStar β) * stripV2Ferm N (β / 2)

/-- Inverse fermionic transfer matrix `(T̃₀^{ferm})⁻¹ = Ṽ₂^{ferm}(-β/2) Ṽ₁(-β^*) Ṽ₂^{ferm}(-β/2)`. -/
noncomputable def stripTransferFermInv (N : ℕ) (β : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  stripV2Ferm N (-(β / 2)) * stripV1 N (-betaStar β) * stripV2Ferm N (-(β / 2))

/-! ### Explicit Entries of `stripV1` and `stripTransfer0` / `stripIso` Intertwining -/

/-- Exact matrix entry of `stripV1 N t`: nonzero iff `σ 0 = τ 0`, equal to
`∏_{j : Fin N} (if σ (j+1) = τ (j+1) then cosh t else sinh t)`. -/
theorem stripV1_apply (N : ℕ) (t : ℝ) (σ τ : SpinCfg N) :
    stripV1 N t σ τ =
      if σ ⟨0, Nat.zero_lt_succ N⟩ = τ ⟨0, Nat.zero_lt_succ N⟩ then
        ∏ j : Fin N, (if σ j.succ = τ j.succ then (Real.cosh t : ℂ) else (Real.sinh t : ℂ))
      else 0 := by
  -- Prove by induction on prefix `k ≤ N` of `List.finRange N`
  have hprefix : ∀ (l : List (Fin N)), l.Nodup →
      ∀ σ τ : SpinCfg N,
        (l.foldl (fun acc j => acc * expSigmaX t j.succ) (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ)) σ τ =
        if (∀ k : Fin (N + 1), (∀ j ∈ l, k ≠ j.succ) → σ k = τ k) then
          (l.map fun j => if σ j.succ = τ j.succ then (Real.cosh t : ℂ) else (Real.sinh t : ℂ)).prod
        else 0 := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ σ τ
      simp only [List.foldl_nil, Matrix.one_apply, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.map_nil, List.prod_nil]
      by_cases h : σ = τ
      · subst h; simp
      · have hne : ¬(∀ k : Fin (N + 1), True → σ k = τ k) := fun hall => h (funext fun k => hall k trivial)
        simp only [h, hne, ↓reduceIte]
    | append_singleton l j ih =>
      intro hnd σ τ
      have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
      have hj_notin : j ∉ l := fun hmem => by
        have hdisj := (List.nodup_append.mp hnd).2.2 j hmem j (List.mem_singleton_self j)
        exact hdisj rfl
      rw [List.foldl_concat, Matrix.mul_apply]
      have hexp_row : ∀ ρ : SpinCfg N,
          expSigmaX t j.succ ρ τ =
          (if ρ = τ then (Real.cosh t : ℂ) else 0) +
          (if ρ = flipBit j.succ τ then (Real.sinh t : ℂ) else 0) := by
        intro ρ
        simp only [expSigmaX, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          sigmaX, monomialMat, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        congr 1
        by_cases h : τ = flipBit j.succ ρ
        · have h2 : ρ = flipBit j.succ τ := by rw [h, flipBit_invol]
          split_ifs <;> tauto
        · have h2 : ρ ≠ flipBit j.succ τ := fun he => h (by rw [he, flipBit_invol])
          split_ifs <;> tauto
      have hsum : ∑ ρ : SpinCfg N,
            (l.foldl (fun acc (i : Fin N) => acc * expSigmaX t i.succ) (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ)) σ ρ *
              expSigmaX t j.succ ρ τ =
          (l.foldl (fun acc (i : Fin N) => acc * expSigmaX t i.succ) (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ)) σ τ *
            (Real.cosh t : ℂ) +
          (l.foldl (fun acc (i : Fin N) => acc * expSigmaX t i.succ) (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ)) σ
            (flipBit j.succ τ) * (Real.sinh t : ℂ) := by
        simp_rw [hexp_row, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single τ]
          · simp
          · intro ρ _ hρ; simp [hρ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single (flipBit j.succ τ)]
          · simp
          · intro ρ _ hρ; simp [hρ]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, ih hnd_l σ τ, ih hnd_l σ (flipBit j.succ τ), List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
      -- Note `flipBit j.succ τ` agrees with `τ` on all `k ≠ j.succ` and flips `j.succ`!
      by_cases hall : ∀ k : Fin (N + 1), (∀ i ∈ l ++ [j], k ≠ i.succ) → σ k = τ k
      · rw [if_pos hall]
        have hother : ∀ k : Fin (N + 1), (∀ i ∈ l, k ≠ i.succ) → k ≠ j.succ → σ k = τ k := by
          intro k hkl hkj
          exact hall k fun i hi => by
            rcases List.mem_append.mp hi with h | h
            · exact hkl i h
            · rw [List.mem_singleton.mp h]; exact hkj
        have hmap_flip : (l.map fun i => if σ i.succ = flipBit j.succ τ i.succ then (Real.cosh t : ℂ) else (Real.sinh t : ℂ)) =
            l.map fun i => if σ i.succ = τ i.succ then (Real.cosh t : ℂ) else (Real.sinh t : ℂ) := by
          refine List.map_congr_left fun i hi => ?_
          have hne : i.succ ≠ j.succ := fun he => hj_notin (by rwa [Fin.succ_inj.mp he] at hi)
          simp [flipBit, hne]
        by_cases hj_eq : σ j.succ = τ j.succ
        · have hc1 : ∀ k : Fin (N + 1), (∀ i ∈ l, k ≠ i.succ) → σ k = τ k := by
            intro k hkl; by_cases hkj : k = j.succ; subst hkj; exact hj_eq; exact hother k hkl hkj
          have hc2 : ¬(∀ k : Fin (N + 1), (∀ i ∈ l, k ≠ i.succ) → σ k = flipBit j.succ τ k) := by
            intro hc
            have h1 := hc j.succ (fun i hi h => hj_notin (by rwa [Fin.succ_inj.mp h.symm] at hi))
            simp only [flipBit, ↓reduceIte] at h1
            rw [hj_eq] at h1
            cases hσ : τ j.succ <;> simp [hσ] at h1
          rw [if_pos hc1, if_neg hc2, zero_mul, add_zero, if_pos hj_eq]
        · have hc1 : ¬(∀ k : Fin (N + 1), (∀ i ∈ l, k ≠ i.succ) → σ k = τ k) := by
            intro hc
            exact hj_eq (hc j.succ (fun i hi h => hj_notin (by rwa [Fin.succ_inj.mp h.symm] at hi)))
          have hj_flip : σ j.succ = flipBit j.succ τ j.succ := by
            simp only [flipBit, ↓reduceIte]
            cases h1 : σ j.succ <;> cases h2 : τ j.succ <;> simp_all
          have hc2 : ∀ k : Fin (N + 1), (∀ i ∈ l, k ≠ i.succ) → σ k = flipBit j.succ τ k := by
            intro k hkl
            by_cases hkj : k = j.succ
            · subst hkj; exact hj_flip
            · simp only [flipBit, hkj, ↓reduceIte]; exact hother k hkl hkj
          rw [if_neg hc1, zero_mul, zero_add, if_pos hc2, hmap_flip, if_neg hj_eq]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨k, hklj, hkne⟩ := hall
        have hkl : ∀ i ∈ l, k ≠ i.succ := fun i hi => hklj i (List.mem_append_left _ hi)
        have hkj : k ≠ j.succ := hklj j (List.mem_append_right _ (List.mem_singleton_self j))
        have hc1 : ¬(∀ m : Fin (N + 1), (∀ i ∈ l, m ≠ i.succ) → σ m = τ m) :=
          fun hc => hkne (hc k hkl)
        have hc2 : ¬(∀ m : Fin (N + 1), (∀ i ∈ l, m ≠ i.succ) → σ m = flipBit j.succ τ m) := by
          intro hc
          have h1 := hc k hkl
          simp only [flipBit, hkj, ↓reduceIte] at h1
          exact hkne h1
        rw [if_neg hc1, if_neg hc2]; ring
  have h := hprefix (List.finRange N) (List.nodup_finRange N) σ τ
  unfold stripV1
  rw [h]
  have hcond : (∀ k : Fin (N + 1), (∀ j ∈ List.finRange N, k ≠ j.succ) → σ k = τ k) ↔
      σ ⟨0, Nat.zero_lt_succ N⟩ = τ ⟨0, Nat.zero_lt_succ N⟩ := by
    constructor
    · intro hall; exact hall ⟨0, Nat.zero_lt_succ N⟩ fun j _ he => (Fin.succ_ne_zero j) he.symm
    · intro h0 k hk
      cases k using Fin.cases with
      | zero => exact h0
      | succ j => exact absurd rfl (hk j (List.mem_finRange j))
  by_cases h0 : σ ⟨0, Nat.zero_lt_succ N⟩ = τ ⟨0, Nat.zero_lt_succ N⟩
  · have hleft : ∀ k : Fin (N + 1), (∀ j ∈ List.finRange N, k ≠ j.succ) → σ k = τ k := hcond.mpr h0
    simp only [h0, ↓reduceIte]
    split_ifs
    rfl
  · have hleft : ¬(∀ k : Fin (N + 1), (∀ j ∈ List.finRange N, k ≠ j.succ) → σ k = τ k) := mt hcond.mp h0
    simp only [h0, hleft, ↓reduceIte]

private theorem diag_mul_mat_mul_diag_apply {α : Type*} [Fintype α] [DecidableEq α]
    (D₁ D₂ : α → ℂ) (M : Matrix α α ℂ) (σ τ : α) :
    (Matrix.diagonal D₁ * M * Matrix.diagonal D₂) σ τ = D₁ σ * M σ τ * D₂ τ := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem stripV1_flipAll (N : ℕ) (t : ℝ) (σ τ : SpinCfg N) :
    stripV1 N t (flipAll σ) (flipAll τ) = stripV1 N t σ τ := by
  rw [stripV1_apply, stripV1_apply]
  simp only [flipAll, Bool.not_inj_iff]

theorem stripV2_flipAll (N : ℕ) (t : ℝ) (σ : SpinCfg N) :
    stripV2 N t (flipAll σ) (flipAll σ) = stripV2 N t σ σ := by
  simp only [stripV2, Matrix.diagonal_apply_eq, flipAll, sBitR_not, neg_mul_neg]

theorem stripTransferTilde_comm_spinFlip (N : ℕ) (β : ℝ) :
    stripTransferTilde N β * spinFlip N = spinFlip N * stripTransferTilde N β := by
  ext σ τ
  simp only [Matrix.mul_apply, spinFlip, monomialMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (flipAll τ), Finset.sum_eq_single (flipAll σ)]
  · simp only [flipAll_flipAll, ↓reduceIte, mul_one, one_mul]
    simp only [stripTransferTilde, stripV2, diag_mul_mat_mul_diag_apply]
    have h1 : stripV1 N (betaStar β) (flipAll σ) τ = stripV1 N (betaStar β) σ (flipAll τ) := by
      have := stripV1_flipAll N (betaStar β) (flipAll σ) τ
      rw [flipAll_flipAll] at this
      exact this.symm
    have h2 : ∀ ρ : SpinCfg N,
        (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (flipAll ρ j.castSucc) * sBitR (flipAll ρ j.succ)) +
          sBitR (flipAll ρ ⟨N, Nat.lt_succ_self N⟩) * sBitR (flipAll ρ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) =
        (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (ρ j.castSucc) * sBitR (ρ j.succ)) +
          sBitR (ρ ⟨N, Nat.lt_succ_self N⟩) * sBitR (ρ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) := fun ρ => by
      simp [flipAll, sBitR_not]
    rw [h1, h2 σ, h2 τ]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hne : τ ≠ flipAll x := fun h => hx (by rw [h, flipAll_invol N])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `stripTransferTilde` vanishes between opposite `σ 0` sectors. -/
theorem stripTransferTilde_eq_zero_of_ne_zero (N : ℕ) (β : ℝ) {σ τ : SpinCfg N}
    (h : σ ⟨0, Nat.zero_lt_succ N⟩ ≠ τ ⟨0, Nat.zero_lt_succ N⟩) :
    stripTransferTilde N β σ τ = 0 := by
  simp only [stripTransferTilde, stripV2, diag_mul_mat_mul_diag_apply, stripV1_apply, h, ↓reduceIte,
    mul_zero, zero_mul]

/-- `stripIso N` lands in `{P_flip = +1}` and is a unitary isometry intertwining `stripTransfer0`
and `stripTransferTilde`. -/
theorem stripIso_properties (N : ℕ) (β : ℝ) :
    (∀ ψ : (Fin N → Bool) → ℂ, (spinFlip N).mulVec (stripIso N ψ) = stripIso N ψ) ∧
    (∀ φ ψ : (Fin N → Bool) → ℂ,
      (∑ σ : SpinCfg N, star (stripIso N φ σ) * stripIso N ψ σ) =
        ∑ η : Fin N → Bool, star (φ η) * ψ η) ∧
    (∀ ψ : (Fin N → Bool) → ℂ,
      (stripTransferTilde N β).mulVec (stripIso N ψ) =
        stripIso N ((stripTransfer0 N β).mulVec ψ)) := by
  have hsq2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul]
    have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [h]; push_cast; rfl
  let ef : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun η j => !η j
      invFun := fun η j => !η j
      left_inv := fun η => by ext j; simp
      right_inv := fun η => by ext j; simp }
  refine ⟨?_, ?_, ?_⟩
  · intro ψ
    ext σ
    simp only [Matrix.mulVec, dotProduct, spinFlip, monomialMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipAll σ)]
    · simp only [↓reduceIte, one_mul, stripIso]
      have hfl0 : flipAll σ ⟨0, Nat.zero_lt_succ N⟩ = !σ ⟨0, Nat.zero_lt_succ N⟩ := rfl
      rw [hfl0]
      by_cases h0 : σ ⟨0, Nat.zero_lt_succ N⟩ = true
      · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 2; ext j; simp [Fin.tail, flipAll]
      · have h0f : σ ⟨0, Nat.zero_lt_succ N⟩ = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rfl
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro φ ψ
    have hbij : ∑ σ : SpinCfg N, star (stripIso N φ σ) * stripIso N ψ σ =
        (∑ η : Fin N → Bool, star (stripIso N φ (pinSpin0 true η)) * stripIso N ψ (pinSpin0 true η)) +
        (∑ η : Fin N → Bool, star (stripIso N φ (pinSpin0 false η)) * stripIso N ψ (pinSpin0 false η)) := by
      let e : Bool × (Fin N → Bool) ≃ SpinCfg N :=
        { toFun := fun p => pinSpin0 p.1 p.2
          invFun := fun σ => (σ ⟨0, Nat.zero_lt_succ N⟩, Fin.tail σ)
          left_inv := fun ⟨b, η⟩ => by
            ext
            · simp [pinSpin0]
            · simp [pinSpin0, Fin.tail_cons]
          right_inv := fun σ => by
            ext i
            cases i using Fin.cases with
            | zero => simp [pinSpin0]
            | succ j => simp [pinSpin0, Fin.tail] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
      rfl
    rw [hbij]
    have htrue : ∀ η : Fin N → Bool,
        star (stripIso N φ (pinSpin0 true η)) * stripIso N ψ (pinSpin0 true η) =
        (1 / 2 : ℂ) * (star (φ η) * ψ η) := fun η => by
      have hp0 : pinSpin0 true η ⟨0, Nat.zero_lt_succ N⟩ = true := rfl
      simp only [stripIso, hp0, ↓reduceIte, pinSpin0, Fin.tail_cons, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (φ η) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * ψ η)
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (star (φ η) * ψ η) := by ring
        _ = (1 / 2 : ℂ) * (star (φ η) * ψ η) := by rw [hsq2]
    have hfalse : ∀ η : Fin N → Bool,
        star (stripIso N φ (pinSpin0 false η)) * stripIso N ψ (pinSpin0 false η) =
        (1 / 2 : ℂ) * (star (φ (fun j => !η j)) * ψ (fun j => !η j)) := fun η => by
      have hp0 : pinSpin0 false η ⟨0, Nat.zero_lt_succ N⟩ = false := rfl
      simp only [stripIso, hp0, Bool.false_eq_true, ↓reduceIte, pinSpin0, Fin.tail_cons,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (φ (fun j => !η j)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ψ (fun j => !η j))
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (star (φ (fun j => !η j)) * ψ (fun j => !η j)) := by ring
        _ = (1 / 2 : ℂ) * (star (φ (fun j => !η j)) * ψ (fun j => !η j)) := by rw [hsq2]
    simp_rw [htrue, hfalse, ← Finset.mul_sum]
    have hflip_sum : (∑ η : Fin N → Bool, star (φ (fun j => !η j)) * ψ (fun j => !η j)) =
        ∑ η : Fin N → Bool, star (φ η) * ψ η :=
      Equiv.sum_comp ef (fun η => star (φ η) * ψ η)
    rw [hflip_sum]; ring
  · intro ψ
    ext σ
    simp only [Matrix.mulVec, dotProduct]
    let e : Bool × (Fin N → Bool) ≃ SpinCfg N :=
      { toFun := fun p => pinSpin0 p.1 p.2
        invFun := fun τ => (τ ⟨0, Nat.zero_lt_succ N⟩, Fin.tail τ)
        left_inv := fun ⟨b, η⟩ => by ext <;> simp [pinSpin0]
        right_inv := fun τ => by
          ext i; cases i using Fin.cases with
          | zero => simp [pinSpin0]
          | succ j => simp [pinSpin0, Fin.tail] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Equiv.coe_fn_mk]
    by_cases h0 : σ ⟨0, Nat.zero_lt_succ N⟩ = true
    · -- `σ 0 = true`: only `τ 0 = true` contributes
      have hzero_f : ∀ η : Fin N → Bool,
          stripTransferTilde N β σ (pinSpin0 false η) * stripIso N ψ (pinSpin0 false η) = 0 := fun η => by
        have hp0 : pinSpin0 false η ⟨0, Nat.zero_lt_succ N⟩ = false := rfl
        rw [stripTransferTilde_eq_zero_of_ne_zero N β (by rw [h0, hp0]; decide), zero_mul]
      simp_rw [hzero_f, Finset.sum_const_zero, add_zero]
      have hσ_eq : σ = pinSpin0 true (Fin.tail σ) := by
        ext i; cases i using Fin.cases with
        | zero => exact h0
        | succ j => simp [pinSpin0, Fin.tail]
      have hiso_t : ∀ η : Fin N → Bool,
          stripIso N ψ (pinSpin0 true η) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ψ η := fun η => by
        have hp0 : pinSpin0 true η ⟨0, Nat.zero_lt_succ N⟩ = true := rfl
        simp [stripIso, hp0, pinSpin0]
      simp_rw [hiso_t]
      simp only [stripIso, h0, ↓reduceIte, Matrix.mulVec, dotProduct, stripTransfer0, Matrix.of_apply,
        Finset.mul_sum]
      conv_lhs => rw [hσ_eq]
      refine Finset.sum_congr rfl fun η _ => by ring
    · -- `σ 0 = false`: only `τ 0 = false` contributes
      have h0f : σ ⟨0, Nat.zero_lt_succ N⟩ = false := Bool.eq_false_iff.mpr h0
      have hzero_t : ∀ η : Fin N → Bool,
          stripTransferTilde N β σ (pinSpin0 true η) * stripIso N ψ (pinSpin0 true η) = 0 := fun η => by
        have hp0 : pinSpin0 true η ⟨0, Nat.zero_lt_succ N⟩ = true := rfl
        rw [stripTransferTilde_eq_zero_of_ne_zero N β (by rw [h0f, hp0]; decide), zero_mul]
      simp_rw [hzero_t, Finset.sum_const_zero, zero_add]
      have hσ_eq : σ = flipAll (pinSpin0 true (fun j => !Fin.tail σ j)) := by
        ext i; cases i using Fin.cases with
        | zero =>
          change σ ⟨0, Nat.zero_lt_succ N⟩ = !true
          rw [h0f]; rfl
        | succ j => simp [flipAll, pinSpin0, Fin.tail]
      have hT_flip : ∀ η : Fin N → Bool,
          stripTransferTilde N β σ (pinSpin0 false η) =
          stripTransferTilde N β (pinSpin0 true (fun j => !Fin.tail σ j)) (pinSpin0 true (fun j => !η j)) := by
        intro η
        have hfl : pinSpin0 false η = flipAll (pinSpin0 true (fun j => !η j)) := by
          ext i; cases i using Fin.cases <;> simp [flipAll, pinSpin0]
        conv_lhs => rw [hσ_eq, hfl]
        simp only [stripTransferTilde, stripV2, diag_mul_mat_mul_diag_apply, stripV1_flipAll]
        have h2 : ∀ ρ : SpinCfg N,
            (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (flipAll ρ j.castSucc) * sBitR (flipAll ρ j.succ)) +
              sBitR (flipAll ρ ⟨N, Nat.lt_succ_self N⟩) * sBitR (flipAll ρ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) =
            (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (ρ j.castSucc) * sBitR (ρ j.succ)) +
              sBitR (ρ ⟨N, Nat.lt_succ_self N⟩) * sBitR (ρ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) := fun ρ => by
          simp [flipAll, sBitR_not]
        rw [h2, h2]
      simp_rw [hT_flip]
      have hiso_f : ∀ η : Fin N → Bool,
          stripIso N ψ (pinSpin0 false η) = ((1 / Real.sqrt 2 : ℝ) : ℂ) * ψ (fun j => !η j) := fun η => by
        have hp0 : pinSpin0 false η ⟨0, Nat.zero_lt_succ N⟩ = false := rfl
        simp [stripIso, hp0, pinSpin0]
      simp_rw [hiso_f]
      simp only [stripIso, h0f, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec, dotProduct,
        stripTransfer0, Matrix.of_apply, Finset.mul_sum]
      rw [← Equiv.sum_comp ef]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [ef, Equiv.coe_fn_mk, Bool.not_not]
      ring

/-! ### Fermionic `T̃₀^{ferm}` Agrees with `T̃₀` on `{P_flip = +1}` and Kaufman Conjugation -/

/-- Exact agreement `stripV2Ferm N t * P_+ = stripV2 N t * P_+` and inverse identity. -/
theorem expBondFerm_mul_neg (N : ℕ) (t : ℝ) (j : Fin (N + 1)) :
    expBondFerm N t j * expBondFerm N (-t) j = 1 := by
  unfold expBondFerm
  set A := jwGammaTilde N ⟨2 * j.val, by omega⟩
  set B := jwGammaTilde N ⟨2 * j.val + 1, by omega⟩
  have hA2 : A * A = 1 := by simpa [A] using jwGammaTilde_sq N ⟨2 * j.val, by omega⟩
  have hB2 : B * B = -1 := by
    have := jwGammaTilde_sq N ⟨2 * j.val + 1, by omega⟩
    have hodd : (2 * j.val + 1) % 2 ≠ 0 := by omega
    simpa [B, hodd] using this
  have hAB : A * B + B * A = 0 :=
    jwGammaTilde_anticomm N (by intro h; have := congrArg Fin.val h; simp at this)
  have hBA : B * A = -(A * B) := eq_neg_of_add_eq_zero_right hAB
  have hAB2 : (A * B) * (A * B) = 1 := by
    calc (A * B) * (A * B) = A * (B * A) * B := by simp [Matrix.mul_assoc]
      _ = A * (-(A * B)) * B := by rw [hBA]
      _ = -((A * A) * (B * B)) := by simp [Matrix.mul_assoc]
      _ = -(1 * (-1)) := by rw [hA2, hB2]
      _ = 1 := by simp
  rw [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
  have hexp :
      ((Real.cosh t : ℂ) • (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) - (Real.sinh t : ℂ) • (A * B)) *
      ((Real.cosh t : ℂ) • 1 + (Real.sinh t : ℂ) • (A * B)) =
      ((Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2) • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one, hAB2]
    ext σ τ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hexp]
  have hcs : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  rw [hcs, one_smul]

theorem expSigmaX_mul_neg {N : ℕ} (t : ℝ) (j : Fin (N + 1)) :
    expSigmaX t j * expSigmaX (-t) j = 1 := by
  unfold expSigmaX
  have hX2 : sigmaX j * sigmaX j = 1 := by
    rw [sigmaX, monomialMat_mul, ← monomialMat_one]
    congr 1
    · funext σ; exact flipBit_invol j σ
    · funext σ; simp
  rw [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg]
  have hexp :
      ((Real.cosh t : ℂ) • (1 : Matrix (SpinCfg N) (SpinCfg N) ℂ) + (Real.sinh t : ℂ) • sigmaX j) *
      ((Real.cosh t : ℂ) • 1 - (Real.sinh t : ℂ) • sigmaX j) =
      ((Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2) • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one, hX2]
    ext σ τ; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hexp]
  have hcs : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  rw [hcs, one_smul]

theorem expBondFerm_comm (N : ℕ) (t₁ t₂ : ℝ) (i j : Fin (N + 1)) :
    expBondFerm N t₁ i * expBondFerm N t₂ j = expBondFerm N t₂ j * expBondFerm N t₁ i := by
  by_cases hij : i = j
  · subst hij
    unfold expBondFerm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one]
    ext σ τ; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · have hpair_comm :
        (jwGammaTilde N ⟨2 * i.val, by omega⟩ * jwGammaTilde N ⟨2 * i.val + 1, by omega⟩) *
        (jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩) =
        (jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩) *
        (jwGammaTilde N ⟨2 * i.val, by omega⟩ * jwGammaTilde N ⟨2 * i.val + 1, by omega⟩) := by
      have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val, by omega⟩ :=
        fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      have hne2 : (⟨2 * i.val, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val + 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      have hne3 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      have hne4 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val + 1, by omega⟩ :=
        fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      have c1 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne1)
      have c2 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne2)
      have c3 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne3)
      have c4 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne4)
      set a1 := jwGammaTilde N ⟨2 * i.val, by omega⟩
      set a2 := jwGammaTilde N ⟨2 * i.val + 1, by omega⟩
      set b1 := jwGammaTilde N ⟨2 * j.val, by omega⟩
      set b2 := jwGammaTilde N ⟨2 * j.val + 1, by omega⟩
      calc (a1 * a2) * (b1 * b2) = a1 * (a2 * b1) * b2 := by simp [Matrix.mul_assoc]
        _ = a1 * (-(b1 * a2)) * b2 := by rw [c3]
        _ = -(a1 * b1 * (a2 * b2)) := by simp [Matrix.mul_assoc]
        _ = -((-(b1 * a1)) * (-(b2 * a2))) := by rw [c1, c4]
        _ = -(b1 * (a1 * b2) * a2) := by simp [Matrix.mul_assoc]
        _ = -(b1 * (-(b2 * a1)) * a2) := by rw [c2]
        _ = (b1 * b2) * (a1 * a2) := by simp [Matrix.mul_assoc]
    unfold expBondFerm
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, Matrix.one_mul, Matrix.mul_one, hpair_comm]
    ext σ τ; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem expSigmaX_comm {N : ℕ} (t₁ t₂ : ℝ) (i j : Fin (N + 1)) :
    expSigmaX t₁ i * expSigmaX t₂ j = expSigmaX t₂ j * expSigmaX t₁ i := by
  have hX : sigmaX i * sigmaX j = sigmaX j * sigmaX i := by
    rw [sigmaX, sigmaX, monomialMat_mul, monomialMat_mul]
    congr 1; funext σ; ext k; simp only [Function.comp_apply, flipBit]; split_ifs <;> simp_all
  unfold expSigmaX
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one, hX]
  ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem foldl_comm_left {α : Type*} {M : Type*} [Ring M]
    (g : α → M) (x : M) (l : List α) (hx : ∀ b ∈ l, x * g b = g b * x) :
    x * (l.foldl (fun acc b => acc * g b) 1) = (l.foldl (fun acc b => acc * g b) 1) * x := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l' b ih' =>
    rw [List.foldl_concat, ← mul_assoc, ih' (fun c hc => hx c (List.mem_append_left _ hc)),
      mul_assoc, hx b (List.mem_append_right _ (List.mem_singleton_self b)), ← mul_assoc]

/-- Product of commuting invertible foldl factors has explicit foldl inverse. -/
private theorem foldl_mul_comm_inv {α : Type*} {M : Type*} [Ring M]
    (f g : α → M) (_hf_comm : ∀ a b, f a * f b = f b * f a)
    (hfg_comm : ∀ a b, f a * g b = g b * f a)
    (hinv : ∀ a, f a * g a = 1) (l : List α) :
    (l.foldl (fun acc a => acc * f a) 1) * (l.foldl (fun acc a => acc * g a) 1) = 1 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.foldl_concat, List.foldl_concat]
    have hmove : f a * (l.foldl (fun acc b => acc * g b) 1) =
        (l.foldl (fun acc b => acc * g b) 1) * f a :=
      foldl_comm_left g (f a) l (fun b _ => hfg_comm a b)
    calc (l.foldl (fun acc b => acc * f b) 1 * f a) *
          (l.foldl (fun acc b => acc * g b) 1 * g a)
        = l.foldl (fun acc b => acc * f b) 1 * (f a * l.foldl (fun acc b => acc * g b) 1) * g a := by
          simp [mul_assoc]
      _ = (l.foldl (fun acc b => acc * f b) 1 * l.foldl (fun acc b => acc * g b) 1) * (f a * g a) := by
          rw [hmove]; simp [mul_assoc]
      _ = 1 * 1 := by rw [ih, hinv a]
      _ = 1 := mul_one 1

theorem stripV2Ferm_mul_neg (N : ℕ) (t : ℝ) :
    stripV2Ferm N t * stripV2Ferm N (-t) = 1 :=
  foldl_mul_comm_inv (expBondFerm N t) (expBondFerm N (-t))
    (expBondFerm_comm N t t) (expBondFerm_comm N t (-t)) (expBondFerm_mul_neg N t) _

theorem stripV1_mul_neg (N : ℕ) (t : ℝ) :
    stripV1 N t * stripV1 N (-t) = 1 :=
  foldl_mul_comm_inv (fun j : Fin N => expSigmaX t j.succ) (fun j : Fin N => expSigmaX (-t) j.succ)
    (fun i j => expSigmaX_comm t t i.succ j.succ)
    (fun i j => expSigmaX_comm t (-t) i.succ j.succ)
    (fun j => expSigmaX_mul_neg t j.succ) _

theorem stripTransferFerm_mul_inv (N : ℕ) (β : ℝ) :
    stripTransferFerm N β * stripTransferFermInv N β = 1 := by
  unfold stripTransferFerm stripTransferFermInv
  calc (stripV2Ferm N (β / 2) * stripV1 N (betaStar β) * stripV2Ferm N (β / 2)) *
        (stripV2Ferm N (-(β / 2)) * stripV1 N (-betaStar β) * stripV2Ferm N (-(β / 2)))
      = stripV2Ferm N (β / 2) * stripV1 N (betaStar β) *
          (stripV2Ferm N (β / 2) * stripV2Ferm N (-(β / 2))) *
          stripV1 N (-betaStar β) * stripV2Ferm N (-(β / 2)) := by simp [Matrix.mul_assoc]
    _ = stripV2Ferm N (β / 2) * (stripV1 N (betaStar β) * stripV1 N (-betaStar β)) *
          stripV2Ferm N (-(β / 2)) := by rw [stripV2Ferm_mul_neg, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = stripV2Ferm N (β / 2) * stripV2Ferm N (-(β / 2)) := by rw [stripV1_mul_neg, Matrix.mul_one]
    _ = 1 := stripV2Ferm_mul_neg N (β / 2)

/-- Explicit action of `stripV2Ferm N t` on `SpinCfg N`: bulk bonds match `stripV2`, while the
wrap bond `(N, 0)` carries an extra factor of `spinFlip N` (so it agrees with `stripV2` on
`{P_flip = +1}` and flips the `(N, 0)` bond on `{P_flip = -1}`). -/
theorem stripV2Ferm_eq_proj_decomp (N : ℕ) (t : ℝ) :
    let stripV2Anti : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
      Matrix.diagonal fun σ : SpinCfg N =>
        (Real.exp (t * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) -
          sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ)
    stripV2Ferm N t =
      stripV2 N t * spinFlipProjPlus N +
      stripV2Anti * ((1 / 2 : ℂ) • (1 - spinFlip N)) := by
  intro stripV2Anti
  -- Split `List.finRange (N + 1) = (List.finRange N).map Fin.castSucc ++ [Fin.last N]`
  have hfin_split : List.finRange (N + 1) =
      (List.finRange N).map Fin.castSucc ++ [⟨N, Nat.lt_succ_self N⟩] := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_finRange] at h1
      by_cases hi : i < N
      · rw [List.getElem_append_left (by simp [hi])]
        simp [List.getElem_finRange]
      · have hiN : i = N := by omega
        subst hiN
        rw [List.getElem_append_right (by simp)]
        simp [List.getElem_finRange]
  unfold stripV2Ferm
  rw [hfin_split, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  -- Evaluate the bulk fold `∏_{j < N} (cosh t + sinh t * σ_j^z σ_{j+1}^z)` as a diagonal matrix!
  have hbulk_fac : ∀ j : Fin N,
      expBondFerm N t j.castSucc =
      Matrix.diagonal fun σ : SpinCfg N =>
        (Real.exp (t * (sBitR (σ j.castSucc) * sBitR (σ j.succ))) : ℂ) := by
    intro j
    unfold expBondFerm
    have hbond := bondZ_eq_neg_jwGammaTilde N j
    have hneg : -(jwGammaTilde N ⟨2 * j.castSucc.val, by omega⟩ *
        jwGammaTilde N ⟨2 * j.castSucc.val + 1, by omega⟩) =
        sigmaZ j.castSucc * sigmaZ j.succ := by
      simpa using hbond.symm
    rw [sub_eq_add_neg, ← smul_neg, hneg, sigmaZ, sigmaZ, monomialMat_mul]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, monomialMat, Matrix.of_apply,
      Function.comp_apply, id_eq, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte, mul_one, ← ofReal_sBitR, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      cases σ j.castSucc <;> cases σ j.succ <;> simp [sBitR, Real.cosh_eq, Real.sinh_eq] <;> ring
    · simp [hστ, Ne.symm hστ]
  have hbulk_prod :
      (List.finRange N).foldl (fun acc j => acc * expBondFerm N t j.castSucc) 1 =
      Matrix.diagonal fun σ : SpinCfg N =>
        (Real.exp (t * ∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) : ℂ) := by
    have hgen : ∀ (l : List (Fin N)),
        l.foldl (fun acc j => acc * expBondFerm N t j.castSucc) 1 =
        Matrix.diagonal fun σ : SpinCfg N =>
          (Real.exp (t * (l.map fun j => sBitR (σ j.castSucc) * sBitR (σ j.succ)).sum) : ℂ) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => simp [Matrix.diagonal_one]
      | append_singleton l j ih =>
        rw [List.foldl_concat, ih, hbulk_fac j, Matrix.diagonal_mul_diagonal]
        congr 1; funext σ
        rw [← Complex.ofReal_mul, ← Real.exp_add, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, mul_add]
    rw [hgen (List.finRange N)]
    rfl
  rw [hbulk_prod]
  -- Evaluate the wrap bond `expBondFerm N t ⟨N, _⟩` using `wrapBondZ_eq_neg_spinFlip_jwGammaTilde`
  have hwrap : expBondFerm N t ⟨N, Nat.lt_succ_self N⟩ =
      (Matrix.diagonal fun σ : SpinCfg N =>
        (Real.exp (t * (sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ)) *
        spinFlipProjPlus N +
      (Matrix.diagonal fun σ : SpinCfg N =>
        (Real.exp (-(t * (sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩)))) : ℂ)) *
        ((1 / 2 : ℂ) • (1 - spinFlip N)) := by
    unfold expBondFerm
    have hw := wrapBondZ_eq_neg_spinFlip_jwGammaTilde N
    have hmulP : -(jwGammaTilde N ⟨2 * N, by omega⟩ * jwGammaTilde N ⟨2 * N + 1, by omega⟩) =
        spinFlip N * (sigmaZ ⟨N, Nat.lt_succ_self N⟩ * sigmaZ ⟨0, Nat.zero_lt_succ N⟩) := by
      have h1 := congrArg (spinFlip N * ·) hw
      simp only [Matrix.mul_neg, ← Matrix.mul_assoc, spinFlip_sq, Matrix.one_mul] at h1
      rw [Matrix.mul_assoc] at h1
      exact h1.symm
    rw [sub_eq_add_neg, ← smul_neg, hmulP, spinFlip, sigmaZ, sigmaZ,
      monomialMat_mul, monomialMat_mul]
    ext σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.one_apply,
      spinFlipProjPlus, spinFlip, monomialMat, Matrix.of_apply, Function.comp_apply, id_eq,
      Matrix.sub_apply, smul_eq_mul]
    by_cases h1 : σ = τ
    · subst h1
      have hne_fl : σ ≠ flipAll σ := fun h => by
        have := congrFun h ⟨0, Nat.zero_lt_succ N⟩
        simp [flipAll] at this
      simp only [↓reduceIte, hne_fl, mul_one, mul_zero, add_zero, sub_zero]
      cases σ ⟨N, Nat.lt_succ_self N⟩ <;> cases σ ⟨0, Nat.zero_lt_succ N⟩ <;>
        simp [sBitR, Real.cosh_eq, Real.sinh_eq] <;> ring
    · by_cases h2 : τ = flipAll σ
      · subst h2
        simp only [h1, ↓reduceIte, mul_one, mul_zero, zero_add, zero_sub, mul_neg]
        have hfN : sBit (flipAll σ ⟨N, Nat.lt_succ_self N⟩) = -sBit (σ ⟨N, Nat.lt_succ_self N⟩) := sBit_not _
        have hf0 : sBit (flipAll σ ⟨0, Nat.zero_lt_succ N⟩) = -sBit (σ ⟨0, Nat.zero_lt_succ N⟩) := sBit_not _
        rw [hfN, hf0, neg_mul_neg]
        cases σ ⟨N, Nat.lt_succ_self N⟩ <;> cases σ ⟨0, Nat.zero_lt_succ N⟩ <;>
          simp [sBit, sBitR, Real.sinh_eq] <;> ring
      · simp [h1, h2]
  rw [hwrap, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  · congr 1; funext σ; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  · congr 1; funext σ; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring

private theorem spinCfg_bond_sum (N : ℕ) (β : ℝ) :
    (∑ σ : SpinCfg N, ∏ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ) *
      Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ)))) =
    2 * (2 * Real.sinh β) ^ N := by
  induction N with
  | zero => simp
  | succ m ih =>
    let e : (SpinCfg m) × Bool ≃ SpinCfg (m + 1) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun σ => (Fin.init σ, σ (Fin.last (m + 1)))
        left_inv := fun ⟨σ, b⟩ => by
          ext
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun σ => Fin.snoc_init_self σ }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ σ : SpinCfg m, ∀ b : Bool,
        (∏ j : Fin (m + 1), sBitR ((Fin.snoc σ b : SpinCfg (m + 1)) j.castSucc) *
          sBitR ((Fin.snoc σ b : SpinCfg (m + 1)) j.succ) *
          Real.exp (β * (sBitR ((Fin.snoc σ b : SpinCfg (m + 1)) j.castSucc) *
            sBitR ((Fin.snoc σ b : SpinCfg (m + 1)) j.succ)))) =
        (∏ j : Fin m, sBitR (σ j.castSucc) * sBitR (σ j.succ) *
          Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ)))) *
        (sBitR (σ (Fin.last m)) * sBitR b * Real.exp (β * (sBitR (σ (Fin.last m)) * sBitR b))) := by
      intro σ b
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have h1 : (Fin.snoc σ b : SpinCfg (m + 1)) j.castSucc.castSucc = σ j.castSucc := by
          simp [Fin.snoc_castSucc]
        have h2 : (Fin.snoc σ b : SpinCfg (m + 1)) j.castSucc.succ = σ j.succ := by
          have : j.castSucc.succ = j.succ.castSucc := rfl
          rw [this]
          exact Fin.snoc_castSucc (α := fun _ : Fin (m + 2) => Bool) b σ j.succ
        rw [h1, h2]
      · have h1 : (Fin.snoc σ b : SpinCfg (m + 1)) (Fin.last m).castSucc = σ (Fin.last m) := by
          simp [Fin.snoc_castSucc]
        have h2 : (Fin.snoc σ b : SpinCfg (m + 1)) (Fin.last m).succ = b := by
          have : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [this]; simp [Fin.snoc_last]
        rw [h1, h2]
    simp only [e, Equiv.coe_fn_mk]
    simp_rw [hstep, ← Finset.mul_sum]
    have hlast_sum : ∀ σ : SpinCfg m,
        (∑ b : Bool, sBitR (σ (Fin.last m)) * sBitR b *
          Real.exp (β * (sBitR (σ (Fin.last m)) * sBitR b))) = 2 * Real.sinh β := fun σ => by
      rw [Fintype.sum_bool]
      cases σ (Fin.last m) <;> simp [sBitR, Real.sinh_eq] <;> ring
    simp_rw [hlast_sum, ← Finset.sum_mul, ih]
    ring

/-- Exact agreement `stripTransferFerm N β * P_+ = stripTransferTilde N β * P_+` on `{P_flip = +1}`
and exact `P_flip` trace identity `Tr(P_flip * T̃₀^{ferm}) = (cosh β^*)^N * (2 sinh β)^{N+1}`. -/
theorem stripTransferFerm_proj_and_trace (N : ℕ) (β : ℝ) :
    (stripTransferFerm N β * spinFlipProjPlus N = stripTransferTilde N β * spinFlipProjPlus N) ∧
    (Matrix.trace (spinFlip N * stripTransferFerm N β) =
      (((Real.cosh (betaStar β)) ^ N * (2 * Real.sinh β) ^ (N + 1) : ℝ) : ℂ)) := by
  set Pplus := spinFlipProjPlus N
  set Pminus := (1 / 2 : ℂ) • (1 - spinFlip N)
  have hPplus_sq : Pplus * Pplus = Pplus := by
    dsimp only [Pplus, spinFlipProjPlus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, spinFlip_sq]
    ext σ τ; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hPminus_sq : Pminus * Pminus = Pminus := by
    dsimp only [Pminus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, spinFlip_sq]
    ext σ τ; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hPpm : Pplus * Pminus = 0 := by
    dsimp only [Pplus, Pminus, spinFlipProjPlus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, spinFlip_sq]
    ext σ τ; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have hPmp : Pminus * Pplus = 0 := by
    dsimp only [Pplus, Pminus, spinFlipProjPlus]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, spinFlip_sq]
    ext σ τ; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]; ring
  have hV1_comm_P : stripV1 N (betaStar β) * spinFlip N = spinFlip N * stripV1 N (betaStar β) := by
    ext σ τ
    simp only [Matrix.mul_apply, spinFlip, monomialMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (flipAll τ), Finset.sum_eq_single (flipAll σ)]
    · simp only [flipAll_flipAll, ↓reduceIte, mul_one, one_mul]
      have h := stripV1_flipAll N (betaStar β) (flipAll σ) τ
      rw [flipAll_flipAll] at h
      exact h
    · intro x _ hx; simp [hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hx
      have : τ ≠ flipAll x := fun h => hx (by rw [h, flipAll_flipAll])
      simp [this]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hV1_comm_Pp : stripV1 N (betaStar β) * Pplus = Pplus * stripV1 N (betaStar β) := by
    dsimp only [Pplus, spinFlipProjPlus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hV1_comm_P]
  have hV1_comm_Pm : stripV1 N (betaStar β) * Pminus = Pminus * stripV1 N (betaStar β) := by
    dsimp only [Pminus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hV1_comm_P]
  set V2a := Matrix.diagonal fun σ : SpinCfg N =>
    (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) -
      sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ)
  have hV2_comm_P : ∀ (f : SpinCfg N → ℂ), (∀ σ, f (flipAll σ) = f σ) →
      Matrix.diagonal f * spinFlip N = spinFlip N * Matrix.diagonal f := by
    intro f hf; ext σ τ
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, spinFlip, monomialMat, Matrix.of_apply]
    by_cases h : τ = flipAll σ
    · subst h; simp [hf σ]
    · simp [h]
  have hV2_flip : stripV2 N (β / 2) * spinFlip N = spinFlip N * stripV2 N (β / 2) :=
    hV2_comm_P _ (fun σ => by simp [flipAll, sBitR_not])
  have hV2a_flip : V2a * spinFlip N = spinFlip N * V2a :=
    hV2_comm_P _ (fun σ => by simp [flipAll, sBitR_not])
  have hV2_comm_Pp : stripV2 N (β / 2) * Pplus = Pplus * stripV2 N (β / 2) := by
    dsimp only [Pplus, spinFlipProjPlus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hV2_flip]
  have hV2a_comm_Pm : V2a * Pminus = Pminus * V2a := by
    dsimp only [Pminus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hV2a_flip]
  have hV2_comm_Pm : stripV2 N (β / 2) * Pminus = Pminus * stripV2 N (β / 2) := by
    dsimp only [Pminus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, hV2_flip]
  have hV2a_comm_Pp : V2a * Pplus = Pplus * V2a := by
    dsimp only [Pplus, spinFlipProjPlus]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hV2a_flip]
  have hFerm_decomp : stripTransferFerm N β =
      stripTransferTilde N β * Pplus + (V2a * stripV1 N (betaStar β) * V2a) * Pminus := by
    have h2 := stripV2Ferm_eq_proj_decomp N (β / 2)
    unfold stripTransferFerm stripTransferTilde
    rw [h2]
    have hL : (stripV2 N (β / 2) * Pplus + V2a * Pminus) * stripV1 N (betaStar β) =
        stripV2 N (β / 2) * stripV1 N (betaStar β) * Pplus +
        V2a * stripV1 N (betaStar β) * Pminus := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hV1_comm_Pp.symm, ← Matrix.mul_assoc,
        Matrix.mul_assoc V2a Pminus, hV1_comm_Pm.symm, ← Matrix.mul_assoc]
    rw [hL, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have t1 : (stripV2 N (β / 2) * stripV1 N (betaStar β) * Pplus) * (stripV2 N (β / 2) * Pplus) =
        stripV2 N (β / 2) * stripV1 N (betaStar β) * stripV2 N (β / 2) * Pplus := by
      calc _ = stripV2 N (β / 2) * stripV1 N (betaStar β) * (Pplus * stripV2 N (β / 2)) * Pplus := by
            simp [Matrix.mul_assoc]
        _ = stripV2 N (β / 2) * stripV1 N (betaStar β) * stripV2 N (β / 2) * (Pplus * Pplus) := by
            rw [← hV2_comm_Pp]; simp [Matrix.mul_assoc]
        _ = _ := by rw [hPplus_sq]
    have t2 : (stripV2 N (β / 2) * stripV1 N (betaStar β) * Pplus) * (V2a * Pminus) = 0 := by
      calc _ = stripV2 N (β / 2) * stripV1 N (betaStar β) * (Pplus * V2a) * Pminus := by
            simp [Matrix.mul_assoc]
        _ = stripV2 N (β / 2) * stripV1 N (betaStar β) * V2a * (Pplus * Pminus) := by
            rw [← hV2a_comm_Pp]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPpm, Matrix.mul_zero]
    have t3 : (V2a * stripV1 N (betaStar β) * Pminus) * (stripV2 N (β / 2) * Pplus) = 0 := by
      calc _ = V2a * stripV1 N (betaStar β) * (Pminus * stripV2 N (β / 2)) * Pplus := by
            simp [Matrix.mul_assoc]
        _ = V2a * stripV1 N (betaStar β) * stripV2 N (β / 2) * (Pminus * Pplus) := by
            rw [← hV2_comm_Pm]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hPmp, Matrix.mul_zero]
    have t4 : (V2a * stripV1 N (betaStar β) * Pminus) * (V2a * Pminus) =
        V2a * stripV1 N (betaStar β) * V2a * Pminus := by
      calc _ = V2a * stripV1 N (betaStar β) * (Pminus * V2a) * Pminus := by
            simp [Matrix.mul_assoc]
        _ = V2a * stripV1 N (betaStar β) * V2a * (Pminus * Pminus) := by
            rw [← hV2a_comm_Pm]; simp [Matrix.mul_assoc]
        _ = _ := by rw [hPminus_sq]
    rw [t1, t2, t3, t4, add_zero, zero_add]
  constructor
  · rw [hFerm_decomp, Matrix.add_mul, Matrix.mul_assoc, hPplus_sq, Matrix.mul_assoc, hPmp,
      Matrix.mul_zero, add_zero]
  · -- Compute `Tr(P_flip * T̃₀^{ferm})`
    have hP_Pp : spinFlip N * Pplus = Pplus := by
      dsimp only [Pplus, spinFlipProjPlus]
      simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, spinFlip_sq, add_comm]
    have hP_Pm : spinFlip N * Pminus = -Pminus := by
      dsimp only [Pminus]
      simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, spinFlip_sq]
      ext σ τ; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring
    have hPF : spinFlip N * stripTransferFerm N β =
        stripTransferTilde N β * Pplus - (V2a * stripV1 N (betaStar β) * V2a) * Pminus := by
      rw [hFerm_decomp, Matrix.mul_add, ← Matrix.mul_assoc, ← stripTransferTilde_comm_spinFlip,
        Matrix.mul_assoc, hP_Pp]
      have hcomm_a : (V2a * stripV1 N (betaStar β) * V2a) * spinFlip N =
          spinFlip N * (V2a * stripV1 N (betaStar β) * V2a) := by
        calc V2a * stripV1 N (betaStar β) * V2a * spinFlip N
            = V2a * stripV1 N (betaStar β) * (V2a * spinFlip N) := by simp [Matrix.mul_assoc]
          _ = V2a * (stripV1 N (betaStar β) * spinFlip N) * V2a := by rw [hV2a_flip]; simp [Matrix.mul_assoc]
          _ = (V2a * spinFlip N) * stripV1 N (betaStar β) * V2a := by rw [hV1_comm_P]; simp [Matrix.mul_assoc]
          _ = spinFlip N * (V2a * stripV1 N (betaStar β) * V2a) := by rw [hV2a_flip]; simp [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, ← hcomm_a, Matrix.mul_assoc, hP_Pm, Matrix.mul_neg, sub_eq_add_neg]
    rw [hPF, Matrix.trace_sub]
    have hdiag_flip_zero : ∀ D : SpinCfg N → ℂ,
        Matrix.trace ((Matrix.diagonal D * stripV1 N (betaStar β) * Matrix.diagonal D) * spinFlip N) = 0 := by
      intro D
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (flipAll σ)]
      · rw [diag_mul_mat_mul_diag_apply, stripV1_apply]
        have hne : σ 0 ≠ flipAll σ 0 := by
          change σ 0 ≠ !σ 0
          cases σ 0 <;> simp
        have hne' : σ ⟨0, Nat.zero_lt_succ N⟩ ≠ flipAll σ ⟨0, Nat.zero_lt_succ N⟩ := hne
        simp only [hne', ↓reduceIte, mul_zero, zero_mul]
      · intro x _ hx
        have : σ ≠ flipAll x := fun h => hx (by rw [h, flipAll_flipAll])
        simp [spinFlip, monomialMat, this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have htr1 : Matrix.trace (stripTransferTilde N β * Pplus) =
        (1 / 2 : ℂ) * Matrix.trace (stripTransferTilde N β) := by
      dsimp only [Pplus, spinFlipProjPlus]
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add]
      have hz : Matrix.trace (stripTransferTilde N β * spinFlip N) = 0 := by
        unfold stripTransferTilde stripV2; exact hdiag_flip_zero _
      rw [hz, add_zero, smul_eq_mul]
    have htr2 : Matrix.trace ((V2a * stripV1 N (betaStar β) * V2a) * Pminus) =
        (1 / 2 : ℂ) * Matrix.trace (V2a * stripV1 N (betaStar β) * V2a) := by
      dsimp only [Pminus]
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub,
        hdiag_flip_zero, sub_zero, smul_eq_mul]
    rw [htr1, htr2]
    have hdiag_val : ∀ (D : SpinCfg N → ℂ) (σ : SpinCfg N),
        (Matrix.diagonal D * stripV1 N (betaStar β) * Matrix.diagonal D) σ σ =
        D σ * D σ * (Real.cosh (betaStar β) : ℂ) ^ N := by
      intro D σ
      rw [diag_mul_mat_mul_diag_apply]
      simp only [stripV1_apply, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    simp only [Matrix.trace, Matrix.diag_apply, stripTransferTilde, stripV2, V2a]
    simp_rw [hdiag_val]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hdiff_pt : ∀ σ : SpinCfg N,
        (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) +
            sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) *
          (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) +
            sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) *
          (Real.cosh (betaStar β) : ℂ) ^ N -
        (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) -
            sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) *
          (Real.exp ((β / 2) * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) -
            sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ) *
          (Real.cosh (betaStar β) : ℂ) ^ N =
        ((Real.cosh (betaStar β)) ^ N * (2 * Real.sinh β) *
          (∏ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ) *
            Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ)))) : ℝ) := by
      intro σ
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      rw [← Real.exp_add, ← Real.exp_add]
      set B := ∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)
      set w := sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩)
      have he1 : β / 2 * (B + w) + β / 2 * (B + w) = β * B + β * w := by ring
      have he2 : β / 2 * (B - w) + β / 2 * (B - w) = β * B + -(β * w) := by ring
      rw [he1, he2, Real.exp_add, Real.exp_add]
      have hsinh_w : Real.exp (β * w) - Real.exp (-(β * w)) = 2 * Real.sinh β * w := by
        dsimp only [w]
        cases σ ⟨N, Nat.lt_succ_self N⟩ <;> cases σ ⟨0, Nat.zero_lt_succ N⟩ <;>
          simp [sBitR, Real.sinh_eq] <;> ring
      have hw_prod : w = ∏ j : Fin N, (sBitR (σ j.castSucc) * sBitR (σ j.succ)) := by
        have htel : ∀ k : ℕ, (hk : k ≤ N) →
            (∏ j : Fin k, (sBitR (σ ⟨j.val, by omega⟩) * sBitR (σ ⟨j.val + 1, by omega⟩))) =
              sBitR (σ ⟨0, Nat.zero_lt_succ N⟩) * sBitR (σ ⟨k, by omega⟩) := by
          intro k
          induction k with
          | zero => intro _; simp [sBitR_mul_self]
          | succ m ih =>
            intro hm
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (by omega)]
            calc sBitR (σ ⟨0, Nat.zero_lt_succ N⟩) * sBitR (σ ⟨m, by omega⟩) *
                  (sBitR (σ ⟨m, by omega⟩) * sBitR (σ ⟨m + 1, by omega⟩))
                = sBitR (σ ⟨0, Nat.zero_lt_succ N⟩) *
                  (sBitR (σ ⟨m, by omega⟩) * sBitR (σ ⟨m, by omega⟩)) *
                  sBitR (σ ⟨m + 1, by omega⟩) := by ring
              _ = sBitR (σ ⟨0, Nat.zero_lt_succ N⟩) * sBitR (σ ⟨m + 1, by omega⟩) := by
                  rw [sBitR_mul_self, mul_one]
        have hN := htel N le_rfl
        dsimp only [w]
        rw [mul_comm]
        exact hN.symm
      have hexp_B : Real.exp (β * B) = ∏ j : Fin N, Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ))) := by
        dsimp only [B]; rw [Finset.mul_sum, Real.exp_sum]
      have hprod_comm :
          (∏ j : Fin N, Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ))) *
            (sBitR (σ j.castSucc) * sBitR (σ j.succ))) =
          ∏ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ) *
            Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ))) :=
        Finset.prod_congr rfl fun j _ => by ring
      calc Real.exp (β * B) * Real.exp (β * w) * Real.cosh (betaStar β) ^ N -
              Real.exp (β * B) * Real.exp (-(β * w)) * Real.cosh (betaStar β) ^ N
          = Real.exp (β * B) * (Real.exp (β * w) - Real.exp (-(β * w))) * Real.cosh (betaStar β) ^ N := by ring
        _ = Real.cosh (betaStar β) ^ N * (2 * Real.sinh β) * (Real.exp (β * B) * w) := by
            rw [hsinh_w]; ring
        _ = Real.cosh (betaStar β) ^ N * (2 * Real.sinh β) *
              ((∏ j : Fin N, Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ)))) *
               (∏ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ))) := by rw [hexp_B, hw_prod]
        _ = Real.cosh (betaStar β) ^ N * (2 * Real.sinh β) *
              ∏ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ) *
                Real.exp (β * (sBitR (σ j.castSucc) * sBitR (σ j.succ))) := by
            rw [← Finset.prod_mul_distrib, hprod_comm]
    simp_rw [hdiff_pt, ← Complex.ofReal_sum, ← Finset.mul_sum]
    rw [spinCfg_bond_sum N β]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul]
    congr 1
    ring

/-! ### Kaufman Conjugation Matrices `S₁`, `S₂`, `M₂`, `J` and Block Identity with `robinLaplacian` -/

theorem kaufmanS2_isSymm (N : ℕ) (t : ℝ) : (kaufmanS2 N t).transpose = kaufmanS2 N t := by
  ext a b
  simp only [Matrix.transpose_apply, kaufmanS2, Matrix.of_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h1 : (a.val % 2 = 0 ∧ b.val = a.val + 1) ∨ (b.val % 2 = 0 ∧ a.val = b.val + 1)
    · rw [if_pos h1, if_pos h1.symm]
    · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]

theorem kaufmanS1_isSymm (N : ℕ) (t : ℝ) : (kaufmanS1 N t).transpose = kaufmanS1 N t := by
  ext a b
  simp only [Matrix.transpose_apply, kaufmanS1, Matrix.of_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h1 : (a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
                  (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1)
    · rw [if_pos h1, if_pos h1.symm]
    · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]

theorem kaufmanM2_isSymm (N : ℕ) (β : ℝ) : (kaufmanM2 N β).transpose = kaufmanM2 N β := by
  unfold kaufmanM2
  rw [Matrix.transpose_mul, Matrix.transpose_mul, kaufmanS2_isSymm, kaufmanS1_isSymm,
    Matrix.mul_assoc]

theorem kaufmanJ_sq (N : ℕ) : kaufmanJ N * kaufmanJ N = 1 := by
  unfold kaufmanJ
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext a; split_ifs <;> ring

theorem kaufmanJ_S2_J (N : ℕ) (t : ℝ) :
    kaufmanJ N * kaufmanS2 N t * kaufmanJ N = kaufmanS2 N (-t) := by
  ext a b
  simp only [kaufmanJ, Matrix.diagonal_mul, Matrix.mul_diagonal, kaufmanS2, Matrix.of_apply,
    mul_neg, Real.cosh_neg, Real.sinh_neg]
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; split_ifs <;> ring
  · simp only [h, ↓reduceIte]
    by_cases h1 : (a.val % 2 = 0 ∧ b.val = a.val + 1) ∨ (b.val % 2 = 0 ∧ a.val = b.val + 1)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · have hbm : b.val % 2 ≠ 0 := by omega
        simp [ha, hbm]
      · have ham : a.val % 2 ≠ 0 := by omega
        simp [hb, ham]
    · simp only [h1, ↓reduceIte]; ring

theorem kaufmanJ_S1_J (N : ℕ) (t : ℝ) :
    kaufmanJ N * kaufmanS1 N t * kaufmanJ N = kaufmanS1 N (-t) := by
  ext a b
  simp only [kaufmanJ, Matrix.diagonal_mul, Matrix.mul_diagonal, kaufmanS1, Matrix.of_apply,
    mul_neg, Real.cosh_neg, Real.sinh_neg]
  by_cases h : a = b
  · subst h; simp only [↓reduceIte]; split_ifs <;> ring
  · simp only [h, ↓reduceIte]
    by_cases h1 : (a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
                  (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1)
    · simp only [h1, ↓reduceIte]
      rcases h1 with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩
      · have ham : a.val % 2 ≠ 0 := by omega
        have hbm : b.val % 2 = 0 := by omega
        simp [ham, hbm]
      · have hbm : b.val % 2 ≠ 0 := by omega
        have ham : a.val % 2 = 0 := by omega
        simp [ham, hbm]
    · simp only [h1, ↓reduceIte]; ring

theorem kaufmanS2_mul_neg (N : ℕ) (t : ℝ) : kaufmanS2 N t * kaufmanS2 N (-t) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let p : Fin (2 * (N + 1)) :=
    if h : a.val % 2 = 0 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
  have hp_val : p.val = if a.val % 2 = 0 then a.val + 1 else a.val - 1 := by
    dsimp only [p]; split_ifs <;> rfl
  have hp_ne : p ≠ a := fun he => by
    have hv := congrArg Fin.val he; rw [hp_val] at hv; split_ifs at hv <;> omega
  have hpair : (a.val % 2 = 0 ∧ p.val = a.val + 1) ∨ (p.val % 2 = 0 ∧ a.val = p.val + 1) := by
    rw [hp_val]; split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hsum : ∑ c : Fin (2 * (N + 1)), kaufmanS2 N t a c * kaufmanS2 N (-t) c b =
      kaufmanS2 N t a a * kaufmanS2 N (-t) a b + kaufmanS2 N t a p * kaufmanS2 N (-t) p b := by
    have hzero : ∀ c : Fin (2 * (N + 1)), c ≠ a → c ≠ p → kaufmanS2 N t a c = 0 := by
      intro c hca hcp
      simp only [kaufmanS2, Matrix.of_apply, Ne.symm hca, ↓reduceIte]
      split_ifs with h1
      · exfalso; apply hcp; apply Fin.ext
        rw [hp_val]; rcases h1 with ⟨ha, hc⟩ | ⟨hc, ha⟩ <;> split_ifs <;> omega
      · rfl
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p⟩)]
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase p, kaufmanS2 N t a c * kaufmanS2 N (-t) c b = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 := Finset.mem_erase.mp hc
      have h2 := Finset.mem_erase.mp h1.2
      rw [hzero c h2.1 h1.1, zero_mul]
    rw [hrest, add_zero]
  rw [hsum]
  have haa : kaufmanS2 N t a a = Real.cosh (2 * t) := by simp [kaufmanS2]
  have hap : kaufmanS2 N t a p = Real.sinh (2 * t) := by
    simp [kaufmanS2, hp_ne.symm, hpair]
  rw [haa, hap]
  by_cases hab : a = b
  · subst hab
    have hpa : kaufmanS2 N (-t) p a = -Real.sinh (2 * t) := by
      rw [← kaufmanS2_isSymm, Matrix.transpose_apply]
      simp [kaufmanS2, hp_ne.symm, hpair, mul_neg, Real.sinh_neg]
    have haa' : kaufmanS2 N (-t) a a = Real.cosh (2 * t) := by
      simp [kaufmanS2, mul_neg, Real.cosh_neg]
    rw [haa', hpa]; simp only [↓reduceIte]
    have := Real.cosh_sq_sub_sinh_sq (2 * t)
    linarith
  · simp only [hab, ↓reduceIte]
    by_cases hpb : p = b
    · subst hpb
      have hap' : kaufmanS2 N (-t) a p = -Real.sinh (2 * t) := by
        simp [kaufmanS2, hp_ne.symm, hpair, mul_neg, Real.sinh_neg]
      have hpp' : kaufmanS2 N (-t) p p = Real.cosh (2 * t) := by
        simp [kaufmanS2, mul_neg, Real.cosh_neg]
      rw [hap', hpp']; ring
    · have h1 : kaufmanS2 N (-t) a b = 0 := by
        simp only [kaufmanS2, Matrix.of_apply, hab, ↓reduceIte]
        split_ifs with hc
        · exfalso; apply hpb; apply Fin.ext
          rw [hp_val]; rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> split_ifs <;> omega
        · rfl
      have h2 : kaufmanS2 N (-t) p b = 0 := by
        simp only [kaufmanS2, Matrix.of_apply, hpb, ↓reduceIte]
        split_ifs with hc
        · exfalso; apply hab; apply Fin.ext
          rcases hc with ⟨hp, hb⟩ | ⟨hb, hp⟩
          · rw [hp_val] at hp hb; split_ifs at hp hb <;> omega
          · rw [hp_val] at hp; split_ifs at hp <;> omega
        · rfl
      rw [h1, h2]; ring

theorem kaufmanS1_mul_neg (N : ℕ) (t : ℝ) : kaufmanS1 N t * kaufmanS1 N (-t) = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hbd : a.val = 0 ∨ a.val = 2 * N + 1
  · have hrow : ∀ c : Fin (2 * (N + 1)), kaufmanS1 N t a c = if a = c then 1 else 0 := by
      intro c
      simp only [kaufmanS1, Matrix.of_apply]
      by_cases hac : a = c
      · simp only [hac, ↓reduceIte]; rw [← hac]; simp only [hbd, ↓reduceIte]
      · simp only [hac, ↓reduceIte]
        split_ifs with hc
        · exfalso; rcases hc with ⟨ha, _, hlt⟩ | ⟨hc, ha, _⟩ <;> rcases hbd with h0 | hN <;> omega
        · rfl
    simp_rw [hrow]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, one_mul, kaufmanS1, Matrix.of_apply]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; rw [← hab]; simp only [hbd, ↓reduceIte]
      · simp only [hab, ↓reduceIte]
        split_ifs with hc
        · exfalso; rcases hc with ⟨ha, _, hlt⟩ | ⟨hb, ha, _⟩ <;> rcases hbd with h0 | hN <;> omega
        · rfl
    · intro c _ hca; simp [Ne.symm hca]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · push Not at hbd
    have hbd_not : ¬(a.val = 0 ∨ a.val = 2 * N + 1) := by tauto
    let p : Fin (2 * (N + 1)) :=
      if h : a.val % 2 = 1 then ⟨a.val + 1, by omega⟩ else ⟨a.val - 1, by omega⟩
    have hp_val : p.val = if a.val % 2 = 1 then a.val + 1 else a.val - 1 := by
      dsimp only [p]; split_ifs <;> rfl
    have hp_ne : p ≠ a := fun he => by
      have hv := congrArg Fin.val he; rw [hp_val] at hv; split_ifs at hv <;> omega
    have hpair : (a.val % 2 = 1 ∧ p.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
                 (p.val % 2 = 1 ∧ a.val = p.val + 1 ∧ p.val < 2 * N + 1) := by
      rw [hp_val]; split_ifs with h
      · exact Or.inl ⟨h, rfl, by omega⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩
    have hsum : ∑ c : Fin (2 * (N + 1)), kaufmanS1 N t a c * kaufmanS1 N (-t) c b =
        kaufmanS1 N t a a * kaufmanS1 N (-t) a b + kaufmanS1 N t a p * kaufmanS1 N (-t) p b := by
      have hzero : ∀ c : Fin (2 * (N + 1)), c ≠ a → c ≠ p → kaufmanS1 N t a c = 0 := by
        intro c hca hcp
        simp only [kaufmanS1, Matrix.of_apply, Ne.symm hca, ↓reduceIte]
        split_ifs with hc
        · exfalso; apply hcp; apply Fin.ext
          rw [hp_val]; rcases hc with ⟨ha, hcv, _⟩ | ⟨hcv, ha, _⟩ <;> split_ifs <;> omega
        · rfl
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ p⟩)]
      have hrest : ∑ c ∈ (Finset.univ.erase a).erase p, kaufmanS1 N t a c * kaufmanS1 N (-t) c b = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have h1 := Finset.mem_erase.mp hc
        have h2 := Finset.mem_erase.mp h1.2
        rw [hzero c h2.1 h1.1, zero_mul]
      rw [hrest, add_zero]
    rw [hsum]
    have haa : kaufmanS1 N t a a = Real.cosh (2 * t) := by
      simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, hbd_not]
    have hap : kaufmanS1 N t a p = -Real.sinh (2 * t) := by
      simp only [kaufmanS1, Matrix.of_apply, hp_ne.symm, ↓reduceIte, hpair]
    rw [haa, hap]
    by_cases hab : a = b
    · subst hab
      have haa' : kaufmanS1 N (-t) a a = Real.cosh (2 * t) := by
        simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, hbd_not, mul_neg, Real.cosh_neg]
      have hpa : kaufmanS1 N (-t) p a = Real.sinh (2 * t) := by
        rw [← kaufmanS1_isSymm, Matrix.transpose_apply]
        simp only [kaufmanS1, Matrix.of_apply, hp_ne.symm, ↓reduceIte, hpair, mul_neg,
          Real.sinh_neg, neg_neg]
      rw [haa', hpa]; simp only [↓reduceIte]
      have := Real.cosh_sq_sub_sinh_sq (2 * t)
      linarith
    · simp only [hab, ↓reduceIte]
      by_cases hpb : p = b
      · subst hpb
        have hap' : kaufmanS1 N (-t) a p = Real.sinh (2 * t) := by
          simp only [kaufmanS1, Matrix.of_apply, hp_ne.symm, ↓reduceIte, hpair, mul_neg,
            Real.sinh_neg, neg_neg]
        have hp_nbd : ¬(p.val = 0 ∨ p.val = 2 * N + 1) := by
          have ha_lt := a.isLt
          have ha0 := hbd.1
          have haN := hbd.2
          rintro (h1 | h2)
          · rw [hp_val] at h1; split_ifs at h1 <;> omega
          · rw [hp_val] at h2; split_ifs at h2 <;> omega
        have hpp' : kaufmanS1 N (-t) p p = Real.cosh (2 * t) := by
          simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, hp_nbd, mul_neg, Real.cosh_neg]
        rw [hap', hpp']; ring
      · have h1 : kaufmanS1 N (-t) a b = 0 := by
          simp only [kaufmanS1, Matrix.of_apply, hab, ↓reduceIte]
          split_ifs with hc
          · exfalso; apply hpb; apply Fin.ext
            rw [hp_val]; rcases hc with ⟨ha, hb, _⟩ | ⟨hb, ha, _⟩ <;> split_ifs <;> omega
          · rfl
        have h2 : kaufmanS1 N (-t) p b = 0 := by
          simp only [kaufmanS1, Matrix.of_apply, hpb, ↓reduceIte]
          split_ifs with hc
          · exfalso; apply hab; apply Fin.ext
            rcases hc with ⟨hp, hb, _⟩ | ⟨hb, hp, _⟩
            · rw [hp_val] at hp hb; split_ifs at hp hb <;> omega
            · rw [hp_val] at hp; split_ifs at hp <;> omega
          · rfl
        rw [h1, h2]; ring

/-- Symplectic-like inversion symmetry `J M₂ J * M₂ = 1`. -/
theorem kaufmanM2_J_inv (N : ℕ) (β : ℝ) :
    (kaufmanJ N * kaufmanM2 N β * kaufmanJ N) * kaufmanM2 N β = 1 := by
  have hJMJ : kaufmanJ N * kaufmanM2 N β * kaufmanJ N =
      kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) := by
    unfold kaufmanM2
    calc kaufmanJ N * (kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2)) * kaufmanJ N
        = (kaufmanJ N * kaufmanS2 N (β / 2) * kaufmanJ N) *
          (kaufmanJ N * kaufmanS1 N (betaStar β) * kaufmanJ N) *
          (kaufmanJ N * kaufmanS2 N (β / 2) * kaufmanJ N) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (kaufmanJ N) (kaufmanJ N), kaufmanJ_sq, Matrix.one_mul,
                ← Matrix.mul_assoc (kaufmanJ N) (kaufmanJ N), kaufmanJ_sq, Matrix.one_mul]
      _ = kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2)) := by
            rw [kaufmanJ_S2_J, kaufmanJ_S1_J]
  rw [hJMJ]
  unfold kaufmanM2
  calc (kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) * kaufmanS2 N (-(β / 2))) *
        (kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2))
      = kaufmanS2 N (-(β / 2)) * kaufmanS1 N (-betaStar β) *
        (kaufmanS2 N (-(β / 2)) * kaufmanS2 N (β / 2)) *
        kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2) := by simp [Matrix.mul_assoc]
    _ = kaufmanS2 N (-(β / 2)) * (kaufmanS1 N (-betaStar β) * kaufmanS1 N (betaStar β)) *
        kaufmanS2 N (β / 2) := by
        have h2 := kaufmanS2_mul_neg N (-(β / 2)); rw [neg_neg] at h2
        rw [h2, Matrix.mul_one]; simp [Matrix.mul_assoc]
    _ = kaufmanS2 N (-(β / 2)) * kaufmanS2 N (β / 2) := by
        have h1 := kaufmanS1_mul_neg N (-betaStar β); rw [neg_neg] at h1
        rw [h1, Matrix.mul_one]
    _ = 1 := by
        have h2 := kaufmanS2_mul_neg N (-(β / 2)); rw [neg_neg] at h2
        exact h2

/-- **Exact Kaufman conjugation theorem:**
`stripTransferFerm N β * γ̃_a * stripTransferFermInv N β = ∑_b (kaufmanM2 N β a b : ℂ) • γ̃_b`. -/
theorem kaufman_conjugation (N : ℕ) (β : ℝ) (a : Fin (2 * (N + 1))) :
    stripTransferFerm N β * jwGammaTilde N a * stripTransferFermInv N β =
      ∑ b : Fin (2 * (N + 1)), (kaufmanM2 N β a b : ℂ) • jwGammaTilde N b := by
  -- Step 1: conjugation by `stripV2Ferm N t` gives `kaufmanS2 N t`
  have hconj_V2 : ∀ (t : ℝ) (x : Fin (2 * (N + 1))),
      stripV2Ferm N t * jwGammaTilde N x * stripV2Ferm N (-t) =
        ∑ y : Fin (2 * (N + 1)), (kaufmanS2 N t x y : ℂ) • jwGammaTilde N y := by
    intro t x
    -- Isolate the single factor `j = x / 2` in `stripV2Ferm N t` since all other factors commute with `γ̃ x`!
    set j0 : Fin (N + 1) := ⟨x.val / 2, by omega⟩
    have hj0_val : j0.val = x.val / 2 := rfl
    have hcomm_other : ∀ j : Fin (N + 1), j ≠ j0 →
        expBondFerm N t j * jwGammaTilde N x = jwGammaTilde N x * expBondFerm N t j := by
      intro j hj
      have hjne : j.val ≠ x.val / 2 := fun h => hj (Fin.ext (by rw [hj0_val]; exact h))
      have hne1 : (⟨2 * j.val, by omega⟩ : Fin (2 * (N + 1))) ≠ x :=
        fun h => by have hv : 2 * j.val = x.val := congrArg Fin.val h; omega
      have hne2 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ x :=
        fun h => by have hv : 2 * j.val + 1 = x.val := congrArg Fin.val h; omega
      have c1 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne1)
      have c2 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne2)
      unfold expBondFerm
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      congr 2
      calc jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N x
          = jwGammaTilde N ⟨2 * j.val, by omega⟩ * (jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N x) := by
            simp [Matrix.mul_assoc]
        _ = jwGammaTilde N ⟨2 * j.val, by omega⟩ * (-(jwGammaTilde N x * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩)) := by
            rw [c2]
        _ = -(jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N x) * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ := by
            simp [Matrix.mul_assoc]
        _ = -(-(jwGammaTilde N x * jwGammaTilde N ⟨2 * j.val, by omega⟩)) * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ := by
            rw [c1]
        _ = jwGammaTilde N x * (jwGammaTilde N ⟨2 * j.val, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩) := by
            simp [Matrix.mul_assoc]
    -- Reduce full foldl conjugation to single factor `j0`
    have hfold_red : ∀ (l : List (Fin (N + 1))), l.Nodup → j0 ∈ l →
        (l.foldl (fun acc j => acc * expBondFerm N t j) 1) * jwGammaTilde N x *
        (l.foldl (fun acc j => acc * expBondFerm N (-t) j) 1) =
        expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0 := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ h; simp at h
      | append_singleton l j ih =>
        intro hnd hmem
        have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
        have hj_notin : j ∉ l := fun hm =>
          (List.nodup_append.mp hnd).2.2 j hm j (List.mem_singleton_self j) rfl
        rw [List.foldl_concat, List.foldl_concat]
        by_cases hjj0 : j = j0
        · rw [hjj0] at hj_notin ⊢
          have hMove : (l.foldl (fun acc i => acc * expBondFerm N t i) 1) *
              (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) =
              (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) *
              (l.foldl (fun acc i => acc * expBondFerm N t i) 1) :=
            (foldl_comm_left (expBondFerm N t) _ l fun i hi => by
              have hij : i ≠ j0 := fun he => hj_notin (he ▸ hi)
              calc (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) * expBondFerm N t i
                  = expBondFerm N t j0 * jwGammaTilde N x * (expBondFerm N (-t) j0 * expBondFerm N t i) := by
                    simp [Matrix.mul_assoc]
                _ = expBondFerm N t j0 * (jwGammaTilde N x * expBondFerm N t i) * expBondFerm N (-t) j0 := by
                    rw [(expBondFerm_comm N t (-t) i j0).symm]; simp [Matrix.mul_assoc]
                _ = (expBondFerm N t j0 * expBondFerm N t i) * jwGammaTilde N x * expBondFerm N (-t) j0 := by
                    rw [(hcomm_other i hij).symm]; simp [Matrix.mul_assoc]
                _ = expBondFerm N t i * (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) := by
                    rw [expBondFerm_comm N t t j0 i]; simp [Matrix.mul_assoc]).symm
          have hMove2 : (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) * expBondFerm N (-t) j0 =
              expBondFerm N (-t) j0 * (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) :=
            (foldl_comm_left (expBondFerm N (-t)) (expBondFerm N (-t) j0) l
              (fun i _ => expBondFerm_comm N (-t) (-t) j0 i)).symm
          have hinv_l : (l.foldl (fun acc i => acc * expBondFerm N t i) 1) *
              (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) = 1 :=
            foldl_mul_comm_inv (expBondFerm N t) (expBondFerm N (-t))
              (expBondFerm_comm N t t) (expBondFerm_comm N t (-t)) (expBondFerm_mul_neg N t) l
          calc (l.foldl (fun acc i => acc * expBondFerm N t i) 1 * expBondFerm N t j0) *
                jwGammaTilde N x *
                (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1 * expBondFerm N (-t) j0)
              = (l.foldl (fun acc i => acc * expBondFerm N t i) 1) *
                (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) *
                (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) := by
                rw [hMove2]; simp [Matrix.mul_assoc]
            _ = (expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0) *
                ((l.foldl (fun acc i => acc * expBondFerm N t i) 1) *
                 (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1)) := by
                rw [hMove, Matrix.mul_assoc]
            _ = expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0 := by
                rw [hinv_l, Matrix.mul_one]
        · have hj0_l : j0 ∈ l := by
            rcases List.mem_append.mp hmem with h | h
            · exact h
            · exact absurd (List.mem_singleton.mp h).symm hjj0
          have hMove_l : expBondFerm N t j * (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) =
              (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) * expBondFerm N t j :=
            foldl_comm_left (expBondFerm N (-t)) (expBondFerm N t j) l
              (fun i _ => expBondFerm_comm N t (-t) j i)
          calc (l.foldl (fun acc i => acc * expBondFerm N t i) 1 * expBondFerm N t j) *
                jwGammaTilde N x *
                (l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1 * expBondFerm N (-t) j)
              = l.foldl (fun acc i => acc * expBondFerm N t i) 1 *
                (expBondFerm N t j * jwGammaTilde N x) *
                l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1 * expBondFerm N (-t) j := by
                simp [Matrix.mul_assoc]
            _ = l.foldl (fun acc i => acc * expBondFerm N t i) 1 * jwGammaTilde N x *
                (expBondFerm N t j * l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) *
                expBondFerm N (-t) j := by
                rw [hcomm_other j hjj0]; simp [Matrix.mul_assoc]
            _ = (l.foldl (fun acc i => acc * expBondFerm N t i) 1 * jwGammaTilde N x *
                l.foldl (fun acc i => acc * expBondFerm N (-t) i) 1) *
                (expBondFerm N t j * expBondFerm N (-t) j) := by
                rw [hMove_l]; simp [Matrix.mul_assoc]
            _ = expBondFerm N t j0 * jwGammaTilde N x * expBondFerm N (-t) j0 := by
                rw [expBondFerm_mul_neg, Matrix.mul_one, ih hnd_l hj0_l]
    rw [stripV2Ferm, stripV2Ferm, hfold_red (List.finRange (N + 1)) (List.nodup_finRange _) (List.mem_finRange j0)]
    -- Compute the 2×2 conjugation on `(2 j0, 2 j0 + 1)`
    set A := jwGammaTilde N ⟨2 * j0.val, by omega⟩
    set B := jwGammaTilde N ⟨2 * j0.val + 1, by omega⟩
    have hA2 : A * A = 1 := by simpa [A] using jwGammaTilde_sq N ⟨2 * j0.val, by omega⟩
    have hB2 : B * B = -1 := by
      have := jwGammaTilde_sq N ⟨2 * j0.val + 1, by omega⟩
      have hodd : (2 * j0.val + 1) % 2 ≠ 0 := by omega
      simpa [B, hodd] using this
    have hBA : B * A = -(A * B) :=
      eq_neg_of_add_eq_zero_right (jwGammaTilde_anticomm N (by intro h; have := congrArg Fin.val h; simp at this))
    have hAB_A : (A * B) * A = -B := by rw [Matrix.mul_assoc, hBA, Matrix.mul_neg, ← Matrix.mul_assoc, hA2, Matrix.one_mul]
    have hA_AB : A * (A * B) = B := by rw [← Matrix.mul_assoc, hA2, Matrix.one_mul]
    have hAB_B : (A * B) * B = -A := by rw [Matrix.mul_assoc, hB2, Matrix.mul_neg, Matrix.mul_one]
    have hB_AB : B * (A * B) = A := by rw [← Matrix.mul_assoc, hBA, Matrix.neg_mul, Matrix.mul_assoc, hB2, Matrix.mul_neg, Matrix.mul_one, neg_neg]
    have hch2 : (Real.cosh (2 * t) : ℂ) = (Real.cosh t : ℂ) ^ 2 + (Real.sinh t : ℂ) ^ 2 := by
      have h : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
        linarith [Real.cosh_two_mul t, Real.cosh_sq_sub_sinh_sq t]
      exact_mod_cast h
    have hsh2 : (Real.sinh (2 * t) : ℂ) = 2 * (Real.sinh t : ℂ) * (Real.cosh t : ℂ) := by
      exact_mod_cast Real.sinh_two_mul t
    let partner : Fin (2 * (N + 1)) :=
      if h : x.val % 2 = 0 then ⟨2 * j0.val + 1, by omega⟩ else ⟨2 * j0.val, by omega⟩
    have hp_val : partner.val = if x.val % 2 = 0 then 2 * j0.val + 1 else 2 * j0.val := by
      dsimp only [partner]; split_ifs <;> rfl
    have hp_ne : partner ≠ x := fun he => by
      have hv := congrArg Fin.val he; rw [hp_val, hj0_val] at hv; split_ifs at hv <;> omega
    have hpair_x : (x.val % 2 = 0 ∧ partner.val = x.val + 1) ∨ (partner.val % 2 = 0 ∧ x.val = partner.val + 1) := by
      rw [hp_val, hj0_val]; split_ifs with h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have hrhs : ∑ y : Fin (2 * (N + 1)), (kaufmanS2 N t x y : ℂ) • jwGammaTilde N y =
        (Real.cosh (2 * t) : ℂ) • jwGammaTilde N x + (Real.sinh (2 * t) : ℂ) • jwGammaTilde N partner := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ partner⟩)]
      have hrest : ∑ y ∈ (Finset.univ.erase x).erase partner,
          (kaufmanS2 N t x y : ℂ) • jwGammaTilde N y = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have h1 := Finset.mem_erase.mp hy
        have h2 := Finset.mem_erase.mp h1.2
        have h0 : kaufmanS2 N t x y = 0 := by
          simp only [kaufmanS2, Matrix.of_apply, Ne.symm h2.1, ↓reduceIte]
          split_ifs with hc
          · exfalso; apply h1.1; apply Fin.ext
            rw [hp_val, hj0_val]; rcases hc with ⟨hx, hyx⟩ | ⟨hy0, hxy⟩ <;> split_ifs <;> omega
          · rfl
        simp [h0]
      have hxx : kaufmanS2 N t x x = Real.cosh (2 * t) := by simp [kaufmanS2]
      have hxp : kaufmanS2 N t x partner = Real.sinh (2 * t) := by
        simp [kaufmanS2, hp_ne.symm, hpair_x]
      rw [hrest, add_zero, hxx, hxp]
    rw [hrhs]
    unfold expBondFerm
    rw [show jwGammaTilde N ⟨2 * j0.val, by omega⟩ = A from rfl,
        show jwGammaTilde N ⟨2 * j0.val + 1, by omega⟩ = B from rfl]
    rw [Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
    by_cases hxe : x.val % 2 = 0
    · have hxA : jwGammaTilde N x = A := by
        dsimp only [A]; congr 1; apply Fin.ext; change x.val = 2 * (x.val / 2); omega
      have hpB : jwGammaTilde N partner = B := by
        dsimp only [partner]; rw [dif_pos hxe]
      rw [hxA, hpB]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_neg, smul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, neg_neg,
        hAB_A, hA_AB, hAB_B, hB_AB]
      rw [hch2, hsh2]
      ext σ τ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    · have hxB : jwGammaTilde N x = B := by
        dsimp only [B]; congr 1; apply Fin.ext; change x.val = 2 * (x.val / 2) + 1; omega
      have hpA : jwGammaTilde N partner = A := by
        dsimp only [partner]; rw [dif_neg hxe]
      rw [hxB, hpA]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub, smul_neg, smul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, neg_neg,
        hAB_A, hA_AB, hAB_B, hB_AB]
      rw [hch2, hsh2]
      ext σ τ
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  -- Step 2: conjugation by `stripV1 N t` gives `kaufmanS1 N t`
  have hconj_V1 : ∀ (t : ℝ) (x : Fin (2 * (N + 1))),
      stripV1 N t * jwGammaTilde N x * stripV1 N (-t) =
        ∑ y : Fin (2 * (N + 1)), (kaufmanS1 N t x y : ℂ) • jwGammaTilde N y := by
    intro t x
    have hcomm_X : ∀ j : Fin N, x.val ≠ 2 * j.val + 1 → x.val ≠ 2 * j.val + 2 →
        expSigmaX t j.succ * jwGammaTilde N x = jwGammaTilde N x * expSigmaX t j.succ := by
      intro j h1 h2
      have hne1 : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ x := fun h => h1 (congrArg Fin.val h).symm
      have hne2 : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * (N + 1))) ≠ x := fun h => h2 (congrArg Fin.val h).symm
      have c1 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne1)
      have c2 := eq_neg_of_add_eq_zero_left (jwGammaTilde_anticomm N hne2)
      unfold expSigmaX
      rw [sigmaX_eq_neg_jwGammaTilde N j]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg]
      congr 3
      calc jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩ * jwGammaTilde N x
          = jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * (jwGammaTilde N ⟨2 * j.val + 2, by omega⟩ * jwGammaTilde N x) := by
            simp [Matrix.mul_assoc]
        _ = jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * (-(jwGammaTilde N x * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩)) := by
            rw [c2]
        _ = -(jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N x) * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩ := by
            simp [Matrix.mul_assoc]
        _ = -(-(jwGammaTilde N x * jwGammaTilde N ⟨2 * j.val + 1, by omega⟩)) * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩ := by
            rw [c1]
        _ = jwGammaTilde N x * (jwGammaTilde N ⟨2 * j.val + 1, by omega⟩ * jwGammaTilde N ⟨2 * j.val + 2, by omega⟩) := by
            simp [Matrix.mul_assoc]
    by_cases hbd : x.val = 0 ∨ x.val = 2 * N + 1
    · -- Boundary indices `0` and `2N + 1` commute with EVERY factor of `stripV1`!
      have hcomm_all : (stripV1 N t) * jwGammaTilde N x = jwGammaTilde N x * (stripV1 N t) :=
        (foldl_comm_left (fun j : Fin N => expSigmaX t j.succ) (jwGammaTilde N x) (List.finRange N)
          fun j _ => (hcomm_X j (by rcases hbd with h | h <;> omega) (by rcases hbd with h | h <;> omega)).symm).symm
      rw [hcomm_all, Matrix.mul_assoc, stripV1_mul_neg, Matrix.mul_one]
      rw [Finset.sum_eq_single x]
      · simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, hbd, Complex.ofReal_one, one_smul]
      · intro y _ hyx
        have h0 : kaufmanS1 N t x y = 0 := by
          simp only [kaufmanS1, Matrix.of_apply, hyx.symm, ↓reduceIte]
          split_ifs with hc
          · exfalso; rcases hc with ⟨hx, _, hlt⟩ | ⟨hy, hx, _⟩ <;> rcases hbd with h | h <;> omega
          · rfl
        simp [h0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · push Not at hbd
      have hbd_not : ¬(x.val = 0 ∨ x.val = 2 * N + 1) := by tauto
      set j0 : Fin N := ⟨(x.val - 1) / 2, by omega⟩
      have hj0_val : j0.val = (x.val - 1) / 2 := rfl
      have hcomm_other : ∀ j : Fin N, j ≠ j0 →
          expSigmaX t j.succ * jwGammaTilde N x = jwGammaTilde N x * expSigmaX t j.succ := by
        intro j hj
        have hjne : j.val ≠ (x.val - 1) / 2 := fun h => hj (Fin.ext (by rw [hj0_val]; exact h))
        exact hcomm_X j (by omega) (by omega)
      have hfold_red : ∀ (l : List (Fin N)), l.Nodup → j0 ∈ l →
          (l.foldl (fun acc j => acc * expSigmaX t j.succ) 1) * jwGammaTilde N x *
          (l.foldl (fun acc j => acc * expSigmaX (-t) j.succ) 1) =
          expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro _ h; simp at h
        | append_singleton l j ih =>
          intro hnd hmem
          have hnd_l : l.Nodup := (List.nodup_append.mp hnd).1
          have hj_notin : j ∉ l := fun hm =>
            (List.nodup_append.mp hnd).2.2 j hm j (List.mem_singleton_self j) rfl
          rw [List.foldl_concat, List.foldl_concat]
          by_cases hjj0 : j = j0
          · rw [hjj0] at hj_notin ⊢
            have hMove : (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1) *
                (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) =
                (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) *
                (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1) :=
              (foldl_comm_left (fun i : Fin N => expSigmaX t i.succ) _ l fun i hi => by
                have hij : i ≠ j0 := fun he => hj_notin (he ▸ hi)
                calc (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) * expSigmaX t i.succ
                    = expSigmaX t j0.succ * jwGammaTilde N x * (expSigmaX (-t) j0.succ * expSigmaX t i.succ) := by
                      simp [Matrix.mul_assoc]
                  _ = expSigmaX t j0.succ * (jwGammaTilde N x * expSigmaX t i.succ) * expSigmaX (-t) j0.succ := by
                      rw [(expSigmaX_comm t (-t) i.succ j0.succ).symm]; simp [Matrix.mul_assoc]
                  _ = (expSigmaX t j0.succ * expSigmaX t i.succ) * jwGammaTilde N x * expSigmaX (-t) j0.succ := by
                      rw [(hcomm_other i hij).symm]; simp [Matrix.mul_assoc]
                  _ = expSigmaX t i.succ * (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) := by
                      rw [expSigmaX_comm t t j0.succ i.succ]; simp [Matrix.mul_assoc]).symm
            have hMove2 : (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) * expSigmaX (-t) j0.succ =
                expSigmaX (-t) j0.succ * (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) :=
              (foldl_comm_left (fun i : Fin N => expSigmaX (-t) i.succ) (expSigmaX (-t) j0.succ) l
                (fun i _ => expSigmaX_comm (-t) (-t) j0.succ i.succ)).symm
            have hinv_l : (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1) *
                (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) = 1 :=
              foldl_mul_comm_inv (fun i : Fin N => expSigmaX t i.succ) (fun i : Fin N => expSigmaX (-t) i.succ)
                (fun i k => expSigmaX_comm t t i.succ k.succ)
                (fun i k => expSigmaX_comm t (-t) i.succ k.succ)
                (fun i => expSigmaX_mul_neg t i.succ) l
            calc (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1 * expSigmaX t j0.succ) *
                  jwGammaTilde N x *
                  (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1 * expSigmaX (-t) j0.succ)
                = (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1) *
                  (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) *
                  (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) := by
                  rw [hMove2]; simp [Matrix.mul_assoc]
              _ = (expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ) *
                  ((l.foldl (fun acc i => acc * expSigmaX t i.succ) 1) *
                   (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1)) := by
                  rw [hMove, Matrix.mul_assoc]
              _ = expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ := by
                  rw [hinv_l, Matrix.mul_one]
          · have hj0_l : j0 ∈ l := by
              rcases List.mem_append.mp hmem with h | h
              · exact h
              · exact absurd (List.mem_singleton.mp h).symm hjj0
            have hMove_l : expSigmaX t j.succ * (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) =
                (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) * expSigmaX t j.succ :=
              foldl_comm_left (fun i : Fin N => expSigmaX (-t) i.succ) (expSigmaX t j.succ) l
                (fun i _ => expSigmaX_comm t (-t) j.succ i.succ)
            calc (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1 * expSigmaX t j.succ) *
                  jwGammaTilde N x *
                  (l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1 * expSigmaX (-t) j.succ)
                = l.foldl (fun acc i => acc * expSigmaX t i.succ) 1 *
                  (expSigmaX t j.succ * jwGammaTilde N x) *
                  l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1 * expSigmaX (-t) j.succ := by
                  simp [Matrix.mul_assoc]
              _ = l.foldl (fun acc i => acc * expSigmaX t i.succ) 1 * jwGammaTilde N x *
                  (expSigmaX t j.succ * l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) *
                  expSigmaX (-t) j.succ := by
                  rw [hcomm_other j hjj0]; simp [Matrix.mul_assoc]
              _ = (l.foldl (fun acc i => acc * expSigmaX t i.succ) 1 * jwGammaTilde N x *
                  l.foldl (fun acc i => acc * expSigmaX (-t) i.succ) 1) *
                  (expSigmaX t j.succ * expSigmaX (-t) j.succ) := by
                  rw [hMove_l]; simp [Matrix.mul_assoc]
              _ = expSigmaX t j0.succ * jwGammaTilde N x * expSigmaX (-t) j0.succ := by
                  rw [expSigmaX_mul_neg, Matrix.mul_one, ih hnd_l hj0_l]
      rw [stripV1, stripV1, hfold_red (List.finRange N) (List.nodup_finRange _) (List.mem_finRange j0)]
      -- Compute the 2×2 conjugation on `(2 j0 + 1, 2 j0 + 2)`
      set B := jwGammaTilde N ⟨2 * j0.val + 1, by omega⟩
      set A := jwGammaTilde N ⟨2 * j0.val + 2, by omega⟩
      have hB2 : B * B = -1 := by
        have := jwGammaTilde_sq N ⟨2 * j0.val + 1, by omega⟩
        have hodd : (2 * j0.val + 1) % 2 ≠ 0 := by omega
        simpa [B, hodd] using this
      have hA2 : A * A = 1 := by
        have := jwGammaTilde_sq N ⟨2 * j0.val + 2, by omega⟩
        have hev : (2 * j0.val + 2) % 2 = 0 := by omega
        simpa [A, hev] using this
      have hAB : A * B = -(B * A) :=
        eq_neg_of_add_eq_zero_right (jwGammaTilde_anticomm N (by intro h; have := congrArg Fin.val h; simp at this))
      have hBA_B : (B * A) * B = A := by rw [Matrix.mul_assoc, hAB, Matrix.mul_neg, ← Matrix.mul_assoc, hB2, Matrix.neg_mul, Matrix.one_mul, neg_neg]
      have hB_BA : B * (B * A) = -A := by rw [← Matrix.mul_assoc, hB2, Matrix.neg_mul, Matrix.one_mul]
      have hBA_A : (B * A) * A = B := by rw [Matrix.mul_assoc, hA2, Matrix.mul_one]
      have hA_BA : A * (B * A) = -B := by rw [← Matrix.mul_assoc, hAB, Matrix.neg_mul, Matrix.mul_assoc, hA2, Matrix.mul_one]
      have hch2 : (Real.cosh (2 * t) : ℂ) = (Real.cosh t : ℂ) ^ 2 + (Real.sinh t : ℂ) ^ 2 := by
        have h : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
          linarith [Real.cosh_two_mul t, Real.cosh_sq_sub_sinh_sq t]
        exact_mod_cast h
      have hsh2 : (Real.sinh (2 * t) : ℂ) = 2 * (Real.sinh t : ℂ) * (Real.cosh t : ℂ) := by
        exact_mod_cast Real.sinh_two_mul t
      let partner : Fin (2 * (N + 1)) :=
        if h : x.val % 2 = 1 then ⟨2 * j0.val + 2, by omega⟩ else ⟨2 * j0.val + 1, by omega⟩
      have hp_val : partner.val = if x.val % 2 = 1 then 2 * j0.val + 2 else 2 * j0.val + 1 := by
        dsimp only [partner]; split_ifs <;> rfl
      have hp_ne : partner ≠ x := fun he => by
        have hv := congrArg Fin.val he; rw [hp_val, hj0_val] at hv; split_ifs at hv <;> omega
      have hpair_x : (x.val % 2 = 1 ∧ partner.val = x.val + 1 ∧ x.val < 2 * N + 1) ∨
                     (partner.val % 2 = 1 ∧ x.val = partner.val + 1 ∧ partner.val < 2 * N + 1) := by
        rw [hp_val, hj0_val]; split_ifs with h
        · exact Or.inl ⟨h, by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
      have hrhs : ∑ y : Fin (2 * (N + 1)), (kaufmanS1 N t x y : ℂ) • jwGammaTilde N y =
          (Real.cosh (2 * t) : ℂ) • jwGammaTilde N x + (-(Real.sinh (2 * t) : ℂ)) • jwGammaTilde N partner := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_univ partner⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase x).erase partner,
            (kaufmanS1 N t x y : ℂ) • jwGammaTilde N y = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have h1 := Finset.mem_erase.mp hy
          have h2 := Finset.mem_erase.mp h1.2
          have h0 : kaufmanS1 N t x y = 0 := by
            simp only [kaufmanS1, Matrix.of_apply, Ne.symm h2.1, ↓reduceIte]
            split_ifs with hc
            · exfalso; apply h1.1; apply Fin.ext
              rw [hp_val, hj0_val]; rcases hc with ⟨hx, hyx, _⟩ | ⟨hy1, hxy, _⟩ <;> split_ifs <;> omega
            · rfl
          simp [h0]
        have hxx : kaufmanS1 N t x x = Real.cosh (2 * t) := by
          simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, hbd_not]
        have hxp : kaufmanS1 N t x partner = -Real.sinh (2 * t) := by
          simp only [kaufmanS1, Matrix.of_apply, hp_ne.symm, ↓reduceIte, hpair_x]
        rw [hrest, add_zero, hxx, hxp, Complex.ofReal_neg]
      rw [hrhs]
      unfold expSigmaX
      rw [sigmaX_eq_neg_jwGammaTilde N j0,
          show jwGammaTilde N ⟨2 * j0.val + 1, by omega⟩ = B from rfl,
          show jwGammaTilde N ⟨2 * j0.val + 2, by omega⟩ = A from rfl,
          Real.cosh_neg, Real.sinh_neg, Complex.ofReal_neg]
      by_cases hxo : x.val % 2 = 1
      · have hxB : jwGammaTilde N x = B := by
          dsimp only [B]; congr 1; apply Fin.ext; change x.val = 2 * ((x.val - 1) / 2) + 1; omega
        have hpA : jwGammaTilde N partner = A := by dsimp only [partner]; rw [dif_pos hxo]
        rw [hxB, hpA]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_neg, neg_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg, hBA_B, hB_BA, hBA_A, hA_BA]
        rw [hch2, hsh2]
        ext σ τ
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      · have hxA : jwGammaTilde N x = A := by
          dsimp only [A]; congr 1; apply Fin.ext; change x.val = 2 * ((x.val - 1) / 2) + 2; omega
        have hpB : jwGammaTilde N partner = B := by dsimp only [partner]; rw [dif_neg hxo]
        rw [hxA, hpB]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_neg, neg_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg, hBA_B, hB_BA, hBA_A, hA_BA]
        rw [hch2, hsh2]
        ext σ τ
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  -- Step 3: compose `V₂^{1/2} V₁ V₂^{1/2}`!
  unfold stripTransferFerm stripTransferFermInv kaufmanM2
  calc (stripV2Ferm N (β / 2) * stripV1 N (betaStar β) * stripV2Ferm N (β / 2)) * jwGammaTilde N a *
        (stripV2Ferm N (-(β / 2)) * stripV1 N (-betaStar β) * stripV2Ferm N (-(β / 2)))
      = stripV2Ferm N (β / 2) * (stripV1 N (betaStar β) *
          (stripV2Ferm N (β / 2) * jwGammaTilde N a * stripV2Ferm N (-(β / 2))) *
          stripV1 N (-betaStar β)) * stripV2Ferm N (-(β / 2)) := by simp [Matrix.mul_assoc]
    _ = stripV2Ferm N (β / 2) * (stripV1 N (betaStar β) *
          (∑ c, (kaufmanS2 N (β / 2) a c : ℂ) • jwGammaTilde N c) *
          stripV1 N (-betaStar β)) * stripV2Ferm N (-(β / 2)) := by rw [hconj_V2]
    _ = stripV2Ferm N (β / 2) * (∑ c, (kaufmanS2 N (β / 2) a c : ℂ) •
          (stripV1 N (betaStar β) * jwGammaTilde N c * stripV1 N (-betaStar β))) *
          stripV2Ferm N (-(β / 2)) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ c, (kaufmanS2 N (β / 2) a c : ℂ) • ∑ d, (kaufmanS1 N (betaStar β) c d : ℂ) •
          (stripV2Ferm N (β / 2) * jwGammaTilde N d * stripV2Ferm N (-(β / 2))) := by
        simp_rw [hconj_V1]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = ∑ c, (kaufmanS2 N (β / 2) a c : ℂ) • ∑ d, (kaufmanS1 N (betaStar β) c d : ℂ) •
          ∑ b, (kaufmanS2 N (β / 2) d b : ℂ) • jwGammaTilde N b := by simp_rw [hconj_V2]
    _ = ∑ b : Fin (2 * (N + 1)),
          ((kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2)) a b : ℂ) •
          jwGammaTilde N b := by
        ext σ τ
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
          Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
        trans ∑ b : Fin (2 * (N + 1)), ∑ d : Fin (2 * (N + 1)), ∑ c : Fin (2 * (N + 1)),
            (kaufmanS2 N (β / 2) a c : ℂ) * ((kaufmanS1 N (betaStar β) c d : ℂ) *
              ((kaufmanS2 N (β / 2) d b : ℂ) * jwGammaTilde N b σ τ))
        · calc ∑ c, ∑ d, ∑ b, (kaufmanS2 N (β / 2) a c : ℂ) * ((kaufmanS1 N (betaStar β) c d : ℂ) *
                  ((kaufmanS2 N (β / 2) d b : ℂ) * jwGammaTilde N b σ τ))
              = ∑ c, ∑ b, ∑ d, (kaufmanS2 N (β / 2) a c : ℂ) * ((kaufmanS1 N (betaStar β) c d : ℂ) *
                  ((kaufmanS2 N (β / 2) d b : ℂ) * jwGammaTilde N b σ τ)) := by
                refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = ∑ b, ∑ c, ∑ d, (kaufmanS2 N (β / 2) a c : ℂ) * ((kaufmanS1 N (betaStar β) c d : ℂ) *
                  ((kaufmanS2 N (β / 2) d b : ℂ) * jwGammaTilde N b σ τ)) := Finset.sum_comm
            _ = ∑ b, ∑ d, ∑ c, (kaufmanS2 N (β / 2) a c : ℂ) * ((kaufmanS1 N (betaStar β) c d : ℂ) *
                  ((kaufmanS2 N (β / 2) d b : ℂ) * jwGammaTilde N b σ τ)) := by
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun c _ => by ring

/-- **Exact even-block Robin Laplacian identity (Lemma 2.2(ii)):**
For every `N ≥ 1` and `β > 0`, the even-even `(N + 1) × (N + 1)` block of `kaufmanM2 N β`
(which equals the even-even block of `K₂ = (1 / 2) (M₂ + M₂⁻¹)`) is identically
`cosh(2 (β - β^*)) · I + robinLaplacian N r₀ r_N`. -/
theorem kaufmanM2_even_block_eq_robinLaplacian {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (i j : Fin (N + 1)) :
    let C := Real.cosh (2 * β)
    let c := Real.cosh (2 * betaStar β)
    let r0 := 1 - (C + 1) * (c - 1)
    let rN := 1 - (C - 1) * (c - 1)
    kaufmanM2 N β ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
      Real.cosh (2 * (β - betaStar β)) * (if i = j then 1 else 0) +
      robinLaplacian N r0 rN i j := by
  intro C c r0 rN
  set ch := Real.cosh β
  set sh := Real.sinh β
  set s := Real.sinh (2 * betaStar β)
  set S := Real.sinh (2 * β)
  have hS_eq : S = 2 * sh * ch := Real.sinh_two_mul β
  have hC_eq : C = ch ^ 2 + sh ^ 2 := by linarith [Real.cosh_two_mul β, Real.cosh_sq_sub_sinh_sq β]
  have hcs_b : ch ^ 2 - sh ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq β
  have hch_sq : ch * ch = (C + 1) / 2 := by nlinarith [hC_eq, hcs_b]
  have hsh_sq : sh * sh = (C - 1) / 2 := by nlinarith [hC_eq, hcs_b]
  have hshch : sh * ch = S / 2 := by linarith [hS_eq]
  have hchsh : ch * sh = S / 2 := by linarith [hS_eq]
  have hss : S * s = 1 := sinh_mul_sinh_betaStar hβ
  have hcC : c * C - 1 = Real.cosh (2 * (β - betaStar β)) :=
    cosh_mul_cosh_sub_one_eq_cosh_sub hβ
  have h2t : 2 * (β / 2) = β := by ring
  have hS2_row : ∀ k : Fin (N + 1), ∀ x : Fin (2 * (N + 1)),
      kaufmanS2 N (β / 2) ⟨2 * k.val, by omega⟩ x =
      if x = ⟨2 * k.val, by omega⟩ then ch
      else if x = ⟨2 * k.val + 1, by omega⟩ then sh else 0 := by
    intro k x
    simp only [kaufmanS2, Matrix.of_apply, h2t]
    by_cases h1 : (⟨2 * k.val, by omega⟩ : Fin (2 * (N + 1))) = x
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, Ne.symm h1, ↓reduceIte]
      by_cases h2 : x = ⟨2 * k.val + 1, by omega⟩
      · subst h2
        have hcond : (2 * k.val) % 2 = 0 ∧ 2 * k.val + 1 = 2 * k.val + 1 := ⟨by omega, rfl⟩
        simp only [hcond, true_or, ↓reduceIte]; rfl
      · simp only [h2, ↓reduceIte]
        split_ifs with hc
        · exfalso; rcases hc with ⟨_, hx⟩ | ⟨hx0, hkx⟩
          · exact h2 (Fin.ext hx)
          · omega
        · rfl
  have hS2_col : ∀ k : Fin (N + 1), ∀ x : Fin (2 * (N + 1)),
      kaufmanS2 N (β / 2) x ⟨2 * k.val, by omega⟩ =
      if x = ⟨2 * k.val, by omega⟩ then ch
      else if x = ⟨2 * k.val + 1, by omega⟩ then sh else 0 := by
    intro k x
    have hsym : kaufmanS2 N (β / 2) x ⟨2 * k.val, by omega⟩ =
        kaufmanS2 N (β / 2) ⟨2 * k.val, by omega⟩ x := by
      have := congrFun (congrFun (kaufmanS2_isSymm N (β / 2)) ⟨2 * k.val, by omega⟩) x
      exact this
    rw [hsym]
    exact hS2_row k x
  have hM2_exp : kaufmanM2 N β ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ =
      ch * ch * kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      ch * sh * kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ +
      sh * ch * kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ +
      sh * sh * kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ := by
    unfold kaufmanM2
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, hS2_col j]
    have hinner : ∀ y : Fin (2 * (N + 1)),
        (∑ x : Fin (2 * (N + 1)), kaufmanS2 N (β / 2) ⟨2 * i.val, by omega⟩ x *
          kaufmanS1 N (betaStar β) x y) =
        ch * kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ y +
        sh * kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ y := by
      intro y
      simp_rw [hS2_row i]
      have hne_i : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * i.val, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨2 * i.val, by omega⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩)]
      simp only [↓reduceIte, hne_i]
      have hrest : ∑ x ∈ (Finset.univ.erase ⟨2 * i.val, by omega⟩).erase ⟨2 * i.val + 1, by omega⟩,
          (if x = ⟨2 * i.val, by omega⟩ then ch else if x = ⟨2 * i.val + 1, by omega⟩ then sh else 0) *
            kaufmanS1 N (betaStar β) x y = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have h1 := Finset.mem_erase.mp hx
        have h2 := Finset.mem_erase.mp h1.2
        simp [h1.1, h2.1]
      rw [hrest, add_zero]
    simp_rw [hinner]
    have hne_j : (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (N + 1))) ≠ ⟨2 * j.val, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; simp at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨2 * j.val, by omega⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ _⟩)]
    simp only [↓reduceIte, hne_j]
    have hrest : ∑ y ∈ (Finset.univ.erase ⟨2 * j.val, by omega⟩).erase ⟨2 * j.val + 1, by omega⟩,
        (ch * kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ y +
         sh * kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ y) *
        (if y = ⟨2 * j.val, by omega⟩ then ch else if y = ⟨2 * j.val + 1, by omega⟩ then sh else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have h1 := Finset.mem_erase.mp hy
      have h2 := Finset.mem_erase.mp h1.2
      simp [h1.1, h2.1]
    rw [hrest, add_zero]
    ring
  rw [hM2_exp]
  have hS1_zero : ∀ (a b : Fin (2 * (N + 1))), a.val ≠ b.val →
      ¬((a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
        (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1)) →
      kaufmanS1 N (betaStar β) a b = 0 := by
    intro a b hne hc
    have hne' : a ≠ b := fun h => hne (congrArg Fin.val h)
    simp only [kaufmanS1, Matrix.of_apply, hne', hc, ↓reduceIte]
  have hS1_off : ∀ (a b : Fin (2 * (N + 1))), a.val ≠ b.val →
      ((a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
       (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1)) →
      kaufmanS1 N (betaStar β) a b = -s := by
    intro a b hne hc
    have hne' : a ≠ b := fun h => hne (congrArg Fin.val h)
    simp only [kaufmanS1, Matrix.of_apply, hne', hc, ↓reduceIte]; rfl
  have hS1_diag_one : ∀ (a : Fin (2 * (N + 1))), a.val = 0 ∨ a.val = 2 * N + 1 →
      kaufmanS1 N (betaStar β) a a = 1 := fun a h => by
    simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, h]
  have hS1_diag_c : ∀ (a : Fin (2 * (N + 1))), a.val ≠ 0 → a.val ≠ 2 * N + 1 →
      kaufmanS1 N (betaStar β) a a = c := fun a h1 h2 => by
    have h : ¬(a.val = 0 ∨ a.val = 2 * N + 1) := by tauto
    simp only [kaufmanS1, Matrix.of_apply, ↓reduceIte, h]; rfl
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, mul_one]
    have h12 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = 0 :=
      hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
    have h21 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val, by omega⟩ = 0 :=
      hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
    rw [h12, h21, mul_zero, mul_zero, add_zero, add_zero]
    unfold robinLaplacian
    simp only [Matrix.of_apply, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · have h00 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * i.val, by omega⟩ = 1 :=
        hS1_diag_one _ (Or.inl (by dsimp; omega))
      have h11 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = c :=
        hS1_diag_c _ (by dsimp; omega) (by dsimp; omega)
      rw [h00, h11, hch_sq, hsh_sq, ← hcC]
      have h0N : 0 < N := by omega
      have h0neN : (0 : ℕ) ≠ N := by omega
      simp only [hi0, h0N, Nat.lt_irrefl, h0neN, ↓reduceIte]
      dsimp only [r0]
      ring
    · by_cases hiN : i.val = N
      · have h00 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * i.val, by omega⟩ = c :=
          hS1_diag_c _ (by dsimp; omega) (by dsimp; omega)
        have h11 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = 1 :=
          hS1_diag_one _ (Or.inr (by dsimp; omega))
        rw [h00, h11, hch_sq, hsh_sq, ← hcC]
        have h0N : 0 < N := by omega
        have hNne0 : N ≠ 0 := by omega
        simp only [hiN, Nat.lt_irrefl, h0N, hNne0, ↓reduceIte]
        dsimp only [rN]
        ring
      · have h0i : 0 < i.val := by omega
        have hiN' : i.val < N := by omega
        have h00 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * i.val, by omega⟩ = c :=
          hS1_diag_c _ (by dsimp; omega) (by dsimp; omega)
        have h11 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * i.val + 1, by omega⟩ = c :=
          hS1_diag_c _ (by dsimp; omega) (by dsimp; omega)
        rw [h00, h11, hch_sq, hsh_sq, ← hcC]
        simp only [hiN', h0i, hi0, hiN, ↓reduceIte]
        ring
  · have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [hij, ↓reduceIte, mul_zero, zero_add]
    have h00 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ = 0 :=
      hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
    have h11 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0 :=
      hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
    rw [h00, h11, mul_zero, mul_zero, zero_add, add_zero]
    unfold robinLaplacian
    simp only [Matrix.of_apply, hij, ↓reduceIte]
    by_cases hup : i.val + 1 = j.val
    · have hc : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inl hup
      simp only [hc, ↓reduceIte]
      have h01 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0 :=
        hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
      have h10 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ = -s :=
        hS1_off _ _ (by dsimp; omega) (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
      rw [h01, h10, mul_zero, zero_add, hshch]
      linarith [hss]
    · by_cases hdn : j.val + 1 = i.val
      · have hc : i.val + 1 = j.val ∨ j.val + 1 = i.val := Or.inr hdn
        simp only [hc, ↓reduceIte]
        have h01 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = -s :=
          hS1_off _ _ (by dsimp; omega) (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
        have h10 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ = 0 :=
          hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
        rw [h01, h10, mul_zero, add_zero, hchsh]
        linarith [hss]
      · have hc : ¬(i.val + 1 = j.val ∨ j.val + 1 = i.val) := by tauto
        simp only [hc, ↓reduceIte]
        have h01 : kaufmanS1 N (betaStar β) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0 :=
          hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
        have h10 : kaufmanS1 N (betaStar β) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ = 0 :=
          hS1_zero _ _ (by dsimp; omega) (by dsimp; omega)
        rw [h01, h10]; ring

end IsingParticleCounting.Proofs
