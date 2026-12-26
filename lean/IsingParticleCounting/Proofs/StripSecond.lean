-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Strip.StripFreeFermion
public import IsingParticleCounting.External.FoundationA.StripLaw
public import IsingParticleCounting.Proofs.StripEnergy

@[expose] public section

/-!
# The second eigenvalue of the strip without a field

The transfer matrix of the strip is a positive multiple of the matrix whose spectrum is that of free fermions with an even number of
particles. So the quotient of any other eigenvalue by the largest one is at most `e^{-4 (β - β*)}`.
-/

namespace IsingParticleCounting

open LatticeGibbs Finset Proofs TransferGap
open scoped Matrix

/-- The strip as a chain of rows of Ising spins. -/
noncomputable def rowStrip (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) : TransferGap.Strip (Fin N → Bool) (Fin N) where
  weight η := Real.exp (stripRowEnergy N β h η / 2)
  x i η := spin (η i)
  J _ := β
  weight_pos _ := Real.exp_pos _
  J_nonneg _ := hβ

theorem rowStrip_V (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) : (rowStrip N hβ h).V = stripMatrix N β h := by
  ext η ζ
  rw [TransferGap.Strip.V_apply, stripMatrix, Matrix.of_apply]
  simp only [rowStrip]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- `tanh β* = e^{-2β}`, as a statement on `cosh β*` and `sinh β*`. -/
theorem dual_cosh_sinh {β : ℝ} (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ Real.cosh (betaStar β) = c * Real.exp β ∧ Real.sinh (betaStar β) = c * Real.exp (-β) := by
  have hs : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  set y := Real.exp (betaStar β) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy2 : y ^ 2 * Real.sinh β = Real.cosh β := by
    rw [hy, ← Real.exp_natCast_mul, betaStar, show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log (Real.cosh β / Real.sinh β)) =
      Real.log (Real.cosh β / Real.sinh β) by push_cast; ring, Real.exp_log (div_pos hc hs), div_mul_cancel₀ _ hs.ne']
  refine ⟨y⁻¹ / (2 * Real.sinh β), by positivity, ?_, ?_⟩
  · rw [Real.cosh_eq, Real.exp_neg, ← hy, ← Real.cosh_add_sinh]
    field_simp
    linarith
  · rw [Real.sinh_eq, Real.exp_neg, ← hy, ← Real.cosh_sub_sinh]
    field_simp
    linarith

/-- The two forms of the transfer matrix differ by a positive factor. -/
theorem stripTransfer0_eq {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ η ζ : Fin N → Bool, stripTransfer0 N β η ζ = ((K * stripMatrix N β 0 η ζ : ℝ) : ℂ) := by
  obtain ⟨c, hc, hcosh, hsinh⟩ := dual_cosh_sinh hβ
  refine ⟨c ^ N, by positivity, fun η ζ => ?_⟩
  have hbit : ∀ b : Bool, sBitR b = spin b := fun b => by cases b <;> simp [sBitR, spin]
  -- the energy of a row
  have hrow : ∀ η : Fin N → Bool, β / 2 * ((∑ j : Fin N, sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) j.castSucc) *
      sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) j.succ)) +
      sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) ⟨N, Nat.lt_succ_self N⟩) *
        sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) ⟨0, Nat.zero_lt_succ N⟩)) = stripRowEnergy N β 0 η / 2 := by
    intro η
    have hpin : ∀ (i : ℕ) (hi : i < N + 1), (pinSpin0 true η : Fin (N + 1) → Bool) ⟨i, hi⟩ =
        if h : i - 1 < N ∧ 1 ≤ i then η ⟨i - 1, h.1⟩ else true := by
      intro i hi
      rcases i with _ | i
      · simp [pinSpin0]
      · rw [dite_eq_left ⟨by omega, by omega⟩]
        exact Fin.cons_succ (α := fun _ => Bool) true η ⟨i, by omega⟩
    unfold stripRowEnergy
    rw [zero_mul, add_zero, Finset.sum_range_succ, Finset.sum_range]
    have h1 : ∀ j : Fin N, sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) j.castSucc) * sBitR ((pinSpin0 true η : Fin (N + 1) → Bool) j.succ) =
        spin (if h : (j : ℕ) - 1 < N ∧ 1 ≤ (j : ℕ) then η ⟨j - 1, h.1⟩ else true) * spin (if h : (j : ℕ) < N then η ⟨j, h⟩ else true) := by
      intro j
      rw [hbit, hbit, dite_eq_left j.2, ← hpin j (by omega)]
      rfl
    rw [Finset.sum_congr rfl fun j _ => h1 j, hbit, hbit, hpin N (Nat.lt_succ_self N), hpin 0 (Nat.zero_lt_succ N),
      dite_eq_right (show ¬ N < N from lt_irrefl N), dite_eq_right (show ¬ (0 - 1 < N ∧ 1 ≤ 0) by omega)]
    ring
  -- the bonds between the two rows
  have hV1 : stripV1 N (betaStar β) (pinSpin0 true η) (pinSpin0 true ζ) =
      ((c ^ N * Real.exp (β * ∑ j, spin (η j) * spin (ζ j)) : ℝ) : ℂ) := by
    rw [stripV1_apply, ite_eq_left (by simp [pinSpin0]), Finset.mul_sum, Real.exp_sum,
      show c ^ N = ∏ _j : Fin N, c by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin], ← Finset.prod_mul_distrib,
      Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : (pinSpin0 true η : Fin (N + 1) → Bool) j.succ = η j := Fin.cons_succ (α := fun _ => Bool) true η j
    have h2 : (pinSpin0 true ζ : Fin (N + 1) → Bool) j.succ = ζ j := Fin.cons_succ (α := fun _ => Bool) true ζ j
    rw [h1, h2, hcosh, hsinh]
    by_cases he : η j = ζ j
    · rw [ite_eq_left he, he]
      cases ζ j <;> simp [spin]
    · rw [ite_eq_right he]
      cases h3 : η j <;> cases h4 : ζ j <;> simp_all [spin]
  rw [stripTransfer0, Matrix.of_apply, stripTransferTilde, stripV2, Matrix.mul_diagonal, Matrix.diagonal_mul, hV1, hrow, hrow]
  rw [stripMatrix, Matrix.of_apply, Real.exp_add, Real.exp_add]
  push_cast
  ring

/-- **The second eigenvalue.** On the centred functions the transition matrix of the strip without a field is at most
`e^{-4 (β - β*)}`. -/
theorem norm_centered_rowStrip_le {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : betaC < β) :
    ‖(rowStrip N (betaC_pos.trans hβ).le 0).centered‖ ≤ Real.exp (-(4 * (β - betaStar β))) := by
  classical
  have hβ0 : 0 < β := betaC_pos.trans hβ
  set s := rowStrip N hβ0.le 0 with hs
  obtain ⟨K, hK, hKV⟩ := stripTransfer0_eq hN hβ0
  obtain ⟨k, γ, Λ₀, ψ, -, -, hγ, hγ', hΛ, heig, horth, hcomp, hgap⟩ := stripTransfer0_free_fermion_spectrum hN hβ
  have hβs : 0 < β - betaStar β := by linarith [betaStar_lt_of_gt_betaC hβ]
  have hγpos : ∀ m, 0 < γ m := fun m => by linarith [(hγ' m).1]
  -- every eigenvalue of the strip is one of the free fermion eigenvalues
  have hspec : ∀ (lam : ℝ) (v : (Fin N → Bool) → ℝ), v ≠ 0 → s.V *ᵥ v = lam • v →
      ∃ S : {S : Finset (Fin (N + 1)) // Even S.card}, K * lam = Λ₀ * Real.exp (-∑ m ∈ S.val, γ m) := by
    intro lam v hv hlam
    by_contra hcon
    push Not at hcon
    apply hv
    set vc : (Fin N → Bool) → ℂ := fun η => (v η : ℂ) with hvc
    have hT : (stripTransfer0 N β).mulVec vc = ((K * lam : ℝ) : ℂ) • vc := by
      funext η
      have h1 := congrFun hlam η
      rw [hs, rowStrip_V] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      rw [Finset.sum_congr rfl fun ζ _ => by rw [hKV η ζ]]
      rw [hvc]
      dsimp only
      rw [← Complex.ofReal_mul, mul_assoc, ← h1, Finset.mul_sum]
      push_cast
      exact Finset.sum_congr rfl fun ζ _ => by ring
    -- the matrix is symmetric, so the coefficients vanish
    have hsymm : ∀ η ζ, star (stripTransfer0 N β η ζ) = stripTransfer0 N β ζ η := by
      intro η ζ
      rw [hKV, hKV, Complex.star_def, Complex.conj_ofReal]
      congr 2
      have := (stripMatrix_isHermitian N β 0).apply η ζ
      rw [star_trivial] at this
      exact this.symm
    have hcoef : ∀ S, ∑ η, star (ψ S η) * vc η = 0 := by
      intro S
      have h1 : ∑ η, star (((stripTransfer0 N β).mulVec (ψ S)) η) * vc η = ∑ η, star (ψ S η) * ((stripTransfer0 N β).mulVec vc) η := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun η _ => ?_
        rw [hsymm]; ring
      rw [heig S, hT] at h1
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal] at h1
      have h2 : (((Λ₀ * Real.exp (-∑ m ∈ S.val, γ m) : ℝ) : ℂ) - ((K * lam : ℝ) : ℂ)) * ∑ η, star (ψ S η) * vc η = 0 := by
        rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_zero]
        convert h1 using 1
        · exact Finset.sum_congr rfl fun η _ => by rw [Complex.star_def]; ring
        · exact Finset.sum_congr rfl fun η _ => by rw [Complex.star_def]; ring
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd (Complex.ofReal_injective (sub_eq_zero.1 h3)).symm (hcon S)
      · exact h3
    have h0 : vc = 0 := by
      rw [hcomp vc]
      exact Finset.sum_eq_zero fun S _ => by rw [hcoef S, zero_smul]
    funext η
    have := congrFun h0 η
    simpa [hvc] using this
  have hvec : ∀ j, s.V *ᵥ ⇑(s.V_isHermitian.eigenvectorBasis j) = s.eigenvalue j • ⇑(s.V_isHermitian.eigenvectorBasis j) :=
    fun j => s.V_isHermitian.mulVec_eigenvectorBasis j
  have hne : ∀ j, (⇑(s.V_isHermitian.eigenvectorBasis j) : (Fin N → Bool) → ℝ) ≠ 0 := fun j hc => by
    have h1 := s.V_isHermitian.eigenvectorBasis.orthonormal.1 j
    have h2 : s.V_isHermitian.eigenvectorBasis j = 0 := by
      ext η; exact congrFun hc η
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  -- the largest eigenvalue is the one of the empty set
  have htop : K * s.eigenvalue topEigIdx = Λ₀ := by
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS⟩ := hspec _ _ (hne topEigIdx) (hvec topEigIdx)
      rw [hS]
      refine mul_le_of_le_one_right hΛ.le (Real.exp_le_one_iff.2 ?_)
      exact neg_nonpos.2 (Finset.sum_nonneg fun m _ => (hγpos m).le)
    · -- a real eigenvector for `Λ₀` would exceed the largest eigenvalue
      by_contra hcon
      push Not at hcon
      set E : {S : Finset (Fin (N + 1)) // Even S.card} := ⟨∅, by simp⟩ with hE
      have hE0 : (stripTransfer0 N β).mulVec (ψ E) = ((Λ₀ : ℝ) : ℂ) • ψ E := by
        have := heig E
        rwa [show (∑ m ∈ E.val, γ m) = 0 from Finset.sum_empty, neg_zero, Real.exp_zero, mul_one] at this
      have hzero : ∀ j, ∑ η, ((s.V_isHermitian.eigenvectorBasis j η : ℝ) : ℂ) * ψ E η = 0 := by
        intro j
        have h1 : ∑ η, ((((s.V *ᵥ ⇑(s.V_isHermitian.eigenvectorBasis j)) η : ℝ) : ℂ)) * ψ E η * (K : ℂ) =
            ∑ η, ((s.V_isHermitian.eigenvectorBasis j η : ℝ) : ℂ) * ((stripTransfer0 N β).mulVec (ψ E)) η := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          push_cast
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ζ _ => Finset.sum_congr rfl fun η _ => ?_
          rw [hKV, ← rowStrip_V N hβ0.le 0, ← hs]
          have : s.V η ζ = s.V ζ η := s.V_isSymm.apply ζ η
          rw [this]
          push_cast
          ring
        rw [hvec j, hE0] at h1
        have h2 : (((K * s.eigenvalue j : ℝ) : ℂ) - ((Λ₀ : ℝ) : ℂ)) * ∑ η, ((s.V_isHermitian.eigenvectorBasis j η : ℝ) : ℂ) * ψ E η = 0 := by
          rw [sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_zero]
          convert h1 using 1
          · refine Finset.sum_congr rfl fun η _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
          · refine Finset.sum_congr rfl fun η _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        rcases mul_eq_zero.1 h2 with h3 | h3
        · have h4 : K * s.eigenvalue j = Λ₀ := Complex.ofReal_injective (sub_eq_zero.1 h3)
          have h5 : s.eigenvalue j ≤ s.eigenvalue topEigIdx := eigenvalues_le_topEig s.V_isHermitian j
          nlinarith
        · exact h3
      -- so the eigenvector is zero
      have hψ0 : ψ E = 0 := by
        have hre : ∀ g : (Fin N → Bool) → ℝ, (∀ j, ∑ η, s.V_isHermitian.eigenvectorBasis j η * g η = 0) → g = 0 := by
          intro g hg
          have : (WithLp.toLp 2 g : EuclideanSpace ℝ (Fin N → Bool)) = 0 := by
            refine s.V_isHermitian.eigenvectorBasis.repr.injective ?_
            ext j
            rw [OrthonormalBasis.repr_apply_apply, map_zero, PiLp.inner_apply]
            exact (Finset.sum_congr rfl fun η _ => Real.inner_apply _ _).trans (hg j)
          funext η
          exact congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin N → Bool) => (v : (Fin N → Bool) → ℝ)) this) η
        have h1 := hre (fun η => (ψ E η).re) fun j => by
          have := congrArg Complex.re (hzero j)
          simpa [Complex.re_sum] using this
        have h2 := hre (fun η => (ψ E η).im) fun j => by
          have := congrArg Complex.im (hzero j)
          simpa [Complex.im_sum] using this
        funext η
        exact Complex.ext (congrFun h1 η) (congrFun h2 η)
      have := horth E E
      rw [ite_eq_left rfl, hψ0] at this
      simp at this
  -- all other eigenvalues have at least two particles
  rw [s.norm_centered, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro j
  rw [Real.norm_eq_abs, abs_of_nonneg (s.ratio_nonneg j), TransferGap.Strip.ratio, div_le_iff₀ s.top_pos]
  obtain ⟨S, hS⟩ := hspec _ _ (hne j.1) (hvec j.1)
  have hSne : S.val ≠ ∅ := by
    intro hc
    rw [hc, Finset.sum_empty, neg_zero, Real.exp_zero, mul_one, ← htop] at hS
    exact (s.eigenvalue_lt_top j.1 j.2).ne (mul_left_cancel₀ hK.ne' hS)
  have hcard : 2 ≤ S.val.card := by
    have h1 : S.val.card ≠ 0 := fun hc => hSne (Finset.card_eq_zero.1 hc)
    obtain ⟨r, hr⟩ := S.2
    omega
  have hsum : 4 * (β - betaStar β) ≤ ∑ m ∈ S.val, γ m := by
    have h1 : S.val.card • (2 * (β - betaStar β)) ≤ ∑ m ∈ S.val, γ m := Finset.card_nsmul_le_sum _ _ _ fun m _ => (hγ' m).1.le
    rw [nsmul_eq_mul] at h1
    have h2 : (2 : ℝ) ≤ S.val.card := by exact_mod_cast hcard
    nlinarith
  have hle : K * s.eigenvalue j.1 ≤ K * (Real.exp (-(4 * (β - betaStar β))) * s.eigenvalue topEigIdx) := by
    rw [hS, mul_left_comm, htop, mul_comm Λ₀]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hsum)) hΛ.le
  exact le_of_mul_le_mul_left hle hK

end IsingParticleCounting
