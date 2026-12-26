-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.StripForms
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.StripObjects
public import IsingParticleCounting.Proofs.StripFock
public import IsingParticleCounting.Proofs.StripPair

@[expose] public section

/-!
# The strip without a field in the basis of the free fermions

`StripFrame R N`: an orthonormal basis `ψ S` of eigenvectors of the transfer matrix without a field, `S` the even subsets of the modes,
the energies `e m` of the modes, and the eigenvectors `w m` of the Laplacian of one wall. The operators `B`, `H₀`, the number of
fermions and the projections onto the sectors are diagonal in this basis, and the amplitude `twoWall` of a vector is explicit.
-/

namespace IsingParticleCounting

open Matrix Finset PartP
open Proofs (robinPhase robinLaplacian SpinCfg stripIso stripTransfer0 invCosh wallCreateAt)

/-- The even subsets of the modes. -/
abbrev EvenSet (N : ℕ) : Type := {S : Finset (Fin (N + 1)) // Even S.card}

/-- The empty set of modes. -/
def noMode (N : ℕ) : EvenSet N := ⟨∅, by simp⟩

/-- The set of two modes `p < q`. -/
def twoModes {N : ℕ} {p q : Fin (N + 1)} (h : p < q) : EvenSet N := ⟨{p, q}, by rw [card_pair h.ne]; exact even_two⟩

/-- The basis of the free fermions. -/
structure StripFrame (R N : ℕ) where
  /-- the momenta -/
  k : Fin (N + 1) → ℝ
  /-- the energies of the modes -/
  e : Fin (N + 1) → ℝ
  /-- the eigenvectors of the Laplacian of one wall -/
  w : Fin (N + 1) → Fin (N + 1) → ℝ
  /-- the eigenvectors of the transfer matrix -/
  ψ : EvenSet N → (Fin N → Bool) → ℂ
  /-- the phase of the vacuum -/
  z : ℂ
  onb : IsONB ψ
  k_spec : ∀ m, 0 < k m ∧ k m < Real.pi ∧
    k m * N + robinPhase ((Real.cosh (2 * betaR R) + 1) * (Real.cosh (2 * betaStar (betaR R)) - 1)) (k m) +
      robinPhase ((Real.cosh (2 * betaR R) - 1) * (Real.cosh (2 * betaStar (betaR R)) - 1)) (k m) = (m.val + 1) * Real.pi
  lt_e : ∀ m, kappaR R < e m
  cosh_e : ∀ m, Real.cosh (e m / R) = Real.cosh (kappaR R / R) + 2 * Real.sin (k m / 2) ^ 2
  w_orth : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0
  wallEnergy_w : ∀ m, wallEnergy R N *ᵥ w m = e m • w m
  B_eq : B R N = diagOp ψ fun S => Real.exp (-(∑ m ∈ S.val, e m) / R)
  T0_eq : ∃ Λ : ℝ, 0 < Λ ∧ T0 R N = diagOp ψ fun S => Λ * Real.exp (-(∑ m ∈ S.val, e m) / R)
  number_eq : number R N = diagOp ψ fun S => (S.val.card : ℝ)
  norm_z : ‖z‖ = 1
  vacuum_eq : vacuum R N = z • ψ (noMode N)
  twoWall_eq : ∀ v i j, twoWall R N v i j =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * star z * ampl w (antisymmCoeff fun p q => if h : p < q then star (ψ (twoModes h)) ⬝ᵥ v else 0) i j

theorem invCosh_cosh {x : ℝ} (hx : 0 < x) : invCosh (Real.cosh x) = x := by
  have h1 : 1 < Real.cosh x := Real.one_lt_cosh.2 hx.ne'
  have h2 := Proofs.cosh_invCosh h1.le
  have h3 := Proofs.invCosh_pos h1
  have h4 : |invCosh (Real.cosh x)| = |x| :=
    le_antisymm (Real.cosh_le_cosh.1 h2.le) (Real.cosh_le_cosh.1 h2.ge)
  rwa [abs_of_pos h3, abs_of_pos hx] at h4

theorem kappaR_div {R : ℕ} (hR : 1 ≤ R) : kappaR R / R = 2 * (betaR R - betaStar (betaR R)) := by
  have : (R : ℝ) ≠ 0 := by positivity
  rw [kappaR]
  field_simp

theorem kappaR_pos {R : ℕ} (hR : 1 ≤ R) : 0 < kappaR R := by
  have hR' : (0 : ℝ) < R := by positivity
  have h1 : betaC < betaR R := by unfold betaR; linarith [one_div_pos.2 hR']
  have := Proofs.betaStar_lt_of_gt_betaC h1
  unfold kappaR
  have : 0 < betaR R - betaStar (betaR R) := by linarith
  positivity

theorem stripIso_eq (N : ℕ) (v : (Fin N → Bool) → ℂ) : isoMatrix N *ᵥ v = stripIso N v := by
  funext σ
  simp only [Matrix.mulVec, dotProduct, isoMatrix, Matrix.of_apply, stripIso, mul_assoc]
  rw [← mul_sum]
  congr 1
  split_ifs
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

theorem isoMatrix_adj_mul (N : ℕ) : (isoMatrix N)ᴴ * isoMatrix N = 1 := by
  refine Matrix.ext_of_mulVec_single fun η => ?_
  funext ζ
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, stripIso_eq]
  have h1 := (Proofs.stripIso_properties N 1).2.1 (Pi.single ζ 1) (Pi.single η 1)
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, isoMatrix, Matrix.of_apply]
  rw [h1]
  simp [Pi.single_apply, eq_comm]

theorem stripIso_dot (N : ℕ) (v v' : (Fin N → Bool) → ℂ) : ∑ σ, star (stripIso N v σ) * stripIso N v' σ = star v ⬝ᵥ v' :=
  (Proofs.stripIso_properties N 1).2.1 v v'

theorem wallLaplacian_isHermitian (R N : ℕ) : (wallLaplacian R N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Proofs.robinLaplacian_isSymm _ _ _

theorem card_evenSet (N : ℕ) (ψ : EvenSet N → (Fin N → Bool) → ℂ)
    (h : ∀ v : (Fin N → Bool) → ℂ, v = ∑ S, (star (ψ S) ⬝ᵥ v) • ψ S)
    (h' : ∀ S T, star (ψ S) ⬝ᵥ ψ T = if S = T then 1 else 0) : IsONB ψ := ⟨h', h⟩

/-- The number of even subsets is the dimension of the space of a row. -/
theorem card_evenSet_eq (N : ℕ) : Fintype.card (EvenSet N) = Fintype.card (Fin N → Bool) := by
  -- an even subset is determined by its part without the mode `0`
  refine Fintype.card_congr
    { toFun := fun S j => decide (j.succ ∈ S.val)
      invFun := fun σ => ⟨if Even (univ.filter fun j => σ j = true).card then (univ.filter fun j => σ j = true).map (Fin.succEmb N)
        else insert 0 ((univ.filter fun j => σ j = true).map (Fin.succEmb N)), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · split_ifs with h
    · rwa [card_map]
    · rw [card_insert_of_notMem (by simp [Fin.succ_ne_zero]), card_map]
      exact (Nat.not_even_iff_odd.1 h).add_one
  · rintro ⟨S, hS⟩
    have h1 : (univ.filter fun j : Fin N => decide (j.succ ∈ S) = true).map (Fin.succEmb N) = S.erase 0 := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, decide_eq_true_eq, Fin.coe_succEmb, mem_erase]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Fin.succ_ne_zero j, hj⟩
      · rintro ⟨hx, hxS⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hx
        exact ⟨j, hxS, rfl⟩
    have h2 : (univ.filter fun j : Fin N => decide (j.succ ∈ S) = true).card = (S.erase 0).card := by rw [← h1, card_map]
    refine Subtype.ext ?_
    simp only [h1, h2]
    by_cases h0 : (0 : Fin (N + 1)) ∈ S
    · have h3 := card_erase_add_one h0
      rw [ite_eq_right, insert_erase h0]
      intro hc
      rw [← h3] at hS
      exact (Nat.not_even_iff_odd.2 hc.add_one) hS
    · rw [erase_eq_of_notMem h0, ite_eq_left hS]
  · intro σ
    funext j
    by_cases h : Even (univ.filter fun j => σ j = true).card
    · simp [h]
    · simp [h, Fin.succ_ne_zero]

/-- **The basis of the free fermions exists.** -/
theorem exists_stripFrame {R N : ℕ} (hR : 1 ≤ R) (hN : 1 ≤ N) : Nonempty (StripFrame R N) := by
  have hR0 : (0 : ℝ) < R := by positivity
  have hβ : betaC < betaR R := by unfold betaR; linarith [one_div_pos.2 hR0]
  obtain ⟨k, γ, Λ, w, ψ, hk, hγ, hΛ, hw, hwo, heig, horth, hnum, htwo⟩ := Proofs.strip_free_fermions hN hβ
  have horth' : ∀ S T, star (ψ S) ⬝ᵥ ψ T = if S = T then 1 else 0 := horth
  have honb : IsONB ψ := IsONB.of_orth (card_evenSet_eq N) horth'
  have hβs : 0 < betaR R - betaStar (betaR R) := by linarith [Proofs.betaStar_lt_of_gt_betaC hβ]
  have hγ0 : ∀ m, 0 < γ m := fun m => by linarith [(hγ m).1]
  have hdiv : ∀ m, (R : ℝ) * γ m / R = γ m := fun m => mul_div_cancel_left₀ _ hR0.ne'
  have hsum : ∀ S : EvenSet N, -(∑ m ∈ S.val, (R : ℝ) * γ m) / R = -∑ m ∈ S.val, γ m := fun S => by
    rw [← mul_sum, neg_div, mul_div_cancel_left₀ _ hR0.ne']
  have hT0 : T0 R N = diagOp ψ fun S => Λ * Real.exp (-(∑ m ∈ S.val, (R : ℝ) * γ m) / R) :=
    honb.eq_diagOp fun S => by rw [hsum]; exact heig S
  have htop : topEig (T0 R N) = Λ := by
    unfold topEig
    rw [hT0, honb.spectrum_diagOp]
    refine IsGreatest.csSup_eq ⟨⟨noMode N, ?_⟩, ?_⟩
    · simp [noMode]
    · rintro _ ⟨S, rfl⟩
      dsimp only
      rw [hsum]
      exact mul_le_of_le_one_right hΛ.le (Real.exp_le_one_iff.2 (neg_nonpos.2 (sum_nonneg fun m _ => (hγ0 m).le)))
  have hB : B R N = diagOp ψ fun S => Real.exp (-(∑ m ∈ S.val, (R : ℝ) * γ m) / R) := by
    unfold B
    rw [htop, hT0, diagOp_smul]
    congr 1
    funext S
    rw [inv_mul_cancel_left₀ hΛ.ne']
  have hvac : ∃ z : ℂ, ‖z‖ = 1 ∧ vacuum R N = z • ψ (noMode N) := by
    have hex : ∃ v : (Fin N → Bool) → ℂ, normSq v = 1 ∧ T0 R N *ᵥ v = ((topEig (T0 R N) : ℝ) : ℂ) • v := by
      refine ⟨ψ (noMode N), ?_, ?_⟩
      · unfold normSq
        rw [honb.normSq_eq, sum_eq_single (noMode N)]
        · rw [horth', ite_eq_left rfl]; simp
        · intro S _ hS
          rw [horth', ite_eq_right hS]; simp
        · intro h; exact absurd (mem_univ _) h
      · rw [htop, hT0, honb.diagOp_apply]
        simp [noMode]
    have hv : vacuum R N = hex.choose := dite_eq_left hex
    obtain ⟨h1, h2⟩ := hex.choose_spec
    rw [← hv] at h1 h2
    have hzero : ∀ S, S ≠ noMode N → star (ψ S) ⬝ᵥ vacuum R N = 0 := by
      intro S hS
      have h3 : star (ψ S) ⬝ᵥ (T0 R N *ᵥ vacuum R N) = star (ψ S) ⬝ᵥ (((topEig (T0 R N) : ℝ) : ℂ) • vacuum R N) := by rw [h2]
      rw [htop, hT0, honb.coord_diagOp, dotProduct_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul, ← Complex.ofReal_sub] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exfalso
        have h5 := Complex.ofReal_eq_zero.1 h4
        have hne : S.val.Nonempty := by
          refine ne_empty_iff_nonempty.1 ?_
          exact fun hc => hS (Subtype.ext hc)
        have h6 : 0 < ∑ m ∈ S.val, γ m := sum_pos (fun m _ => hγ0 m) hne
        have h7 : Real.exp (-(∑ m ∈ S.val, (R : ℝ) * γ m) / R) < 1 := by
          rw [hsum]; exact Real.exp_lt_one_iff.2 (by linarith)
        nlinarith
      · exact h4
    refine ⟨star (ψ (noMode N)) ⬝ᵥ vacuum R N, ?_, ?_⟩
    · unfold normSq at h1
      rw [honb.normSq_eq, sum_eq_single (noMode N) (fun S _ hS => by rw [hzero S hS]; simp)
        (fun h => absurd (mem_univ _) h)] at h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · conv_lhs => rw [honb.complete (vacuum R N)]
      exact sum_eq_single (noMode N) (fun S _ hS => by rw [hzero S hS, zero_smul]) (fun h => absurd (mem_univ _) h)
  obtain ⟨z, hz, hvz⟩ := hvac
  have hiso_smul : ∀ (a : ℂ) (v : (Fin N → Bool) → ℂ), stripIso N (a • v) = a • stripIso N v := fun a v => by
    rw [← stripIso_eq, ← stripIso_eq, Matrix.mulVec_smul]
  have hcosh : ∀ m, Real.cosh ((R : ℝ) * γ m / R) = Real.cosh (kappaR R / R) + 2 * Real.sin (k m / 2) ^ 2 := fun m => by
    rw [hdiv, kappaR_div hR]; exact (hγ m).2
  refine ⟨{ k := k, e := fun m => R * γ m, w := w, ψ := ψ, z := z, onb := honb, k_spec := ?_, lt_e := ?_, cosh_e := hcosh,
            w_orth := hwo, wallEnergy_w := ?_, B_eq := hB, T0_eq := ⟨Λ, hΛ, hT0⟩, number_eq := ?_, norm_z := hz, vacuum_eq := hvz,
            twoWall_eq := ?_ }⟩
  · intro m
    obtain ⟨h1, h2, h3⟩ := hk m
    exact ⟨h1, h2, by push_cast at h3; exact h3⟩
  · intro m
    have h1 := mul_lt_mul_of_pos_left (hγ m).1 hR0
    refine lt_of_eq_of_lt ?_ h1
    unfold kappaR
    ring
  · intro m
    have h0 : wallLaplacian R N *ᵥ w m = (RCLike.ofReal (2 * Real.sin (k m / 2) ^ 2) : ℝ) • w m := hw m
    have h1 := cfc_mulVec (𝕜 := ℝ) (wallLaplacian_isHermitian R N) (v := w m) (r := 2 * Real.sin (k m / 2) ^ 2) h0
      (wallDispersion R)
    have h2 : wallDispersion R (2 * Real.sin (k m / 2) ^ 2) = R * γ m := by
      unfold wallDispersion
      rw [← hcosh m, invCosh_cosh (by rw [hdiv]; exact hγ0 m), hdiv]
    rw [h2] at h1
    exact h1
  · refine honb.eq_diagOp fun S => ?_
    unfold number
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, stripIso_eq]
    have h1 := hnum S
    have h2 : (∑ j, wallCreate R N j * (wallCreate R N j)ᴴ) *ᵥ stripIso N (ψ S) = (S.val.card : ℂ) • stripIso N (ψ S) := h1
    rw [h2, ← stripIso_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, isoMatrix_adj_mul, Matrix.one_mulVec]
    push_cast
    rfl
  · intro v i j
    unfold twoWall
    have h1 : wallCreate R N i *ᵥ (wallCreate R N j *ᵥ stripIso N (vacuum R N)) =
        z • ∑ p, ∑ q, if h : p < q then ((w p i * w q j - w q i * w p j : ℝ) : ℂ) • stripIso N (ψ (twoModes h)) else 0 := by
      rw [hvz, hiso_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
      congr 1
      exact htwo i j
    have h2 : ∑ σ, star ((wallCreate R N i *ᵥ (wallCreate R N j *ᵥ stripIso N (vacuum R N))) σ) * stripIso N v σ =
        star (wallCreate R N i *ᵥ (wallCreate R N j *ᵥ stripIso N (vacuum R N))) ⬝ᵥ stripIso N v := rfl
    rw [h2, h1, star_smul, smul_dotProduct, smul_eq_mul, mul_assoc, ampl_antisymmCoeff_eq, star_sum, sum_dotProduct]
    congr 2
    refine sum_congr rfl fun p _ => ?_
    rw [star_sum, sum_dotProduct]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : p < q
    · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, mul_comm]
      congr 1
      exact stripIso_dot N _ _
    · rw [dite_eq_right h, ite_eq_right h, star_zero, zero_dotProduct]

end IsingParticleCounting
