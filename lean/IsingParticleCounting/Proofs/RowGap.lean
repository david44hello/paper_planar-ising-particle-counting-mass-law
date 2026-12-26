-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.GapDense
public import IsingParticleCounting.Proofs.GapSpins
public import IsingParticleCounting.Proofs.RowSemigroup

@[expose] public section

/-!
# The gap of the row is at least seven
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- `4 (β - β*) ≥ 7 / R` near the critical point: the quotient tends to `8 / R`. -/
theorem wall_gap_eventually : ∀ᶠ R : ℕ in atTop, 7 / (R : ℝ) ≤ 4 * (betaR R - betaStar (betaR R)) := by
  filter_upwards [eventually_ge_atTop 40] with R hR
  have hR' : (40 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  set e : ℝ := 1 / R with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) hR'
  have hβ0 : 0 < betaR R := by unfold betaR; linarith [betaC_pos]
  -- the hyperbolic sine on the two sides
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have h2' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2'' : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hup : 1 + 2 * Real.sqrt 2 * e ≤ Real.sinh (2 * betaR R) := by
    have h3 : 2 * betaR R = 2 * betaC + 2 * e := by unfold betaR; ring
    rw [h3, Real.sinh_add, sinh_two_betaC, cosh_two_betaC, one_mul]
    have h4 := Real.one_le_cosh (2 * e)
    have h5 : 2 * e ≤ Real.sinh (2 * e) := Real.self_le_sinh_iff.2 (by positivity)
    nlinarith
  have hlow : 1 - Real.sqrt 2 * (8 / 5 * e) ≤ Real.sinh (2 * betaC - 3 / 2 * e) := by
    rw [Real.sinh_sub, sinh_two_betaC, cosh_two_betaC, one_mul]
    have h4 := Real.one_le_cosh (3 / 2 * e)
    have h5 : Real.sinh (3 / 2 * e) ≤ 8 / 5 * e := by
      have h6 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 3 / 2 * e) (by rw [abs_of_pos (by positivity)]; linarith))
      have h7 := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(3 / 2 * e)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith))
      rw [Real.sinh_eq]
      nlinarith
    nlinarith
  have hprod := sinh_mul_sinh_betaStar hβ0
  have hstar : 2 * betaStar (betaR R) ≤ 2 * betaC - 3 / 2 * e := by
    rw [← Real.sinh_le_sinh]
    refine le_trans ?_ hlow
    have hpos : 0 < Real.sinh (2 * betaR R) := lt_of_lt_of_le (by positivity) hup
    have hs0 : 0 ≤ Real.sinh (2 * betaStar (betaR R)) := by
      by_contra hc
      push Not at hc
      nlinarith
    have h8 : 1 ≤ (1 + 2 * Real.sqrt 2 * e) * (1 - Real.sqrt 2 * (8 / 5 * e)) := by
      have h12 : (1 + 2 * Real.sqrt 2 * e) * (1 - Real.sqrt 2 * (8 / 5 * e)) = 1 + e * (2 / 5 * Real.sqrt 2 - 32 / 5 * e) := by
        linear_combination (-(16 / 5) * e ^ 2) * h2'
      have h13 : 0 ≤ e * (2 / 5 * Real.sqrt 2 - 32 / 5 * e) := mul_nonneg he0.le (by linarith)
      linarith
    have h9 : (1 + 2 * Real.sqrt 2 * e) * Real.sinh (2 * betaStar (betaR R)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hup hs0).trans_eq hprod
    have h10 : 0 < 1 + 2 * Real.sqrt 2 * e := by positivity
    exact le_of_mul_le_mul_left (h9.trans h8) h10
  have h11 : 7 / (R : ℝ) = 7 * e := by rw [he]; ring
  rw [h11]
  unfold betaR at hstar ⊢
  linarith

theorem integral_cellInd (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    ∫ σ, cellInd n I ξ σ ∂(law u R) = (rowLaw u R).real (cyl I ξ) := by
  have h1 := (measurePreserving_rowAt hu R n).measureReal_preimage (measurableSet_cyl I ξ).nullMeasurableSet
  rw [← h1, rowAt_preimage_cyl, cellInd, integral_indicator_const _ (measurableSet_cyl _ _), smul_eq_mul, mul_one]

theorem inner_cellVec_rowVac (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    ⟪cellVec u R I ξ, rowVac u R⟫_ℂ = ((cellNorm u R I ξ * (rowLaw u R).real (cyl I ξ) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [inner_cellVec hu, setIntegral_congr_ae (measurableSet_cyl I ξ) ((coeFn_rowVac hu R).mono fun x hx _ => hx)]
  simp

/-- The correlations of the cells decay at the rate of the strip. -/
theorem cell_decay (hu : 0 ≤ u) (hR : 1 ≤ R) (I J : Finset ℤ) (ξ η : ℤ → Bool) : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    ‖⟪cellVec u R I ξ, (transfer u R 1 ^ n) (cellVec u R J η)⟫_ℂ -
      ⟪cellVec u R I ξ, rowVac u R⟫_ℂ * ⟪rowVac u R, cellVec u R J η⟫_ℂ‖ ≤ C * Real.exp (-(4 * (betaR R - betaStar (betaR R)))) ^ n := by
  refine ⟨cellNorm u R I ξ * cellNorm u R J η * (I.card * J.card), fun n hn => ?_⟩
  have hcard : ∀ (t : ℤ) (K : Finset ℤ), (rowSites t K).card = K.card := fun t K => Finset.card_map _
  have h1 := abs_cov_le_of_spins (law_fkg hu R) (dependsOn_cellInd 0 I ξ) (dependsOn_cellInd (n : ℤ) J η)
    (fun σ => abs_le.2 ⟨by linarith [cellInd_nonneg 0 I ξ σ], cellInd_le_one 0 I ξ σ⟩)
    (fun σ => abs_le.2 ⟨by linarith [cellInd_nonneg (n : ℤ) J η σ], cellInd_le_one (n : ℤ) J η σ⟩)
    (δ := Real.exp (-(4 * (betaR R - betaStar (betaR R)))) ^ n) fun x hx y hy =>
      cov_law_le hu hR x y hn (by rw [(mem_rowSites.1 hx).2, (mem_rowSites.1 hy).2, zero_add])
  rw [hcard, hcard, integral_cellInd hu, integral_cellInd hu] at h1
  rw [← transfer_eq_pow hu, inner_transfer, inner_readRow_cellVec hu, inner_cellVec_rowVac hu, ← inner_conj_symm (rowVac u R),
    inner_cellVec_rowVac hu, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hc : 0 < cellNorm u R I ξ * cellNorm u R J η := mul_pos (cellNorm_pos hu R I ξ) (cellNorm_pos hu R J η)
  have h2 : cellNorm u R I ξ * cellNorm u R J η * (∫ σ, cellInd 0 I ξ σ * cellInd (n : ℤ) J η σ ∂(law u R)) -
      cellNorm u R I ξ * (rowLaw u R).real (cyl I ξ) * (cellNorm u R J η * (rowLaw u R).real (cyl J η)) =
      cellNorm u R I ξ * cellNorm u R J η * ((∫ σ, cellInd 0 I ξ σ * cellInd (n : ℤ) J η σ ∂(law u R)) -
        (rowLaw u R).real (cyl I ξ) * (rowLaw u R).real (cyl J η)) := by ring
  rw [h2, abs_mul, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left h1 hc.le).trans_eq (by ring)

/-- **The row gap** (part (i) of Theorem 2.1): at least `7` for all large `R`, for each positive field. -/
theorem rowGap_eventually (u : ℝ) (hu : 0 < u) (_hu1 : u ≤ 1) : ∀ᶠ R : ℕ in atTop, RowGap u R := by
  filter_upwards [wall_gap_eventually, eventually_ge_atTop 1] with R hgap hR f hf
  have hdense : Dense ((Submodule.span ℂ {f : RowSpace u R | ∃ (I : Finset ℤ) (ξ : ℤ → Bool), f = cellVec u R I ξ} :
      Submodule ℂ (RowSpace u R)) : Set (RowSpace u R)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.2 (dense_span_cellVec hu.le R)
  have h1 := gap_of_dense_correlations (transfer u R 1) (inner_transfer_symm hu.le R 1) (norm_transfer_le hu.le R 1) (norm_rowVac hu.le R)
    (transfer_rowVac hu.le R 1) hdense (Real.exp_pos (-(4 * (betaR R - betaStar (betaR R)))))
    (fun v hv => decay_span (transfer u R 1) (rowVac u R) _ (by
      rintro _ ⟨I, ξ, rfl⟩ _ ⟨J, η, rfl⟩
      exact cell_decay hu.le hR I J ξ η) v hv v hv) hf
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hgap)) (norm_nonneg _))

end IsingParticleCounting
