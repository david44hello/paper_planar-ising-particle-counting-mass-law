-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.CompareStrip

@[expose] public section

/-!
# The two-time law of the strip in the basis of the eigenvectors

The joint law of a function of two rows of the stationary strip is a sum over the eigenvectors of the transfer matrix, with the powers of the
quotients of the eigenvalues as weights. The energies of the strip are the logarithms of these quotients.
-/

namespace IsingParticleCounting

open Filter Topology TransferGap
open scoped Matrix InnerProductSpace

/-! ### Chains with a map of the rows to a finite set -/

section Chain
variable {α κ β : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype κ] [Fintype β] [DecidableEq β] (s : Strip α κ)

/-- The coefficient of a function in the eigenvector `j`. -/
noncomputable def eigCoef (j : α) (f : α → ℝ) : ℝ := ⟪s.V_isHermitian.eigenvectorBasis j, s.weighted f⟫_ℝ

theorem two_rows_spectral (f g : α → ℝ) (n : ℕ) :
    ∑ a, s.π a * f a * ((s.P ^ n) *ᵥ g) a =
      ∑ j, (s.eigenvalue j / s.eigenvalue topEigIdx) ^ n * (eigCoef s j f * eigCoef s j g) := by
  have h1 := s.rowCov_spectral f g n
  rw [Strip.rowCov, sub_eq_iff_eq_add] at h1
  have h2 := Fintype.sum_eq_add_sum_subtype_ne
    (fun j => (s.eigenvalue j / s.eigenvalue topEigIdx) ^ n * (eigCoef s j f * eigCoef s j g)) (topEigIdx : α)
  rw [h1, h2, div_self s.top_pos.ne', one_pow, one_mul, add_comm]
  congr 1
  rw [eigCoef, eigCoef, s.inner_top_weighted, s.inner_top_weighted]

/-- The indicator of the rows with the value `η` of the map `ρ`. -/
def fibre (ρ : α → β) (η : β) (a : α) : ℝ := if ρ a = η then 1 else 0

/-- The probability of the value `η` of the map `ρ`. -/
noncomputable def fibreMass (ρ : α → β) (η : β) : ℝ := ∑ a, s.π a * fibre ρ η a

/-- For each eigenvector the normalized coefficients of the indicators have the sum of squares at most one. -/
theorem sum_eigCoef_sq_le (ρ : α → β) (hm : ∀ η, 0 < fibreMass s ρ η) (j : α) :
    ∑ η, ((Real.sqrt (fibreMass s ρ η))⁻¹ * eigCoef s j (fibre ρ η)) ^ 2 ≤ 1 := by
  have horth : Orthonormal ℝ fun η => (Real.sqrt (fibreMass s ρ η))⁻¹ • s.weighted (fibre ρ η) := by
    rw [orthonormal_iff_ite]
    intro η ζ
    rw [real_inner_smul_left, real_inner_smul_right, s.inner_weighted]
    by_cases h : η = ζ
    · subst h
      have h1 : ∑ a, s.π a * fibre ρ η a * fibre ρ η a = fibreMass s ρ η := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold fibre
        split_ifs <;> ring
      have h2 := Real.mul_self_sqrt (hm η).le
      have h3 := (Real.sqrt_pos.2 (hm η)).ne'
      rw [h1, ite_eq_left rfl]
      field_simp
      linarith
    · have h1 : ∑ a, s.π a * fibre ρ η a * fibre ρ ζ a = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        unfold fibre
        by_cases h2 : ρ a = η
        · rw [ite_eq_right (show ¬ ρ a = ζ from fun h3 => h (h2.symm.trans h3)), mul_zero]
        · rw [ite_eq_right h2, mul_zero, zero_mul]
      rw [h1, ite_eq_right h, mul_zero, mul_zero]
  have h1 := horth.sum_inner_products_le (s.V_isHermitian.eigenvectorBasis j) (s := Finset.univ)
  rw [OrthonormalBasis.norm_eq_one, one_pow] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun η _ => ?_)) h1
  rw [real_inner_smul_left, real_inner_comm, Real.norm_eq_abs, sq_abs, eigCoef]

end Chain

/-! ### The energies of the strip -/

variable {u : ℝ} {R N : ℕ}

/-- The position of an eigenvalue in the decreasing order. -/
noncomputable def eigPos (N : ℕ) : (Fin N → Bool) ≃ Fin (Fintype.card (Fin N → Bool)) :=
  (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N → Bool)))).symm

theorem eigenvalues_congr {α : Type*} [Fintype α] [DecidableEq α] {M M' : Matrix α α ℝ} (h : M = M') (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    hM.eigenvalues₀ = hM'.eigenvalues₀ := by
  subst h; rfl

theorem scaledStrip_eigenvalue (u : ℝ) (R N : ℕ) (j : Fin N → Bool) :
    (scaledStrip u R N).eigenvalue j = stripEigenvalue u R N (eigPos N j) := by
  have h := eigenvalues_congr (rowStrip_V N (betaR_nonneg R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))) (scaledStrip u R N).V_isHermitian
    (stripMatrix_isHermitian N (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ))))
  exact congrFun h (eigPos N j)

theorem eigPos_top (N : ℕ) : eigPos N topEigIdx = ⟨0, Fintype.card_pos⟩ := by
  unfold eigPos topEigIdx
  exact Equiv.symm_apply_apply _ _

/-- The quotient of the eigenvalues as an exponential of the energy, for the positive energies. -/
theorem ratio_pow_eq (hR : 1 ≤ R) (n : ℕ) (j : Fin N → Bool) (hj : 0 < stripEnergy u R N (eigPos N j)) :
    ((scaledStrip u R N).eigenvalue j / (scaledStrip u R N).eigenvalue topEigIdx) ^ n =
      Real.exp (-((n : ℝ) / R) * stripEnergy u R N (eigPos N j)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : 0 ≤ (scaledStrip u R N).eigenvalue j / (scaledStrip u R N).eigenvalue topEigIdx :=
    div_nonneg ((scaledStrip u R N).eigenvalue_nonneg j) (scaledStrip u R N).top_pos.le
  rw [scaledStrip_eigenvalue, scaledStrip_eigenvalue, eigPos_top] at h1 ⊢
  unfold stripEnergy at hj ⊢
  generalize stripEigenvalue u R N (eigPos N j) / stripEigenvalue u R N ⟨0, Fintype.card_pos⟩ = x at *
  have hx : 0 < x := by
    refine lt_of_le_of_ne h1 fun h => ?_
    rw [← h, Real.log_zero, mul_zero] at hj
    exact lt_irrefl 0 hj
  have h2 : -((n : ℝ) / R) * (-R * Real.log x) = n * Real.log x := by field_simp
  rw [h2, Real.exp_natCast_mul, Real.exp_log hx]

/-- The states of the strip with energies at most `a`, the vacuum included. -/
noncomputable def lowStates (u : ℝ) (R N : ℕ) (a : ℝ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun j => stripEnergy u R N (eigPos N j) ≤ a

theorem card_lowStates_le (u : ℝ) (R N : ℕ) (a : ℝ) : ((lowStates u R N a).card : ℝ) ≤ 1 + stripCount u R N a := by
  classical
  have h1 : (lowStates u R N a).card ≤ stripCount u R N a + 1 := by
    unfold stripCount
    refine le_trans ?_ (Finset.card_insert_le (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin N → Bool))) _)
    refine Finset.card_le_card_of_injOn (eigPos N) (fun j hj => ?_) (eigPos N).injective.injOn
    have hj' := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_filter]
    rcases Nat.eq_zero_or_pos (eigPos N j).val with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr ⟨Finset.mem_univ _, h, hj'⟩
  have h2 : ((lowStates u R N a).card : ℝ) ≤ stripCount u R N a + 1 := by exact_mod_cast h1
  linarith

/-- The heat trace over the energies above `a` at the time `n / R`, from the heat trace at an earlier time. -/
theorem sum_high_le (hR : 1 ≤ R) {n : ℕ} {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ (n : ℝ) / R) :
    ∑ j ∈ (lowStates u R N a)ᶜ, ((scaledStrip u R N).eigenvalue j / (scaledStrip u R N).eigenvalue topEigIdx) ^ n ≤
      Real.exp (-((n : ℝ) / R - t) * a) * ∑ i, Real.exp (-t * stripEnergy u R N i) := by
  have hmem : ∀ j ∈ (lowStates u R N a)ᶜ, a < stripEnergy u R N (eigPos N j) := fun j hj => by
    simpa [lowStates] using hj
  calc ∑ j ∈ (lowStates u R N a)ᶜ, ((scaledStrip u R N).eigenvalue j / (scaledStrip u R N).eigenvalue topEigIdx) ^ n
      ≤ ∑ j ∈ (lowStates u R N a)ᶜ, Real.exp (-((n : ℝ) / R - t) * a) * Real.exp (-t * stripEnergy u R N (eigPos N j)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := hmem j hj
        rw [ratio_pow_eq hR n j (ha.trans_lt h1), ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht)]
    _ ≤ ∑ j, Real.exp (-((n : ℝ) / R - t) * a) * Real.exp (-t * stripEnergy u R N (eigPos N j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by positivity
    _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        exact (eigPos N).sum_comp fun i => Real.exp (-t * stripEnergy u R N i)

theorem stripCount_mono (u : ℝ) (R N : ℕ) {a b : ℝ} (h : a ≤ b) : stripCount u R N a ≤ stripCount u R N b :=
  Finset.card_le_card fun _ hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.trans h⟩

end IsingParticleCounting
