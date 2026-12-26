-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.CompareAlg
public import IsingParticleCounting.Proofs.CompareSpectral
public import IsingParticleCounting.Proofs.TraceSub

@[expose] public section

/-!
# The localized trace and the strip at one scale

For one field, one scale `R`, an interval of the length `L`, a padding `D` and a time `2 T`: the localized trace below the energy `a` is at most
the number of the energies of the strip below `a'`, plus explicit error terms.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology TransferGap
open scoped Matrix InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The part of a row of the strip on the interval `I`, where the first column of the strip is `-d`. -/
def middle (d N : ℕ) (I : Finset ℤ) (ζ : Fin N → Bool) : I → Bool := fun i =>
  if h : ((i : ℤ) + d).toNat < N then ζ ⟨((i : ℤ) + d).toNat, h⟩ else true

theorem middle_rowPiece {d N : ℕ} {I : Finset ℤ} (hI : ∀ i ∈ I, 0 ≤ i ∧ i + d < N) (t : ℤ) (σ : Config) :
    middle d N I (rowPiece (-(d : ℤ)) N t σ) = fun i : I => rowAt t σ i := by
  funext i
  obtain ⟨h1, h2⟩ := hI i i.2
  unfold middle rowPiece rowAt
  rw [dite_eq_left (show ((i : ℤ) + d).toNat < N by omega)]
  congr 2
  dsimp only
  omega

theorem cellInd_eq_fibre {d N : ℕ} {I : Finset ℤ} (hI : ∀ i ∈ I, 0 ≤ i ∧ i + d < N) (t : ℤ) (η : I → Bool) (σ : Config) :
    cellInd t I (extendOff I η) σ = fibre (middle d N I) η (rowPiece (-(d : ℤ)) N t σ) := by
  classical
  have h1 : σ ∈ cyl (rowSites t I) (allRows (extendOff I η)) ↔ middle d N I (rowPiece (-(d : ℤ)) N t σ) = η := by
    rw [middle_rowPiece hI, ← rowAt_preimage_cyl, Set.mem_preimage, mem_cyl_extendOff]
  unfold cellInd fibre
  by_cases h : middle d N I (rowPiece (-(d : ℤ)) N t σ) = η
  · rw [Set.indicator_of_mem (h1.2 h), ite_eq_left h]
  · rw [Set.indicator_of_notMem fun hh => h (h1.1 hh), ite_eq_right h]

/-- The joint probability of two assignments, as the probability of one assignment on two rows. -/
theorem cellInd_mul_eq {n : ℕ} (hn : 1 ≤ n) (I : Finset ℤ) (ξ χ : ℤ → Bool) (σ : Config) :
    (cyl (rowSites 0 I ∪ rowSites n I) fun x => if x.2 = 0 then ξ x.1 else χ x.1).indicator (fun _ => (1 : ℝ)) σ =
      cellInd 0 I ξ σ * cellInd n I χ σ := by
  classical
  have h1 : (cyl (rowSites 0 I ∪ rowSites n I) fun x => if x.2 = 0 then ξ x.1 else χ x.1) =
      cyl (rowSites 0 I) (allRows ξ) ∩ cyl (rowSites n I) (allRows χ) := by
    ext τ
    simp only [Set.mem_inter_iff, mem_cyl, Finset.mem_union, allRows]
    constructor
    · intro h
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have := h x (Or.inl hx)
        rwa [ite_eq_left (mem_rowSites.1 hx).2] at this
      · have := h x (Or.inr hx)
        have h2 := (mem_rowSites.1 hx).2
        rwa [ite_eq_right (show ¬ x.2 = 0 by omega)] at this
    · rintro ⟨h2, h3⟩ x hx
      rcases hx with hx | hx
      · rw [ite_eq_left (mem_rowSites.1 hx).2]
        exact h2 x hx
      · have h4 := (mem_rowSites.1 hx).2
        rw [ite_eq_right (show ¬ x.2 = 0 by omega)]
        exact h3 x hx
  rw [h1, cellInd, cellInd]
  by_cases h2 : σ ∈ cyl (rowSites 0 I) (allRows ξ) <;> by_cases h3 : σ ∈ cyl (rowSites n I) (allRows χ) <;> simp [h2, h3]

theorem norm_sum_cells_sq (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (x : (I → Bool) → ℝ) :
    ‖∑ η, ((x η : ℝ) : ℂ) • cells u R I η‖ ^ 2 = ∑ η, x η ^ 2 := by
  classical
  have h1 := (orthonormal_iff_ite.1 (isFrame_cells hu R I).orth)
  rw [← qform_gram]
  unfold qform
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single η]
  · dsimp only
    rw [h1, ite_eq_left rfl, Complex.one_re]; ring
  · intro ζ _ hne
    dsimp only
    rw [h1, ite_eq_right (Ne.symm hne), Complex.zero_re, mul_zero]
  · simp

/-- **The comparison at one scale.** -/
theorem localTrace_le_strip {C c : ℝ} {L D T : ℕ} (hu : 0 ≤ u) (hR : 1 ≤ R) (hL : 1 ≤ L) (hT1 : 1 ≤ T) (hC : 0 ≤ C) (h : RowEstimates C c u R)
    (hD : C * aU u ((2 * L : ℕ) : ℝ) ≤ D) (hT : C * aU u L ≤ T) (hδ : C * Real.exp (-c * D) ≤ 1 / 2) (a : ℝ) {a' s : ℝ} (ha' : 0 ≤ a')
    (hs : s ≤ 2 * T) :
    localTrace u R L a ≤ (1 + stripCount u R ((L + 2 * D) * R) a') + Real.exp (a * (2 * T)) *
      (Real.exp (-(2 * T - s) * a') * ∑ i, Real.exp (-s * stripEnergy u R ((L + 2 * D) * R) i) +
        (4 + (1 + stripCount u R ((L + 2 * D) * R) a')) * (10 * (C * Real.exp (-c * D)))) := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨N, hN⟩ : ∃ N, N = (L + 2 * D) * R := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨m, hm⟩ : ∃ m, m = T * R := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = m + m := ⟨_, rfl⟩
  have hmR : (m : ℝ) / R = T := by rw [hm]; push_cast; field_simp
  have hnR : (n : ℝ) / R = 2 * T := by rw [hn]; push_cast; rw [add_div, hmR]; ring
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.mul_pos hT1 hR
  have hn1 : 1 ≤ n := by omega
  set I : Finset ℤ := seg R 0 L with hI
  have hmemI : ∀ i ∈ I, 0 ≤ i ∧ i < (L : ℤ) * R := fun i hi => by
    rw [hI, seg, Finset.mem_Ico, zero_mul] at hi
    exact hi
  have hIN : ∀ i ∈ I, 0 ≤ i ∧ i + ((D * R : ℕ) : ℤ) < N := fun i hi => by
    obtain ⟨h1, h2⟩ := hmemI i hi
    refine ⟨h1, ?_⟩
    rw [hN]
    push_cast
    nlinarith [mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg R)]
  set S := scaledStrip u R N with hS
  set ρ := middle (D * R) N I with hρ
  set δ : ℝ := C * Real.exp (-c * D) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  -- the probabilities in the plane
  set p : (I → Bool) → ℝ := fun η => (rowLaw u R).real (cyl I (extendOff I η)) with hp
  set q : (I → Bool) → (I → Bool) → ℝ := fun η ζ => ∫ σ, cellInd 0 I (extendOff I η) σ * cellInd n I (extendOff I ζ) σ ∂(law u R) with hq
  have hp0 : ∀ η, 0 < p η := fun η => rowLaw_cyl_pos hu R I _
  have hq0 : ∀ η ζ, 0 ≤ q η ζ := fun η ζ => integral_nonneg fun σ => mul_nonneg (cellInd_nonneg _ _ _ σ) (cellInd_nonneg _ _ _ σ)
  -- the comparison with the probabilities in the strip
  have hr : ∀ η, |fibreMass S ρ η - p η| ≤ δ * p η := by
    intro η
    have h1 := strip_ratio hu hR hN hL hn1 h.ratio hD (U := rowSites 0 I)
      (fun x hx => ⟨hmemI _ (mem_rowSites.1 hx).1, Or.inl (mem_rowSites.1 hx).2⟩) (allRows (extendOff I η)) (fibre ρ η) (fun _ => 1)
      (fun σ => by rw [mul_one]; exact cellInd_eq_fibre hIN 0 η σ)
    rw [← rowLaw_cyl_eq hu] at h1
    have h2 : (S.P ^ n) *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 :=
      (Matrix.mem_rowStochastic.1 (Submonoid.pow_mem _ S.P_mem_rowStochastic n)).2
    rw [h2] at h1
    simp only [mul_one] at h1
    exact h1
  have hz : ∀ η ζ, |∑ b, S.π b * fibre ρ η b * ((S.P ^ n) *ᵥ fibre ρ ζ) b - q η ζ| ≤ δ * q η ζ := by
    intro η ζ
    have h1 := strip_ratio hu hR hN hL hn1 h.ratio hD (U := rowSites 0 I ∪ rowSites n I)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with hx | hx
        · exact ⟨hmemI _ (mem_rowSites.1 hx).1, Or.inl (mem_rowSites.1 hx).2⟩
        · exact ⟨hmemI _ (mem_rowSites.1 hx).1, Or.inr (mem_rowSites.1 hx).2⟩)
      (fun x => if x.2 = 0 then extendOff I η x.1 else extendOff I ζ x.1) (fibre ρ η) (fibre ρ ζ)
      (fun σ => by rw [cellInd_mul_eq hn1, cellInd_eq_fibre hIN, cellInd_eq_fibre hIN, zero_add])
    have h2 : pr (law u R) (rowSites 0 I ∪ rowSites n I) (fun x => if x.2 = 0 then extendOff I η x.1 else extendOff I ζ x.1) = q η ζ := by
      simp only [hq]
      rw [← integral_congr_ae (Eventually.of_forall fun σ => cellInd_mul_eq hn1 I (extendOff I η) (extendOff I ζ) σ),
        integral_indicator_const _ (measurableSet_cyl _ _), smul_eq_mul, mul_one]
      rfl
    rwa [h2] at h1
  have hr0 : ∀ η, 0 < fibreMass S ρ η := fun η => by
    have h1 := (abs_le.1 (hr η)).1
    have h2 := mul_le_mul_of_nonneg_right hδ (hp0 η).le
    have h3 := hp0 η
    linarith
  -- the matrices
  set e := cells u R I with he
  have hcomb : ∀ (A : RowSpace u R →L[ℂ] RowSpace u R) (x : (I → Bool) → ℝ),
      qform (fun η ζ => (⟪A (e η), A (e ζ)⟫_ℂ).re) x = ‖A (∑ η, ((x η : ℝ) : ℂ) • e η)‖ ^ 2 := fun A x => by
    rw [qform_gram, map_sum]
    simp only [map_smul]
  have hA : ∀ η ζ, (⟪transfer u R m (e η), transfer u R m (e ζ)⟫_ℂ).re = (Real.sqrt (p η))⁻¹ * (Real.sqrt (p ζ))⁻¹ * q η ζ := by
    intro η ζ
    rw [inner_transfer_symm hu]
    have h1 : transfer u R m (transfer u R m (e ζ)) = transfer u R n (e ζ) := by rw [hn, transfer_add hu]; rfl
    rw [h1, inner_transfer, he, cells, cells, inner_readRow_cellVec hu, Complex.ofReal_re]
    rfl
  have hdiag : ∀ (A : RowSpace u R →L[ℂ] RowSpace u R) η, (⟪A (e η), A (e η)⟫_ℂ).re = ‖A (e η)‖ ^ 2 := fun A η => by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) (A (e η))
    simpa using this
  have hmain := trace_compare (G := fun η ζ => (⟪lowProj u R a (e η), lowProj u R a (e ζ)⟫_ℂ).re)
    (A := fun η ζ => (⟪transfer u R m (e η), transfer u R m (e ζ)⟫_ℂ).re)
    (B := fun η ζ => (Real.sqrt (fibreMass S ρ η))⁻¹ * (Real.sqrt (fibreMass S ρ ζ))⁻¹ *
      ∑ b, S.π b * fibre ρ η b * ((S.P ^ n) *ᵥ fibre ρ ζ) b)
    (Λ := Real.exp (a * (2 * T))) (δ := 10 * δ) (τ := 4) (c := fun k => (S.eigenvalue k / S.eigenvalue topEigIdx) ^ n)
    (v := fun k η => (Real.sqrt (fibreMass S ρ η))⁻¹ * eigCoef S k (fibre ρ η)) (lowStates u R N a') (Real.exp_pos _).le (by positivity)
    (fun x => by
      rw [hcomb, ← norm_sum_cells_sq hu R I x]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_lowProj_le a _) 2)
    (fun x => by
      rw [hcomb, hcomb]
      generalize (∑ η, ((x η : ℝ) : ℂ) • e η) = f
      have h1 : lowProj u R a f = liftOp u R a m (lowProj u R a (transfer u R m f)) :=
        congrArg (fun A : RowSpace u R →L[ℂ] RowSpace u R => A f) (lowProj_eq_lift hu R a m)
      have h2 : ‖lowProj u R a f‖ ≤ Real.exp (a * T) * ‖transfer u R m f‖ := by
        rw [h1]
        refine ((liftOp u R a m).le_opNorm _).trans ?_
        have h3 := norm_liftOp_le hu R a m
        rw [hmR] at h3
        exact mul_le_mul h3 (norm_lowProj_le a _) (norm_nonneg _) (Real.exp_pos _).le
      have h4 : Real.exp (a * (2 * T)) = Real.exp (a * T) ^ 2 := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [h4, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2)
    (fun x => by
      rw [hcomb, ← norm_sum_cells_sq hu R I x]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_transfer_le hu R m _) 2)
    (by
      simp only [hdiag]
      have hLR : (0 : ℤ) * R ≤ (L : ℤ) * R := by rw [zero_mul]; positivity
      refine hsSq_transfer_le hu h.kernel hLR (n := m) ?_
      rw [hmR]
      have h1 : (((L : ℤ) * R - 0 * R : ℤ) : ℝ) / R = L := by push_cast; field_simp; ring
      rw [h1]
      exact hT)
    (fun η ζ => by
      simp only [hA]
      exact abs_normalized_sub_le (hp0 η) (hp0 ζ) (hq0 η ζ) hδ0 hδ (hr η) (hr ζ) (hz η ζ))
    (fun η ζ => by
      rw [two_rows_spectral, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring)
    (fun k => pow_nonneg (div_nonneg (S.eigenvalue_nonneg k) S.top_pos.le) n)
    (fun k => sum_eigCoef_sq_le S ρ hr0 k)
  simp only [hdiag] at hmain
  have hcard := card_lowStates_le u R N a'
  have hhigh := sum_high_le (u := u) (N := N) hR (n := n) ha' (t := s) (by rw [hnR]; exact hs)
  rw [hnR] at hhigh
  refine le_trans (le_of_eq rfl) (hmain.trans ?_)
  refine add_le_add hcard (mul_le_mul_of_nonneg_left (add_le_add hhigh ?_) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IsingParticleCounting
