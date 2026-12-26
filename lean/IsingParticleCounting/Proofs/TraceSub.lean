-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.TraceNuclear
public import IsingParticleCounting.Proofs.TraceSplit

@[expose] public section

/-!
# The localized trace is almost subadditive

`F(2 L - d) ≤ 2 F(L) + C e^{-cd}` for overlaps `d ≥ C a_u(L)`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-! ### Translations of an interval -/

theorem rowLaw_cyl_shift (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    (rowLaw u R).real (cyl (I.map (Equiv.addRight k).toEmbedding) fun i => ξ (i - k)) = (rowLaw u R).real (cyl I ξ) := by
  have h1 : shiftRow k ⁻¹' cyl I ξ = cyl (I.map (Equiv.addRight k).toEmbedding) fun i => ξ (i - k) := by
    ext x
    simp only [Set.mem_preimage, mem_cyl, Finset.mem_map, shiftRow]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (i + k) ⟨i, hi, rfl⟩
  rw [← h1, measureReal_def, measureReal_def, (measurePreserving_shiftRow hu R k).measure_preimage (measurableSet_cyl I ξ).nullMeasurableSet]

theorem shiftOp_cellVec (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    shiftOp hu R k (cellVec u R I ξ) = cellVec u R (I.map (Equiv.addRight k).toEmbedding) fun i => ξ (i - k) := by
  have := isProbabilityMeasure_rowLaw hu R
  refine Lp.ext ?_
  have h1 : ∀ (J : Finset ℤ) (ζ : ℤ → Bool), cellVec u R J ζ =ᵐ[rowLaw u R] (cyl J ζ).indicator fun _ => ((cellNorm u R J ζ : ℝ) : ℂ) := by
    intro J ζ
    rw [cellVec_eq hu]
    exact indicatorConstLp_coeFn
  filter_upwards [coeFn_shiftOp hu R k (cellVec u R I ξ), (measurePreserving_shiftRow hu R k).quasiMeasurePreserving.ae (h1 I ξ),
    h1 (I.map (Equiv.addRight k).toEmbedding) fun i => ξ (i - k)] with x h2 h3 h4
  rw [h2, h3, h4]
  have h5 : cellNorm u R (I.map (Equiv.addRight k).toEmbedding) (fun i => ξ (i - k)) = cellNorm u R I ξ := by
    unfold cellNorm; rw [rowLaw_cyl_shift hu]
  have h6 : shiftRow k x ∈ cyl I ξ ↔ x ∈ cyl (I.map (Equiv.addRight k).toEmbedding) fun i => ξ (i - k) := by
    simp only [mem_cyl, Finset.mem_map, shiftRow]
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (i + k) ⟨i, hi, rfl⟩
  rw [h5]
  by_cases h : shiftRow k x ∈ cyl I ξ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (h6.1 h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun hh => h (h6.2 hh)]

/-- The Hilbert--Schmidt norm of `P E_I` is invariant under translations. -/
theorem fhs_lowProj_shift (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (I : Finset ℤ) (a : ℝ) :
    fhs (cells u R (I.map (Equiv.addRight k).toEmbedding)) (lowProj u R a) = fhs (cells u R I) (lowProj u R a) := by
  classical
  let f : I ≃ I.map (Equiv.addRight k).toEmbedding :=
    { toFun := fun i => ⟨i + k, Finset.mem_map.2 ⟨i, i.2, rfl⟩⟩
      invFun := fun j => ⟨j - k, by
        obtain ⟨i, hi, hij⟩ := Finset.mem_map.1 j.2
        rw [← hij]
        simpa using hi⟩
      left_inv := fun i => by simp
      right_inv := fun j => by simp }
  unfold fhs
  rw [← Equiv.sum_comp (f.arrowCongr (Equiv.refl Bool))]
  refine Finset.sum_congr rfl fun η _ => ?_
  have h1 : cells u R (I.map (Equiv.addRight k).toEmbedding) (f.arrowCongr (Equiv.refl Bool) η) = shiftOp hu R k (cells u R I η) := by
    unfold cells
    rw [shiftOp_cellVec hu]
    congr 1
    funext i
    by_cases hi : i - k ∈ I
    · have hi' : i ∈ I.map (Equiv.addRight k).toEmbedding := Finset.mem_map.2 ⟨i - k, hi, by simp⟩
      simp only [extendOff, dite_eq_left hi, dite_eq_left hi']
      rfl
    · have hi' : i ∉ I.map (Equiv.addRight k).toEmbedding := fun hh => by
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hh
        exact hi (by rw [← hji]; simpa using hj)
      simp only [extendOff, dite_eq_right hi, dite_eq_right hi']
  rw [h1, lowProj_shiftOp hu, LinearIsometry.norm_map]

theorem seg_shift (R : ℕ) (a b k : ℤ) : (seg R a b).map (Equiv.addRight (k * (R : ℤ))).toEmbedding = seg R (a + k) (b + k) := by
  ext i
  simp only [seg, Finset.mem_map, Finset.mem_Ico]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight, add_mul]
    omega
  · intro ⟨h1, h2⟩
    rw [add_mul] at h1 h2
    exact ⟨i - k * R, by omega, by simp⟩

/-! ### Two overlapping intervals -/

theorem aU_double {L d : ℕ} (hd : d ≤ L) (hu : 0 < u) (hu1 : u ≤ 1) : aU u ((2 * L - d : ℕ) : ℝ) ≤ 2 * aU u L := by
  have h1 := aU_one_le hu hu1 (p := (L : ℝ)) (by positivity)
  have h2 : ((2 * L - d : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast Nat.sub_le _ _
  have h3 : Real.log (2 + ((2 * L - d : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (2 + L) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  unfold aU at h1 ⊢
  linarith

theorem norm_rowExp_sub_le (I I' : Set ℤ) : ‖rowExp u R I - rowExp u R I'‖ ≤ 2 := by
  have h : ∀ I : Set ℤ, ‖rowExp u R I‖ ≤ 1 := fun I =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact norm_rowExp_le I f
  calc _ ≤ ‖rowExp u R I‖ + ‖rowExp u R I'‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [h I, h I']

theorem localTrace_eq (L : ℕ) (a : ℝ) : localTrace u R L a = fhs (cells u R (seg R 0 L)) (lowProj u R a) := rfl

theorem localTrace_nonneg (L : ℕ) (a : ℝ) : 0 ≤ localTrace u R L a := fhs_nonneg _ _

/-- **Lemma 3.2.** The localized trace of two intervals of the length `L` that overlap by `d`. -/
theorem exists_subadditive {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ C₂ c₂ : ℝ, 0 < C₂ ∧ 0 < c₂ ∧ ∀ (u : ℝ) (R : ℕ), 0 < u → u ≤ 1 →
    1 ≤ R → RowEstimates C c u R → ∀ a : ℝ, 0 < a → a ≤ 9 → ∀ L d : ℕ, C₂ * aU u L ≤ d → d < L →
      localTrace u R (2 * L - d) a ≤ 2 * localTrace u R L a + C₂ * Real.exp (-c₂ * d) := by
  obtain ⟨K, hK, hnuc⟩ := exists_nuclear_bound hC hc
  refine ⟨2 * C + 4 * K / c + 72 * C / c + 4 * Real.exp 9 * Real.sqrt (4 * C) + 4 * C, c / 8, by positivity, by positivity,
    fun u R hu hu1 hR h a ha ha9 L d hd hdL => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set a0 := aU u L with ha0
  have ha1 : 1 ≤ a0 := aU_one_le hu hu1 (by positivity)
  have hs0 : 0 ≤ Real.exp 9 * Real.sqrt (4 * C) := by positivity
  have hcoef : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * C + 4 * K / c + 72 * C / c + 4 * Real.exp 9 * Real.sqrt (4 * C) + 4 * C → x * a0 ≤ d :=
    fun x _ hx => (mul_le_mul_of_nonneg_right hx (by linarith)).trans hd
  have hp1 : 0 ≤ 4 * K / c := by positivity
  have hp2 : 0 ≤ 72 * C / c := by positivity
  have hd1 : 2 * C * a0 ≤ d := hcoef _ (by positivity) (by linarith)
  have hd2 : 2 * K * a0 ≤ c / 2 * d := by
    have h1 := hcoef (4 * K / c) hp1 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / 2 by positivity)
    calc 2 * K * a0 = c / 2 * (4 * K / c * a0) := by field_simp; norm_num
      _ ≤ _ := h2
  have hd3 : 9 * C * a0 ≤ c / 8 * d := by
    have h1 := hcoef (72 * C / c) hp2 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / 8 by positivity)
    calc 9 * C * a0 = c / 8 * (72 * C / c * a0) := by field_simp; norm_num
      _ ≤ _ := h2
  -- the intervals
  have hsub : ((2 * L - d : ℕ) : ℤ) = 2 * L - d := by omega
  set J := seg R 0 (2 * L - d : ℕ) with hJ
  set A := seg R 0 L with hA
  set B := seg R (L - d : ℤ) (2 * L - d : ℕ) with hB
  have hAJ : A ⊆ J := Finset.Ico_subset_Ico le_rfl (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R))
  have hBJ : B ⊆ J := Finset.Ico_subset_Ico (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R)) le_rfl
  have hBA : fhs (cells u R B) (lowProj u R a) = fhs (cells u R A) (lowProj u R a) := by
    have h1 := seg_shift R 0 L (L - d : ℤ)
    rw [zero_add, show (L : ℤ) + (L - d) = ((2 * L - d : ℕ) : ℤ) by omega] at h1
    rw [hB, ← h1, fhs_lowProj_shift hu.le]
  set EJ := rowExp u R (J : Set ℤ) with hEJ
  set EA := rowExp u R (A : Set ℤ) with hEA
  set EB := rowExp u R (B : Set ℤ) with hEB
  set P := lowProj u R a with hP
  have hPP : ∀ f, P (P f) = P f := fun f => lowProj_lowProj le_rfl f
  -- the product of the two ends
  have hends : ‖((EJ - EA) ∘L (EJ - EB)) ∘L P‖ ≤ C * Real.exp (-c * d) := by
    have h1 := h.ends (0 * R) ((2 * L - d : ℕ) * R) (L * R) ((L - d) * R) (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R))
      (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R)) (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R))
    have h2 : (((L * R - (L - d) * R : ℤ)) : ℝ) / R = d := by push_cast; field_simp; ring
    have h3 : (((((2 * L - d : ℕ) : ℤ) * R - 0 * R : ℤ)) : ℝ) / R = ((2 * L - d : ℕ) : ℝ) := by
      rw [zero_mul, sub_zero, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_div_assoc, div_self hR0.ne', mul_one]
    rw [h2, h3] at h1
    have h4 := h1 (by have := aU_double hdL.le hu hu1; nlinarith)
    have h5 : ((EJ - EA) ∘L (EJ - EB)) ∘L P = (((EJ - EA) ∘L (EJ - EB)) ∘L lowProj u R 9) ∘L P := by
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.comp_apply]
      rw [hP, lowProj_lowProj ha9]
    have h6 : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul]; exact norm_lowProj_le a f
    rw [h5]
    calc _ ≤ ‖((EJ - EA) ∘L (EJ - EB)) ∘L lowProj u R 9‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (C * Real.exp (-c * d)) * 1 := mul_le_mul h4 h6 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  set δ := Real.sqrt (4 * C) * Real.exp (-(c / 4) * d) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ2 : δ ^ 2 = 4 * C * Real.exp (-(c / 2) * d) := by
    rw [hδ, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have htr : ‖ftr (cells u R J) ((((EJ - EB) ∘L (EJ - EA)) ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P)) ∘L P)‖ ≤ δ ^ 2 := by
    have h1 := hnuc u R hu hu1 hR h a ha ha9 0 (2 * L - d) (((EJ - EB) ∘L (EJ - EA)) ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P))
    rw [zero_add] at h1
    refine h1.trans ?_
    have h2 : ‖((EJ - EB) ∘L (EJ - EA)) ∘L (((EJ - EA) ∘L (EJ - EB)) ∘L P)‖ ≤ 4 * (C * Real.exp (-c * d)) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hends (norm_nonneg _) (by norm_num))
      calc _ ≤ ‖EJ - EB‖ * ‖EJ - EA‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 2 * 2 := mul_le_mul (norm_rowExp_sub_le _ _) (norm_rowExp_sub_le _ _) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have h3 : K * aU u ((2 * L - d : ℕ) : ℝ) ≤ c / 2 * d := by
      have := mul_le_mul_of_nonneg_left (aU_double hdL.le hu hu1) hK.le
      linarith
    calc _ ≤ 4 * (C * Real.exp (-c * d)) * Real.exp (c / 2 * d) :=
          mul_le_mul h2 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (by positivity)
      _ = 4 * C * (Real.exp (-c * d) * Real.exp (c / 2 * d)) := by ring
      _ = δ ^ 2 := by rw [hδ2, ← Real.exp_add]; congr 2; ring
  have hmain := fhs_subadditive (isFrame_cells hu.le R J) (isFrame_cells hu.le R A) (isFrame_cells hu.le R B)
    (fun f => rowExp_rowExp_of_subset (by exact_mod_cast hAJ) f) (fun f => rowExp_rowExp_of_subset (by exact_mod_cast hBJ) f)
    (lowProj_symm a) hPP hδ0 htr
  rw [hBA] at hmain
  have hroot : Real.sqrt (fhs (cells u R A) P) ≤ 2 * Real.exp 9 * Real.exp (c / 8 * d) := by
    have h1 := sqrt_hs_lowProj_wide_le hC hu hu1 hR h ha9 0 L 0
    rw [wide_zero, zero_add] at h1
    refine h1.trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    simp only [Nat.cast_zero, add_zero, Real.log_one]
    linarith
  have hF : fhs (cells u R A) P = localTrace u R L a := rfl
  change fhs (cells u R J) P ≤ _
  have hsq := Real.sq_sqrt (fhs_nonneg (cells u R A) P)
  have hcr : Real.sqrt (fhs (cells u R A) P) * δ ≤ 2 * Real.exp 9 * Real.sqrt (4 * C) * Real.exp (-(c / 8) * d) := by
    calc _ ≤ 2 * Real.exp 9 * Real.exp (c / 8 * d) * δ := mul_le_mul_of_nonneg_right hroot hδ0
      _ = 2 * Real.exp 9 * Real.sqrt (4 * C) * (Real.exp (c / 8 * d) * Real.exp (-(c / 4) * d)) := by rw [hδ]; ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have hδ3 : δ ^ 2 ≤ 4 * C * Real.exp (-(c / 8) * d) := by
    rw [hδ2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : 0 ≤ c * d := by positivity
    linarith
  have hE0 : 0 ≤ Real.exp (-(c / 8) * d) := (Real.exp_pos _).le
  have hrest : 0 ≤ (2 * C + 4 * K / c + 72 * C / c) * Real.exp (-(c / 8) * d) := by positivity
  rw [← hF]
  calc fhs (cells u R J) P ≤ fhs (cells u R A) P + (Real.sqrt (fhs (cells u R A) P) + δ) ^ 2 := hmain
    _ = 2 * fhs (cells u R A) P + 2 * (Real.sqrt (fhs (cells u R A) P) * δ) + δ ^ 2 := by rw [add_sq, hsq]; ring
    _ ≤ _ := by linarith

end IsingParticleCounting
