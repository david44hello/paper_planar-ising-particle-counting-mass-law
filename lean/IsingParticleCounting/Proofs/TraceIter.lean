-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.TraceSub

@[expose] public section

/-!
# The density of the particles and the localized trace

Doubling the interval again and again reduces the density of momentum states to the localized trace on one interval.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology

/-- **Lemma 3.3** for one theory: the density below `a` is at most the lower limit in `L` of the upper limits in `R` of the localized
trace per unit length. The upper limits enter through their upper bounds. -/
def TraceLower {u : ℝ} (T : ScalingTheory u) : Prop :=
  ∀ a : ℝ, 0 < a → a ≤ 9 → ∀ ε > 0, ∀ᶠ L : ℕ in atTop, ∀ B : ℝ, (∀ᶠ R : ℕ in atTop, localTrace u R L a ≤ B) →
    T.density a * L ≤ B + ε * L

/-- The overlaps `d_k`. -/
noncomputable def overlap (K a0 : ℝ) (k : ℕ) : ℕ := ⌈K * (a0 + k)⌉₊

/-- The lengths `L_{k+1} = 2 L_k - d_k`. -/
noncomputable def lengths (K a0 : ℝ) (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => 2 * lengths K a0 L k - overlap K a0 k

theorem lengths_le (K a0 : ℝ) (L k : ℕ) : lengths K a0 L k ≤ 2 ^ k * L := by
  induction k with
  | zero => simp [lengths]
  | succ k ih =>
    calc lengths K a0 L (k + 1) ≤ 2 * lengths K a0 L k := Nat.sub_le _ _
      _ ≤ 2 * (2 ^ k * L) := Nat.mul_le_mul_left 2 ih
      _ = _ := by ring

theorem overlap_le {K a0 : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a0) (k : ℕ) : (overlap K a0 k : ℝ) ≤ K * (a0 + k) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem le_overlap (K a0 : ℝ) (k : ℕ) : K * (a0 + k) ≤ overlap K a0 k := Nat.le_ceil _

/-- The lengths grow like `2^k`. -/
theorem le_lengths {K a0 : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a0) {L : ℕ} (hL : K * (a0 + 1) + 2 ≤ L) (k : ℕ) :
    2 ^ k * ((L : ℝ) - (K * (a0 + 1) + 2)) + (K * (a0 + k + 1) + 2) ≤ lengths K a0 L k := by
  induction k with
  | zero => simp [lengths]
  | succ k ih =>
    have h1 := overlap_le hK ha k
    have h2 : 0 ≤ 2 ^ k * ((L : ℝ) - (K * (a0 + 1) + 2)) := mul_nonneg (by positivity) (by linarith)
    have h3 : (overlap K a0 k : ℝ) ≤ 2 * lengths K a0 L k := by nlinarith
    have h4 : ((lengths K a0 L (k + 1) : ℕ) : ℝ) = 2 * lengths K a0 L k - overlap K a0 k := by
      change ((2 * lengths K a0 L k - overlap K a0 k : ℕ) : ℝ) = _
      rw [Nat.cast_sub (by exact_mod_cast h3)]
      push_cast
      ring
    rw [h4, pow_succ]
    push_cast
    linarith

theorem overlap_lt_lengths {K a0 : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a0) {L : ℕ} (hL : K * (a0 + 1) + 2 ≤ L) (k : ℕ) :
    overlap K a0 k < lengths K a0 L k := by
  have h1 := overlap_le hK ha k
  have h2 : 0 ≤ 2 ^ k * ((L : ℝ) - (K * (a0 + 1) + 2)) := mul_nonneg (by positivity) (by linarith)
  have h3 := le_lengths hK ha hL k
  have : (overlap K a0 k : ℝ) < lengths K a0 L k := by nlinarith
  exact_mod_cast this

theorem aU_lengths_le {u : ℝ} (K a0 : ℝ) (L k : ℕ) : aU u (lengths K a0 L k) ≤ aU u L + k := by
  have h1 : (lengths K a0 L k : ℝ) ≤ 2 ^ k * L := by exact_mod_cast lengths_le K a0 L k
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : Real.log (2 + lengths K a0 L k) ≤ k * Real.log 2 + Real.log (2 + L) := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have h4 : (k : ℝ) * Real.log 2 ≤ k := by
    have := Real.log_two_lt_d9
    exact mul_le_of_le_one_right (Nat.cast_nonneg k) (by linarith)
  unfold aU
  linarith

/-- `a_u(L₀) ≤ 5 u^(-21/20)`. -/
theorem aU_L0_le {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) : aU u (L0 u) ≤ 5 * u ^ (-(21 / 20 : ℝ)) := by
  have hx : 1 ≤ u ^ (-(21 / 20 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have hy : 1 ≤ u ^ (-(6 / 5 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have h1 : (L0 u : ℝ) ≤ u ^ (-(6 / 5 : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : Real.log (2 + L0 u) ≤ Real.log 4 + 6 / 5 * Real.log u⁻¹ := by
    have h3 : 6 / 5 * Real.log u⁻¹ = Real.log (u ^ (-(6 / 5 : ℝ))) := by rw [Real.log_rpow hu, Real.log_inv]; ring
    rw [h3, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log u⁻¹ ≤ u ^ (-(21 / 20 : ℝ)) / (21 / 20) := by
    have := Real.log_le_rpow_div (x := u⁻¹) (by positivity) (show (0 : ℝ) < 21 / 20 by norm_num)
    rwa [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at this
  have h5 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h6 : 6 / 5 * Real.log u⁻¹ ≤ 6 / 5 * (u ^ (-(21 / 20 : ℝ)) / (21 / 20)) := mul_le_mul_of_nonneg_left h4 (by norm_num)
  unfold aU
  linarith

/-- **Proposition 3.4** from the uniform estimates on a row and Lemma 3.3. -/
theorem trace_of (hmix : MixingStatement) (T : ∀ u : PosField, ScalingTheory u) (hlow : ∀ u : PosField, (u : ℝ) ≤ 1 → TraceLower (T u)) :
    TraceStatement T := by
  obtain ⟨C, c, hC, hc, hrow⟩ := hmix
  obtain ⟨C₂, c₂, hC₂, hc₂, hsub⟩ := exists_subadditive hC hc
  set K := C₂ + 1 with hK
  have hK1 : 1 ≤ K := by linarith
  -- small fields: `L₀` is larger than the loss
  obtain ⟨u₁, hu₁, hsmall⟩ : ∃ u₁ > 0, ∀ u : ℝ, 0 < u → u ≤ u₁ → 6 * K + 3 ≤ u ^ (-(3 / 20 : ℝ)) := by
    refine ⟨(6 * K + 3) ^ (-(20 / 3 : ℝ)), by positivity, fun u hu hle => ?_⟩
    have h1 := Real.rpow_le_rpow_of_nonpos hu hle (show -(3 / 20 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul (by positivity), show -(20 / 3 : ℝ) * -(3 / 20) = 1 by norm_num, Real.rpow_one] at h1
  refine ⟨6 * K + 2, c₂, min 1 u₁, by positivity, hc₂, by positivity, fun u hu a ha ha9 B hB => ?_⟩
  have hu0 : 0 < (u : ℝ) := u.2
  have hu1 : (u : ℝ) ≤ 1 := hu.trans (min_le_left _ _)
  set x := (u : ℝ) ^ (-(21 / 20 : ℝ)) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu0 hu1 (by norm_num)
  set a0 := aU u (L0 u) with ha0
  have ha1 : 1 ≤ a0 := aU_one_le hu0 hu1 (by positivity)
  have hxa : x ≤ a0 := by
    have : 0 ≤ Real.log (2 + (L0 u : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (L0 u) : (0 : ℝ) ≤ L0 u)])
    rw [ha0]; unfold aU; linarith
  have ha5 : a0 ≤ 5 * x := aU_L0_le hu0 hu1
  have hL0 : (6 * K + 3) * x ≤ L0 u := by
    have h1 := hsmall u hu0 (hu.trans (min_le_right _ _))
    calc (6 * K + 3) * x ≤ (u : ℝ) ^ (-(3 / 20 : ℝ)) * x := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (u : ℝ) ^ (-(6 / 5 : ℝ)) := by rw [hx, ← Real.rpow_add hu0]; norm_num
      _ ≤ _ := Nat.le_ceil _
  have hloss : K * (a0 + 1) + 2 ≤ (6 * K + 2) * x := by nlinarith
  have hLx : 0 < (L0 u : ℝ) - (6 * K + 2) * x := by nlinarith
  have hLoss : K * (a0 + 1) + 2 ≤ L0 u := by linarith
  refine ⟨hLx, ?_⟩
  set e := C₂ * Real.exp (-c₂ * x) with he
  have he0 : 0 ≤ e := by positivity
  -- iteration
  have hiter : ∀ k : ℕ, ∀ᶠ R : ℕ in atTop, localTrace u R (lengths K a0 (L0 u) k) a ≤ 2 ^ k * (B + e) - e := by
    intro k
    induction k with
    | zero => simpa [lengths] using hB
    | succ k ih =>
      filter_upwards [ih, hrow u hu0 hu1, eventually_ge_atTop 1] with R h1 h2 h3
      have h4 : C₂ * aU u (lengths K a0 (L0 u) k) ≤ overlap K a0 k := by
        have h5 := aU_lengths_le (u := u) K a0 (L0 u) k
        have h6 := le_overlap K a0 k
        have h7 : 0 ≤ a0 + (k : ℝ) := by positivity
        have h8 := mul_le_mul_of_nonneg_left h5 hC₂.le
        nlinarith
      have h9 := hsub u R hu0 hu1 h3 h2 a ha ha9 _ _ h4 (overlap_lt_lengths (by linarith) (by linarith) hLoss k)
      have h10 : C₂ * Real.exp (-c₂ * overlap K a0 k) ≤ e := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
        have h11 : x ≤ overlap K a0 k := by
          have h12 := le_overlap K a0 k
          have h13 : a0 ≤ K * (a0 + k) := by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
          linarith
        nlinarith
      calc localTrace u R (lengths K a0 (L0 u) (k + 1)) a ≤ 2 * localTrace u R (lengths K a0 (L0 u) k) a + C₂ * Real.exp (-c₂ * overlap K a0 k) := h9
        _ ≤ 2 * (2 ^ k * (B + e) - e) + e := by linarith
        _ = _ := by rw [pow_succ]; ring
  have hB0 : 0 ≤ B := by
    obtain ⟨R, hR⟩ := hB.exists
    exact (localTrace_nonneg _ _).trans hR
  have hlen : ∀ k : ℕ, 2 ^ k * ((L0 u : ℝ) - (6 * K + 2) * x) ≤ lengths K a0 (L0 u) k := fun k => by
    have h1 := le_lengths (by linarith : (0 : ℝ) ≤ K) (by linarith : 0 ≤ a0) hLoss k
    have h2 : (2 : ℝ) ^ k * ((L0 u : ℝ) - (6 * K + 2) * x) ≤ 2 ^ k * ((L0 u : ℝ) - (K * (a0 + 1) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 0 ≤ K * (a0 + k + 1) + 2 := by positivity
    linarith
  have hlenT : Tendsto (fun k => lengths K a0 (L0 u) k) atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono hlen ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hLx)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := (hlenT.eventually (hlow u hu1 a ha ha9 ε hε)).exists
  have h1 := hk (2 ^ k * (B + e)) ((hiter k).mono fun R hR => hR.trans (by linarith))
  have h2 := hlen k
  have h3 : 0 < (2 : ℝ) ^ k * ((L0 u : ℝ) - (6 * K + 2) * x) := by positivity
  have h4 : 0 < (lengths K a0 (L0 u) k : ℝ) := h3.trans_le h2
  have h5 : (T u).density a ≤ 2 ^ k * (B + e) / lengths K a0 (L0 u) k + ε := by
    rw [div_add' _ _ _ h4.ne', le_div_iff₀ h4]
    exact h1
  refine h5.trans (add_le_add_left ?_ ε)
  calc 2 ^ k * (B + e) / lengths K a0 (L0 u) k ≤ 2 ^ k * (B + e) / (2 ^ k * ((L0 u : ℝ) - (6 * K + 2) * x)) :=
        div_le_div_of_nonneg_left (by positivity) h3 h2
    _ = (B + e) / ((L0 u : ℝ) - (6 * K + 2) * x) := by rw [mul_div_mul_left _ _ (by positivity)]
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ hLx.le
        have : e ≤ (6 * K + 2) * Real.exp (-c₂ * x) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        linarith

end IsingParticleCounting
