-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.StripHats
public import IsingParticleCounting.Proofs.StripResolvent

@[expose] public section

/-!
# Interpolation of an amplitude of two walls

The amplitude `w i j`, `0 ≤ i, j ≤ N`, is interpolated with products of hat functions on the square `[0, (N + 1) h]²`. The Dirichlet
integral of the interpolation is at most the sum of the squares of the differences, its square integral is at least
`h² (∑ ‖w‖² - ∑ ‖Δ w‖²)`, and the potential energy is that of the grid up to `2 h`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

section OneDim
variable {h : ℝ} (N : ℕ)

theorem integral_gridRamp (hh : 0 < h) {k : ℕ} (hk : k ≤ N + 1) :
    ∫ x in (0:ℝ)..((N : ℝ) + 1) * h, gridRamp h N k x = ((N : ℝ) + 1 - k) * h := by
  by_cases h1 : k = 0
  · subst h1
    simp [gridRamp_zero]
  · by_cases h2 : k ≤ N
    · simp only [gridRamp_of_mem N h1 h2]
      have h3 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h1
      have h4 : (k : ℝ) ≤ N := by exact_mod_cast h2
      rw [intervalIntegral.integral_comp_div_add _ hh.ne', mul_div_assoc, div_self hh.ne', mul_one, zero_div,
        integral_ramp (by linarith) (by linarith), smul_eq_mul]
      ring
    · have h3 : k = N + 1 := by omega
      subst h3
      simp [gridRamp_of_gt N (Nat.lt_succ_self N)]

theorem integral_gridHat (hh : 0 < h) {i : ℕ} (hi : i ≤ N) : ∫ x in Icc (0:ℝ) (((N : ℝ) + 1) * h), gridHat h N i x = h := by
  have hL : 0 ≤ ((N : ℝ) + 1) * h := by positivity
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
  unfold gridHat
  rw [intervalIntegral.integral_sub ((gridRamp_lipschitz N i).choose_spec.continuous.intervalIntegrable _ _)
    ((gridRamp_lipschitz N (i + 1)).choose_spec.continuous.intervalIntegrable _ _), integral_gridRamp N hh (by omega),
    integral_gridRamp N hh (by omega)]
  push_cast
  ring

theorem integrableOn_gridHat (i : ℕ) (L : ℝ) : IntegrableOn (gridHat h N i) (Icc 0 L) :=
  (gridHat_continuous N i).continuousOn.integrableOn_compact isCompact_Icc

theorem gridSlope_eq_indicator (k : ℕ) (h1 : k ≠ 0) (h2 : k ≤ N) :
    gridSlope h N k = (Ioo (((k : ℝ) - 1 / 2) * h) (((k : ℝ) + 1 / 2) * h)).indicator fun _ => 1 / h := by
  funext x
  simp only [gridSlope, h1, h2, ne_eq, not_false_eq_true, true_and, indicator_apply, mem_Ioo]

theorem gridSlope_nonneg (hh : 0 < h) (k : ℕ) (x : ℝ) : 0 ≤ gridSlope h N k x := by
  unfold gridSlope
  split_ifs <;> positivity

theorem integrableOn_gridSlope {k : ℕ} (hk : k < N) (L : ℝ) : IntegrableOn (gridSlope h N (k + 1)) (Icc 0 L) := by
  rw [gridSlope_eq_indicator N (k + 1) (by omega) hk]
  exact ((integrable_const (1 / h)).indicator measurableSet_Ioo : Integrable _ (volume.restrict (Icc 0 L)))

theorem integral_gridSlope_le (hh : 0 < h) {k : ℕ} (hk : k < N) (L : ℝ) : ∫ x in Icc (0:ℝ) L, gridSlope h N (k + 1) x ≤ 1 := by
  rw [gridSlope_eq_indicator N (k + 1) (by omega) hk]
  have hi : Integrable ((Ioo ((((k + 1 : ℕ) : ℝ) - 1 / 2) * h) ((((k + 1 : ℕ) : ℝ) + 1 / 2) * h)).indicator fun _ => 1 / h) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioo
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => by positivity) x)).trans ?_
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real, Real.volume_Ioo, smul_eq_mul,
    ENNReal.toReal_ofReal (by nlinarith)]
  refine le_of_eq ?_
  field_simp
  ring

/-- The derivative of a ramp off the grid. -/
theorem hasDerivAt_gridRamp (hh : 0 < h) {x : ℝ} (hx : ∀ m : ℕ, x ≠ ((m : ℝ) + 1 / 2) * h) (k : ℕ) :
    HasDerivAt (gridRamp h N k) (gridSlope h N k x) x := by
  by_cases h1 : k = 0
  · have h2 : gridSlope h N k x = 0 := by simp [gridSlope, h1]
    rw [h2, h1, funext (gridRamp_zero (h := h) N)]
    exact hasDerivAt_const x 1
  · by_cases h2 : k ≤ N
    · have hf : gridRamp h N k = fun y => ramp (y / h + (1 / 2 - k)) := funext (gridRamp_of_mem N h1 h2)
      have ha : x ≠ ((k : ℝ) - 1 / 2) * h := by
        have h3 := hx (k - 1)
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h3
        convert h3 using 2
        ring
      have hb := hx k
      have hcont : Tendsto (fun y : ℝ => y / h + (1 / 2 - k)) (𝓝 x) (𝓝 (x / h + (1 / 2 - k))) :=
        (Continuous.tendsto (by fun_prop) x)
      have hiff : ∀ c : ℝ, x / h + (1 / 2 - k) < c ↔ x < (c + (k - 1 / 2)) * h := fun c => by
        rw [← div_lt_iff₀ hh]; constructor <;> intro <;> linarith
      have hiff' : ∀ c : ℝ, c < x / h + (1 / 2 - k) ↔ (c + (k - 1 / 2)) * h < x := fun c => by
        rw [← lt_div_iff₀ hh]; constructor <;> intro <;> linarith
      rcases lt_or_gt_of_ne ha with h3 | h3
      · have h4 : gridSlope h N k x = 0 := by
          simp only [gridSlope]; exact ite_eq_right fun h5 => absurd h5.2.2.1 (not_lt.mpr h3.le)
        rw [h4, hf]
        refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
        have h5 : x / h + (1 / 2 - k) < 0 := (hiff 0).mpr (by rwa [zero_add])
        filter_upwards [hcont.eventually (gt_mem_nhds h5)] with y hy using ramp_of_nonpos hy.le
      · rcases lt_or_gt_of_ne hb with h6 | h6
        · have h4 : gridSlope h N k x = 1 / h := by simp only [gridSlope]; exact ite_eq_left ⟨h1, h2, h3, h6⟩
          rw [h4, hf]
          have h7 : HasDerivAt (fun y : ℝ => y / h + (1 / 2 - k)) (1 / h) x := ((hasDerivAt_id x).div_const h).add_const _
          refine h7.congr_of_eventuallyEq ?_
          have h5 : 0 < x / h + (1 / 2 - k) := (hiff' 0).mpr (by rwa [zero_add])
          have h8 : x / h + (1 / 2 - k) < 1 := (hiff 1).mpr (by linarith)
          filter_upwards [hcont.eventually (lt_mem_nhds h5), hcont.eventually (gt_mem_nhds h8)] with y hy hy' using ramp_of_mem hy.le hy'.le
        · have h4 : gridSlope h N k x = 0 := by
            simp only [gridSlope]; exact ite_eq_right fun h5 => absurd h5.2.2.2 (not_lt.mpr h6.le)
          rw [h4, hf]
          refine (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_
          have h5 : 1 < x / h + (1 / 2 - k) := (hiff' 1).mpr (by linarith)
          filter_upwards [hcont.eventually (lt_mem_nhds h5)] with y hy using ramp_of_one_le hy.le
    · have h3 : gridSlope h N k x = 0 := by simp [gridSlope, h2]
      rw [h3, funext (gridRamp_of_gt (h := h) N (not_le.mp h2))]
      exact hasDerivAt_const x 0

theorem hasDerivAt_gridHat (hh : 0 < h) {x : ℝ} (hx : ∀ m : ℕ, x ≠ ((m : ℝ) + 1 / 2) * h) (i : ℕ) :
    HasDerivAt (gridHat h N i) (gridSlope h N i x - gridSlope h N (i + 1) x) x :=
  (hasDerivAt_gridRamp N hh hx i).sub (hasDerivAt_gridRamp N hh hx (i + 1))

/-- Summation by parts. -/
theorem sum_slope_mul (x : ℝ) (b : ℕ → ℂ) :
    ∑ i ∈ Finset.range (N + 1), ((gridSlope h N i x - gridSlope h N (i + 1) x : ℝ) : ℂ) * b i =
      ∑ k ∈ Finset.range N, ((gridSlope h N (k + 1) x : ℝ) : ℂ) * (b (k + 1) - b k) := by
  have h0 : gridSlope h N 0 x = 0 := by simp [gridSlope]
  have h1 : gridSlope h N (N + 1) x = 0 := by simp [gridSlope]
  have h2 : ∑ i ∈ Finset.range (N + 1), ((gridSlope h N i x : ℝ) : ℂ) * b i =
      ∑ k ∈ Finset.range N, ((gridSlope h N (k + 1) x : ℝ) : ℂ) * b (k + 1) := by
    rw [Finset.sum_range_succ', h0]; simp
  have h3 : ∑ i ∈ Finset.range (N + 1), ((gridSlope h N (i + 1) x : ℝ) : ℂ) * b i =
      ∑ k ∈ Finset.range N, ((gridSlope h N (k + 1) x : ℝ) : ℂ) * b k := by
    rw [Finset.sum_range_succ, h1]; simp
  simp only [Complex.ofReal_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, h2, h3]

/-- The cells are disjoint. -/
theorem sum_gridSlope_le (hh : 0 < h) (x : ℝ) : ∑ k ∈ Finset.range N, h * gridSlope h N (k + 1) x ≤ 1 := by
  by_cases h1 : ∃ k ∈ Finset.range N, gridSlope h N (k + 1) x ≠ 0
  · obtain ⟨k, hk, hne⟩ := h1
    have hmem : ∀ l : ℕ, gridSlope h N l x ≠ 0 → ((l : ℝ) - 1 / 2) * h < x ∧ x < ((l : ℝ) + 1 / 2) * h := by
      intro l hl
      by_contra hcon
      exact hl (by simp only [gridSlope]; exact ite_eq_right fun h2 => hcon h2.2.2)
    rw [Finset.sum_eq_single k]
    · have h2 : gridSlope h N (k + 1) x ≤ 1 / h := by
        unfold gridSlope
        split_ifs
        · exact le_rfl
        · positivity
      calc h * gridSlope h N (k + 1) x ≤ h * (1 / h) := mul_le_mul_of_nonneg_left h2 hh.le
        _ = 1 := by field_simp
    · intro l _ hlk
      by_contra hcon
      have h3 := hmem (l + 1) (fun h4 => hcon (by rw [h4, mul_zero]))
      have h4 := hmem (k + 1) hne
      push_cast at h3 h4
      rcases Nat.lt_or_gt_of_ne hlk with h5 | h5
      · have h6 : (l : ℝ) + 1 ≤ k := by exact_mod_cast h5
        nlinarith [mul_le_mul_of_nonneg_right h6 hh.le]
      · have h6 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h5
        nlinarith [mul_le_mul_of_nonneg_right h6 hh.le]
    · intro h2; exact absurd hk h2
  · push Not at h1
    rw [Finset.sum_eq_zero fun k hk => by rw [h1 k hk, mul_zero]]
    exact zero_le_one

/-- The square of the derivative of an interpolation. -/
theorem norm_sq_slope_le (hh : 0 < h) (x : ℝ) (b : ℕ → ℂ) :
    ‖∑ i ∈ Finset.range (N + 1), ((gridSlope h N i x - gridSlope h N (i + 1) x : ℝ) : ℂ) * b i‖ ^ 2 ≤
      ∑ k ∈ Finset.range N, gridSlope h N (k + 1) x * (‖b (k + 1) - b k‖ ^ 2 / h) := by
  rw [sum_slope_mul]
  have h1 := norm_sq_weighted_le (Finset.range N) (p := fun k => h * gridSlope h N (k + 1) x)
    (fun k _ => mul_nonneg hh.le (gridSlope_nonneg N hh _ x)) (sum_gridSlope_le N hh x) fun k => (b (k + 1) - b k) / h
  have h2 : ∑ k ∈ Finset.range N, ((gridSlope h N (k + 1) x : ℝ) : ℂ) * (b (k + 1) - b k) =
      ∑ k ∈ Finset.range N, ((h * gridSlope h N (k + 1) x : ℝ) : ℂ) * ((b (k + 1) - b k) / h) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    push_cast
    field_simp
  rw [h2]
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
  field_simp

/-! ### The same statements for families indexed by `Fin` -/

theorem sum_gridHat_fin (x : ℝ) : ∑ i : Fin (N + 1), gridHat h N i x = 1 := by
  rw [← Finset.sum_range fun i => gridHat h N i x, sum_gridHat]

theorem norm_sq_interp_ge_fin (x : ℝ) (a : Fin (N + 1) → ℂ) :
    ∑ i : Fin (N + 1), gridHat h N i x * ‖a i‖ ^ 2 - ∑ k : Fin N, gridHat h N k x * ‖a k.succ - a k.castSucc‖ ^ 2 ≤
      ‖∑ i : Fin (N + 1), (gridHat h N i x : ℂ) * a i‖ ^ 2 := by
  have h1 := norm_sq_interp_ge (h := h) N x fun i => if hi : i < N + 1 then a ⟨i, hi⟩ else 0
  rw [Finset.sum_range, Finset.sum_range, Finset.sum_range] at h1
  have e1 : ∀ i : Fin (N + 1), (if hi : (i : ℕ) < N + 1 then a ⟨i, hi⟩ else 0) = a i := fun i => dite_eq_left i.2
  have e2 : ∀ k : Fin N, (if hi : (k : ℕ) + 1 < N + 1 then a ⟨(k : ℕ) + 1, hi⟩ else 0) = a k.succ := fun k => by
    rw [dite_eq_left (by omega)]; rfl
  have e3 : ∀ k : Fin N, (if hi : (k : ℕ) < N + 1 then a ⟨(k : ℕ), hi⟩ else 0) = a k.castSucc := fun k => by
    rw [dite_eq_left (by omega)]; rfl
  simpa only [e1, e2, e3] using h1

theorem norm_sq_slope_le_fin (hh : 0 < h) (x : ℝ) (b : Fin (N + 1) → ℂ) :
    ‖∑ i : Fin (N + 1), ((gridSlope h N i x - gridSlope h N (i + 1) x : ℝ) : ℂ) * b i‖ ^ 2 ≤
      ∑ k : Fin N, gridSlope h N (k + 1) x * (‖b k.succ - b k.castSucc‖ ^ 2 / h) := by
  have h1 := norm_sq_slope_le N hh x fun i => if hi : i < N + 1 then b ⟨i, hi⟩ else 0
  rw [Finset.sum_range, Finset.sum_range] at h1
  have e1 : ∀ i : Fin (N + 1), (if hi : (i : ℕ) < N + 1 then b ⟨i, hi⟩ else 0) = b i := fun i => dite_eq_left i.2
  have e2 : ∀ k : Fin N, (if hi : (k : ℕ) + 1 < N + 1 then b ⟨(k : ℕ) + 1, hi⟩ else 0) = b k.succ := fun k => by
    rw [dite_eq_left (by omega)]; rfl
  have e3 : ∀ k : Fin N, (if hi : (k : ℕ) < N + 1 then b ⟨(k : ℕ), hi⟩ else 0) = b k.castSucc := fun k => by
    rw [dite_eq_left (by omega)]; rfl
  simpa only [e1, e2, e3] using h1

end OneDim

end IsingParticleCounting
