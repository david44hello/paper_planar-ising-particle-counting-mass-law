-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Hat functions of a grid

On `[0, (N + 1) h]` the hat functions `gridHat h N i`, `i = 0, …, N`, belong to the nodes `(i + 1/2) h` and are constant on the half
cells at the two ends. They are a partition of unity, each has the integral `h`, and off the grid the derivative of an interpolation is
the difference quotient of its cell.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The ramp from `0` to `1` on `[0, 1]`. -/
noncomputable def ramp (s : ℝ) : ℝ := max 0 (min 1 s)

theorem ramp_nonneg (s : ℝ) : 0 ≤ ramp s := le_max_left _ _
theorem ramp_le_one (s : ℝ) : ramp s ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem ramp_mono : Monotone ramp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
theorem ramp_of_nonpos {s : ℝ} (h : s ≤ 0) : ramp s = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem ramp_of_one_le {s : ℝ} (h : 1 ≤ s) : ramp s = 1 := by rw [ramp, min_eq_left h, max_eq_right zero_le_one]
theorem ramp_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ramp s = s := by rw [ramp, min_eq_right h1, max_eq_right h0]
theorem ramp_lipschitz : LipschitzWith 1 ramp := (LipschitzWith.id.const_min 1).const_max 0

theorem integral_ramp {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) : ∫ s in a..b, ramp s = b - 1 / 2 := by
  have hi : ∀ c d : ℝ, IntervalIntegrable ramp volume c d := fun c d => ramp_lipschitz.continuous.intervalIntegrable c d
  have h1 : ∫ s in a..0, ramp s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ramp_of_nonpos (by rw [uIcc_of_le ha] at hs; exact hs.2)]
    simp
  have h2 : ∫ s in (0:ℝ)..1, ramp s = 1 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s => s) fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs; exact ramp_of_mem hs.1 hs.2]
    rw [integral_id]; norm_num
  have h3 : ∫ s in (1:ℝ)..b, ramp s = b - 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1) fun s hs => ramp_of_one_le (by rw [uIcc_of_le hb] at hs; exact hs.1)]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 1) (hi 1 b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 1), h1, h2, h3]
  ring

/-- The ramps on the cells of the grid: `1` for `k = 0`, the ramp from `(k - 1/2) h` to `(k + 1/2) h` for `1 ≤ k ≤ N`, then `0`. -/
noncomputable def gridRamp (h : ℝ) (N k : ℕ) (x : ℝ) : ℝ := if k = 0 then 1 else if k ≤ N then ramp (x / h + (1 / 2 - k)) else 0

/-- The slope of the ramp. -/
noncomputable def gridSlope (h : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  if k ≠ 0 ∧ k ≤ N ∧ ((k : ℝ) - 1 / 2) * h < x ∧ x < ((k : ℝ) + 1 / 2) * h then 1 / h else 0

/-- The hat functions. -/
noncomputable def gridHat (h : ℝ) (N i : ℕ) (x : ℝ) : ℝ := gridRamp h N i x - gridRamp h N (i + 1) x

section
variable {h : ℝ} (N : ℕ)

theorem gridRamp_zero (x : ℝ) : gridRamp h N 0 x = 1 := by simp [gridRamp]
theorem gridRamp_of_gt {k : ℕ} (hk : N < k) (x : ℝ) : gridRamp h N k x = 0 := by
  have h1 : k ≠ 0 := by omega
  have h2 : ¬ k ≤ N := by omega
  simp [gridRamp, h1, h2]
theorem gridRamp_of_mem {k : ℕ} (h1 : k ≠ 0) (h2 : k ≤ N) (x : ℝ) : gridRamp h N k x = ramp (x / h + (1 / 2 - k)) := by
  simp [gridRamp, h1, h2]

theorem gridRamp_nonneg (k : ℕ) (x : ℝ) : 0 ≤ gridRamp h N k x := by
  unfold gridRamp
  split_ifs
  · exact zero_le_one
  · exact ramp_nonneg _
  · exact le_rfl

theorem gridRamp_le_one (k : ℕ) (x : ℝ) : gridRamp h N k x ≤ 1 := by
  unfold gridRamp
  split_ifs
  · exact le_rfl
  · exact ramp_le_one _
  · exact zero_le_one

theorem gridRamp_anti (k : ℕ) (x : ℝ) : gridRamp h N (k + 1) x ≤ gridRamp h N k x := by
  by_cases h1 : k = 0
  · rw [h1, gridRamp_zero]; exact gridRamp_le_one N _ x
  · by_cases h2 : k + 1 ≤ N
    · rw [gridRamp_of_mem N (by omega) h2, gridRamp_of_mem N h1 (by omega)]
      refine ramp_mono ?_
      push_cast
      linarith
    · rw [gridRamp_of_gt N (by omega)]; exact gridRamp_nonneg N _ x

theorem gridHat_nonneg (i : ℕ) (x : ℝ) : 0 ≤ gridHat h N i x := sub_nonneg.mpr (gridRamp_anti N i x)

theorem gridHat_le_one (i : ℕ) (x : ℝ) : gridHat h N i x ≤ 1 := by
  have h1 := gridRamp_le_one (h := h) N i x
  have h2 := gridRamp_nonneg (h := h) N (i + 1) x
  unfold gridHat
  linarith

/-- Partition of unity. -/
theorem sum_gridHat (x : ℝ) : ∑ i ∈ Finset.range (N + 1), gridHat h N i x = 1 := by
  simp only [gridHat]
  rw [Finset.sum_range_sub' (fun i => gridRamp h N i x), gridRamp_zero, gridRamp_of_gt N (Nat.lt_succ_self N), sub_zero]

theorem gridRamp_lipschitz (k : ℕ) : ∃ K, LipschitzWith K (gridRamp h N k) := by
  by_cases h1 : k = 0
  · subst h1
    exact ⟨0, by simpa only [funext (gridRamp_zero (h := h) N)] using LipschitzWith.const 1⟩
  · by_cases h2 : k ≤ N
    · have h3 : LipschitzWith ‖h⁻¹‖₊ fun x : ℝ => x / h + (1 / 2 - k) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul]
        refine le_of_eq (congrArg _ ?_)
        ring
      have h4 : gridRamp h N k = ramp ∘ fun x : ℝ => x / h + (1 / 2 - k) := funext (gridRamp_of_mem (h := h) N h1 h2)
      exact ⟨_, h4 ▸ ramp_lipschitz.comp h3⟩
    · exact ⟨0, by simpa only [funext (gridRamp_of_gt (h := h) N (not_le.mp h2))] using LipschitzWith.const 0⟩

theorem gridHat_lipschitz (i : ℕ) : ∃ K, LipschitzWith K (gridHat h N i) := by
  obtain ⟨K, hK⟩ := gridRamp_lipschitz (h := h) N i
  obtain ⟨K', hK'⟩ := gridRamp_lipschitz (h := h) N (i + 1)
  exact ⟨_, hK.sub hK'⟩

theorem gridHat_continuous (i : ℕ) : Continuous (gridHat h N i) := (gridHat_lipschitz N i).choose_spec.continuous

/-- The values at the nodes. -/
theorem gridHat_node (hh : 0 < h) {i m : ℕ} (hm : m ≤ N) : gridHat h N i (((m : ℝ) + 1 / 2) * h) = if i = m then 1 else 0 := by
  have h1 : ∀ k : ℕ, gridRamp h N k (((m : ℝ) + 1 / 2) * h) = if k ≤ m then 1 else 0 := by
    intro k
    by_cases h2 : k = 0
    · simp [h2, gridRamp_zero]
    · by_cases h3 : k ≤ N
      · rw [gridRamp_of_mem N h2 h3, mul_div_assoc, div_self hh.ne', mul_one]
        by_cases h4 : k ≤ m
        · have h5 : (k : ℝ) ≤ m := by exact_mod_cast h4
          rw [ramp_of_one_le (by linarith)]; simp [h4]
        · have h5 : (m : ℝ) + 1 ≤ k := by exact_mod_cast not_le.mp h4
          rw [ramp_of_nonpos (by linarith)]; simp [h4]
      · have h4 : ¬ k ≤ m := by omega
        rw [gridRamp_of_gt N (not_le.mp h3)]; simp [h4]
  rw [gridHat, h1, h1]
  by_cases h2 : i = m
  · subst h2; simp
  · by_cases h3 : i ≤ m
    · have h4 : i + 1 ≤ m := by omega
      simp [h2, h3, h4]
    · have h4 : ¬ i + 1 ≤ m := by omega
      simp [h2, h3, h4]

/-- Near the support of a hat function. -/
theorem gridHat_support (hh : 0 < h) {i : ℕ} (hi : i ≤ N) {x : ℝ} (hx : x ∈ Icc 0 (((N : ℝ) + 1) * h)) (hne : gridHat h N i x ≠ 0) :
    |x - ((i : ℝ) + 1 / 2) * h| ≤ h := by
  have hxh : x / h * h = x := div_mul_cancel₀ x hh.ne'
  have hu : x / h ≤ i + 3 / 2 := by
    by_contra hcon
    push Not at hcon
    by_cases h1 : i + 1 ≤ N
    · have h2 : gridRamp h N (i + 1) x = 1 := by
        rw [gridRamp_of_mem N (by omega) h1]
        refine ramp_of_one_le ?_
        push_cast
        linarith
      have h3 := gridRamp_le_one (h := h) N i x
      have h4 := gridHat_nonneg (h := h) N i x
      exact hne (le_antisymm (by unfold gridHat; linarith) h4)
    · have h2 : i = N := by omega
      have h3 : x / h ≤ N + 1 := by rw [div_le_iff₀ hh]; exact hx.2
      rw [h2] at hcon
      linarith
  have hl : (i : ℝ) - 1 / 2 ≤ x / h := by
    by_contra hcon
    push Not at hcon
    by_cases h1 : i = 0
    · have h3 : 0 ≤ x / h := div_nonneg hx.1 hh.le
      rw [h1] at hcon
      push_cast at hcon
      linarith
    · have h2 : gridRamp h N i x = 0 := by
        rw [gridRamp_of_mem N h1 hi]
        exact ramp_of_nonpos (by linarith)
      have h3 := gridRamp_nonneg (h := h) N (i + 1) x
      have h4 := gridHat_nonneg (h := h) N i x
      exact hne (le_antisymm (by unfold gridHat; linarith) h4)
  have h5 := mul_le_mul_of_nonneg_right hu hh.le
  have h6 := mul_le_mul_of_nonneg_right hl hh.le
  rw [hxh] at h5 h6
  rw [abs_le]
  constructor <;> linarith

/-- The hat functions at a point: at most two neighbours do not vanish. -/
theorem gridHat_local (x : ℝ) : ∃ m ≤ N, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (m = N → s = 0) ∧
    ∀ i, gridHat h N i x = (if i = m then 1 - s else 0) + (if i = m + 1 then s else 0) := by
  classical
  set m := Nat.findGreatest (fun k => gridRamp h N k x = 1) N with hm
  have h1 : gridRamp h N m x = 1 := Nat.findGreatest_spec (P := fun k => gridRamp h N k x = 1) (Nat.zero_le N) (gridRamp_zero N x)
  have hmN : m ≤ N := Nat.findGreatest_le N
  have h2 : ∀ k ≤ m, gridRamp h N k x = 1 := by
    intro k hk
    refine le_antisymm (gridRamp_le_one N k x) ?_
    rw [← h1]
    exact antitone_nat_of_succ_le (f := fun k => gridRamp h N k x) (fun k => gridRamp_anti N k x) hk
  have h3 : ∀ k, m + 2 ≤ k → gridRamp h N k x = 0 := by
    intro k hk
    refine le_antisymm ?_ (gridRamp_nonneg N k x)
    refine (antitone_nat_of_succ_le (f := fun k => gridRamp h N k x) (fun k => gridRamp_anti N k x) hk).trans ?_
    by_cases h4 : m + 2 ≤ N
    · have h5 : gridRamp h N (m + 1) x ≠ 1 := Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (by omega)
      simp only
      rw [gridRamp_of_mem N (by omega) h4]
      rw [gridRamp_of_mem N (by omega) (by omega)] at h5
      have h6 : x / h + (1 / 2 - ((m + 1 : ℕ) : ℝ)) < 1 := by
        by_contra hcon
        exact h5 (ramp_of_one_le (not_lt.mp hcon))
      refine le_of_eq (ramp_of_nonpos ?_)
      push_cast at h6 ⊢
      linarith
    · simp only
      rw [gridRamp_of_gt N (by omega)]
  refine ⟨m, hmN, gridRamp h N (m + 1) x, gridRamp_nonneg N _ x, gridRamp_le_one N _ x, fun h4 => gridRamp_of_gt N (by omega) x,
    fun i => ?_⟩
  unfold gridHat
  rcases lt_trichotomy i m with h4 | h4 | h4
  · have e1 : i ≠ m := by omega
    have e2 : i ≠ m + 1 := by omega
    rw [h2 i h4.le, h2 (i + 1) h4]; simp [e1, e2]
  · have e2 : i ≠ m + 1 := by omega
    rw [h4, h1]; simp
  · have e1 : i ≠ m := by omega
    by_cases h5 : i = m + 1
    · rw [h5, h3 (m + 1 + 1) le_rfl]; simp
    · rw [h3 i (by omega), h3 (i + 1) (by omega)]; simp [e1, h5]

/-- **The square of an interpolation from below.** -/
theorem norm_sq_interp_ge (x : ℝ) (a : ℕ → ℂ) :
    ∑ i ∈ Finset.range (N + 1), gridHat h N i x * ‖a i‖ ^ 2 - ∑ i ∈ Finset.range N, gridHat h N i x * ‖a (i + 1) - a i‖ ^ 2 ≤
      ‖∑ i ∈ Finset.range (N + 1), (gridHat h N i x : ℂ) * a i‖ ^ 2 := by
  obtain ⟨m, hm, s, hs0, hs1, hsN, hloc⟩ := gridHat_local (h := h) N x
  have h1 : ∑ i ∈ Finset.range (N + 1), gridHat h N i x * ‖a i‖ ^ 2 = (1 - s) * ‖a m‖ ^ 2 + s * ‖a (m + 1)‖ ^ 2 := by
    simp only [hloc, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    rcases hm.eq_or_lt with h2 | h2
    · rw [hsN h2]; simp [h2]
    · have e1 : m < N + 1 := by omega
      have e2 : m + 1 < N + 1 := by omega
      simp [e1, e2]
  have h2 : ∑ i ∈ Finset.range (N + 1), (gridHat h N i x : ℂ) * a i = ((1 - s : ℝ) : ℂ) * a m + ((s : ℝ) : ℂ) * a (m + 1) := by
    have h3 : ∀ i, ((gridHat h N i x : ℝ) : ℂ) = (if i = m then ((1 - s : ℝ) : ℂ) else 0) + (if i = m + 1 then ((s : ℝ) : ℂ) else 0) := by
      intro i
      rw [hloc]
      push_cast
      split_ifs <;> simp
    simp only [h3, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    rcases hm.eq_or_lt with h2 | h2
    · rw [hsN h2]; simp [h2]
    · have e1 : m < N + 1 := by omega
      have e2 : m + 1 < N + 1 := by omega
      simp [e1, e2]
  have h3 : (1 - s) * s * ‖a (m + 1) - a m‖ ^ 2 ≤ ∑ i ∈ Finset.range N, gridHat h N i x * ‖a (i + 1) - a i‖ ^ 2 := by
    rcases hm.eq_or_lt with h4 | h4
    · rw [hsN h4]
      have : 0 ≤ ∑ i ∈ Finset.range N, gridHat h N i x * ‖a (i + 1) - a i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (gridHat_nonneg N i x) (sq_nonneg _)
      simpa using this
    · have h5 := Finset.single_le_sum (f := fun i => gridHat h N i x * ‖a (i + 1) - a i‖ ^ 2)
        (fun i _ => mul_nonneg (gridHat_nonneg N i x) (sq_nonneg _)) (Finset.mem_range.mpr h4)
      refine le_trans ?_ h5
      have h6 : gridHat h N m x = 1 - s := by rw [hloc]; simp
      simp only [h6]
      have h7 : (1 - s) * s ≤ 1 - s := mul_le_of_le_one_right (by linarith) hs1
      exact mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
  have h4 : ‖((1 - s : ℝ) : ℂ) * a m + ((s : ℝ) : ℂ) * a (m + 1)‖ ^ 2 =
      (1 - s) * ‖a m‖ ^ 2 + s * ‖a (m + 1)‖ ^ 2 - (1 - s) * s * ‖a (m + 1) - a m‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, h2, h4]
  linarith

end

end IsingParticleCounting
