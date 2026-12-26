-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Rows
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# Inequalities between real numbers for the mixing estimates

`s³ e^{-cus}` is small for `s ≥ A u^(-21/20)`, and `p² d e^{-d/6}` is small for `d ≥ C a_u(p)`.
-/

open Filter Topology

namespace IsingParticleCounting

/-- `C s³ e^{-cus} ≤ 1/4` for `s ≥ A u^(-21/20)`, uniformly in `0 < u ≤ 1`. -/
theorem exists_cube_mul_exp_le (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ A : ℝ, 60 ≤ A ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s : ℝ, A * u ^ (-(21 / 20 : ℝ)) ≤ s →
      C * s ^ 3 * Real.exp (-c * u * s) ≤ 1 / 4 := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (63 : ℕ) c hc
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (4 * C) by positivity)))
  refine ⟨max 60 ((max X 1) ^ 21), le_max_left _ _, fun u hu hu1 s hs => ?_⟩
  -- `w = u^(-1/20)` and `x = s^(1/21)`
  set w : ℝ := u ^ (-(1 / 20 : ℝ)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hu _
  have hw1 : 1 ≤ w := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have hw20 : w ^ 20 = u⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg_one]; norm_num
  have hw21 : w ^ 21 = u ^ (-(21 / 20 : ℝ)) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  rw [← hw21] at hs
  have hw21' : 1 ≤ w ^ 21 := one_le_pow₀ hw1
  have hA60 : (60 : ℝ) ≤ max 60 ((max X 1) ^ 21) := le_max_left _ _
  have hsA : max 60 ((max X 1) ^ 21) ≤ s := le_trans (le_mul_of_one_le_right (by linarith) hw21') hs
  have hsw : w ^ 21 ≤ s := le_trans (le_mul_of_one_le_left (by linarith) (by linarith)) hs
  have hs0 : 0 < s := by linarith
  set x : ℝ := s ^ (1 / 21 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hs0 _
  have hx21 : x ^ 21 = s := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hxw : w ≤ x := le_of_pow_le_pow_left₀ (n := 21) (by norm_num) hx0.le (by rw [hx21]; exact hsw)
  have hxX : max X 1 ≤ x :=
    le_of_pow_le_pow_left₀ (n := 21) (by norm_num) hx0.le (by rw [hx21]; exact (le_max_right _ _).trans hsA)
  have hux : x ≤ u * s := by
    have h1 : u⁻¹ ≤ x ^ 20 := by rw [← hw20]; exact pow_le_pow_left₀ hw0.le hxw 20
    have h2 : 1 ≤ u * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left h1 hu.le
      rwa [mul_inv_cancel₀ hu.ne'] at this
    calc x ≤ (u * x ^ 20) * x := le_mul_of_one_le_left hx0.le h2
      _ = u * x ^ 21 := by ring
      _ = u * s := by rw [hx21]
  have key := hX x ((le_max_left _ _).trans hxX)
  rw [Real.rpow_natCast] at key
  have h3 : Real.exp (-c * u * s) ≤ Real.exp (-c * x) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hux hc.le
    nlinarith
  calc C * s ^ 3 * Real.exp (-c * u * s) ≤ C * s ^ 3 * Real.exp (-c * x) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C * (x ^ 63 * Real.exp (-c * x)) := by rw [← hx21]; ring
    _ ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left key hC.le
    _ = 1 / 4 := by field_simp

/-- `1 ≤ a_u(p)` for `0 < u ≤ 1` and `p ≥ 0`. -/
theorem one_le_aU {u p : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hp : 0 ≤ p) : 1 ≤ aU u p := by
  have h1 : 1 ≤ u ^ (-(21 / 20 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have h2 : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
  rw [aU]; linarith

/-- `C p² d e^{-d/6}` decays exponentially and is at most `1/4`, if `d ≥ D a_u(p)` with a large constant `D`. -/
theorem sq_mul_exp_le {C D u p d : ℝ} (hC : 0 < C) (hD1 : 48 ≤ D) (hD2 : 1152 * C ≤ D) (hu : 0 < u) (hu1 : u ≤ 1)
    (hp : 0 ≤ p) (hd : D * aU u p ≤ d) :
    C * p ^ 2 * d * Real.exp (-(d / 6)) ≤ 24 * C * Real.exp (-(1 / 12) * d) ∧
      24 * C * Real.exp (-(1 / 12) * d) ≤ 1 / 4 := by
  have ha := one_le_aU hu hu1 hp
  have hDd : D ≤ d := (le_mul_of_one_le_right (by linarith) ha).trans hd
  have hd0 : 0 < d := by linarith
  have hlog : Real.log (2 + p) ≤ d / 48 := by
    have h1 : 0 ≤ u ^ (-(21 / 20 : ℝ)) := Real.rpow_nonneg hu.le _
    have h0 : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
    have h2 : D * Real.log (2 + p) ≤ d :=
      le_trans (mul_le_mul_of_nonneg_left (by rw [aU]; linarith) (by linarith)) hd
    have h3 : 48 * Real.log (2 + p) ≤ D * Real.log (2 + p) := mul_le_mul_of_nonneg_right hD1 h0
    linarith
  have hp2 : p ^ 2 ≤ Real.exp (d / 24) := by
    have h1 : 2 + p ≤ Real.exp (d / 48) := (Real.log_le_iff_le_exp (by linarith)).1 hlog
    calc p ^ 2 ≤ Real.exp (d / 48) ^ 2 := pow_le_pow_left₀ hp (by linarith) 2
      _ = Real.exp (d / 24) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hd24 : d ≤ 24 * Real.exp (d / 24) := by
    have := Real.add_one_le_exp (d / 24)
    linarith
  constructor
  · calc C * p ^ 2 * d * Real.exp (-(d / 6))
        ≤ C * Real.exp (d / 24) * (24 * Real.exp (d / 24)) * Real.exp (-(d / 6)) := by gcongr
      _ = 24 * C * (Real.exp (d / 24) * Real.exp (d / 24) * Real.exp (-(d / 6))) := by ring
      _ = 24 * C * Real.exp (-(1 / 12) * d) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · have h1 : d / 12 ≤ Real.exp (d / 12) := by linarith [Real.add_one_le_exp (d / 12)]
    have h2 : Real.exp (-(1 / 12) * d) = (Real.exp (d / 12))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [h2, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith

/-- `s e^{-7s/3} ≤ e^{-s}`. -/
theorem mul_exp_le_exp_neg {s : ℝ} (hs : 0 ≤ s) : s * Real.exp (-7 * (s / 3)) ≤ Real.exp (-s) := by
  have h1 : s ≤ Real.exp (4 * s / 3) := by linarith [Real.add_one_le_exp (4 * s / 3)]
  calc s * Real.exp (-7 * (s / 3)) ≤ Real.exp (4 * s / 3) * Real.exp (-7 * (s / 3)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-s) := by rw [← Real.exp_add]; congr 1; ring

end IsingParticleCounting
