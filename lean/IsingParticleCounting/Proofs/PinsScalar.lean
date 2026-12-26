-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorScalar

@[expose] public section

/-!
# Inequalities between real numbers for the pins

* `exists_box_rate`: the size of the difference of increasing functions for one box of radius `l` decays like `e^{-al}`, if the number
  of scales is chosen proportional to `l`.
* `exists_threshold`: the inequalities that hold for `D ≥ C a_u(p)` with a large constant `C`.
-/

namespace IsingParticleCounting

theorem four_pow_le_exp (M : ℕ) : (4 : ℝ) ^ M ≤ Real.exp (2 * M) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  calc (4 : ℝ) ^ M ≤ Real.exp 2 ^ M := pow_le_pow_left₀ (by norm_num) h2 M
    _ = Real.exp (2 * M) := by rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The rate for one box: with `M` scales, `M` proportional to `l`, the size decays like `e^{-al}`. -/
theorem exists_box_rate (C₀ C₁ c₁ : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) :
    ∃ C₂ a l₀ : ℝ, 0 < C₂ ∧ 0 < a ∧ 8 ≤ l₀ ∧ ∀ l : ℝ, l₀ ≤ l → ∃ M : ℕ, 1 ≤ M ∧
      (1 - Real.exp (-C₀)) ^ M * Real.exp C₀ ≤ 1 / 4 ∧
      164 * 4 ^ M * (Real.exp C₀ * (4 * (C₁ * Real.exp (-c₁ * (l - 5))))) +
        4 * (6 * ((1 - Real.exp (-C₀)) ^ M * Real.exp C₀)) ≤ C₂ * Real.exp (-a * l) := by
  set E := Real.exp C₀ with hE
  set α := Real.exp (-C₀) with hα
  have hE0 : 0 < E := Real.exp_pos _
  have hα0 : 0 < α := Real.exp_pos _
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  set a := α * c₁ / 4 with ha
  have ha0 : 0 < a := by positivity
  have hac : a ≤ c₁ / 2 := by rw [ha]; nlinarith
  refine ⟨656 * E * C₁ * Real.exp (5 * c₁) + 72 * E, a, max 8 (max (4 / c₁) (12 * E / a)), by positivity, ha0, le_max_left _ _,
    fun l hl => ?_⟩
  have hl8 : 8 ≤ l := (le_max_left _ _).trans hl
  have hl1 : 4 / c₁ ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl)
  have hl2 : 12 * E / a ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hl)
  rw [div_le_iff₀ hc₁] at hl1
  rw [div_le_iff₀ ha0] at hl2
  set M : ℕ := ⌊c₁ * l / 4⌋₊ with hM
  have hM1 : (M : ℝ) ≤ c₁ * l / 4 := Nat.floor_le (by positivity)
  have hM2 : c₁ * l / 4 < M + 1 := Nat.lt_floor_add_one _
  have hθ : (1 - α) ^ M ≤ 3 * Real.exp (-a * l) := by
    have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have h2 : (1 - α) ^ M ≤ Real.exp (-α) ^ M := pow_le_pow_left₀ (by linarith) h1 M
    have h3 : Real.exp (-α) ^ M = Real.exp (-(α * M)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h4 : -(α * M) ≤ 1 + -a * l := by
      have : α * (c₁ * l / 4) ≤ α * (M + 1) := mul_le_mul_of_nonneg_left hM2.le hα0.le
      have e : a * l = α * (c₁ * l / 4) := by rw [ha]; ring
      linarith
    have h5 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (1 - α) ^ M ≤ Real.exp (1 + -a * l) := h2.trans (h3.le.trans (Real.exp_le_exp.2 h4))
      _ = Real.exp 1 * Real.exp (-a * l) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-a * l) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  refine ⟨M, Nat.le_floor (by push_cast; linarith), ?_, ?_⟩
  · -- `12 E ≤ a l ≤ e^{a l}`
    have h1 : 12 * E ≤ Real.exp (a * l) := by linarith [Real.add_one_le_exp (a * l)]
    have h2 : Real.exp (-a * l) = (Real.exp (a * l))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h3 : 12 * E * Real.exp (-a * l) ≤ 1 := by
      rw [h2, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
    have h4 := mul_le_mul_of_nonneg_right hθ hE0.le
    linarith
  · have h1 : (4 : ℝ) ^ M ≤ Real.exp (c₁ * l / 2) := (four_pow_le_exp M).trans (Real.exp_le_exp.2 (by linarith))
    have h2 : Real.exp (c₁ * l / 2) * Real.exp (-c₁ * (l - 5)) ≤ Real.exp (5 * c₁) * Real.exp (-a * l) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : a * l ≤ c₁ / 2 * l := mul_le_mul_of_nonneg_right hac (by linarith)
      linarith
    have h3 : (4 : ℝ) ^ M * Real.exp (-c₁ * (l - 5)) ≤ Real.exp (5 * c₁) * Real.exp (-a * l) :=
      (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 656 * E * C₁ by positivity)
    have h5 := mul_le_mul_of_nonneg_left hθ (show 0 ≤ 24 * E by positivity)
    calc _ = 656 * E * C₁ * (4 ^ M * Real.exp (-c₁ * (l - 5))) + 24 * E * (1 - α) ^ M := by ring
      _ ≤ 656 * E * C₁ * (Real.exp (5 * c₁) * Real.exp (-a * l)) + 24 * E * (3 * Real.exp (-a * l)) := add_le_add h4 h5
      _ = _ := by ring

/-- The inequalities for `D ≥ C a_u(p)`, `C` large. -/
theorem exists_threshold {a δ G A l₀ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hG : 1 ≤ G) (hA : 0 < A) (hl₀ : 0 < l₀) :
    ∃ C : ℝ, G ≤ C ∧ ∀ (u D : ℝ) (p : ℕ), 0 < u → u ≤ 1 → C * aU u p ≤ D →
      8 ≤ D ∧ A * u ^ (-(21 / 20 : ℝ)) + 6 ≤ δ * D ∧ l₀ + 1 ≤ δ * D ∧ G * (p * D) ≤ Real.exp (a * (δ * D) / 4) ∧
      (p : ℝ) ≤ Real.exp (a * D / 256) ∧ G ≤ Real.exp (a * (δ * D) / 2) ∧ G ≤ Real.exp (a * D / 256) := by
  set b := a * δ / 4 with hb
  have hb0 : 0 < b := by positivity
  set C := G + 8 + (A + 6) / δ + (l₀ + 1) / δ + 4 / b + 16 * G / b ^ 2 + 256 / a + G / b + 256 * G / a with hC
  have t1 : 0 < (A + 6) / δ := by positivity
  have t2 : 0 < (l₀ + 1) / δ := by positivity
  have t3 : 0 < 4 / b := by positivity
  have t4 : 0 < 16 * G / b ^ 2 := by positivity
  have t5 : 0 < 256 / a := by positivity
  have t6 : 0 < G / b := by positivity
  have t7 : 0 < 256 * G / a := by positivity
  refine ⟨C, by linarith, fun u D p hu hu1 hD => ?_⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hw : 1 ≤ u ^ (-(21 / 20 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
  have hC0 : 0 < C := by linarith
  have hDu : C * u ^ (-(21 / 20 : ℝ)) ≤ D := le_trans (mul_le_mul_of_nonneg_left (by rw [aU]; linarith) hC0.le) hD
  have hDl : C * Real.log (2 + p) ≤ D := le_trans (mul_le_mul_of_nonneg_left (by rw [aU]; linarith) hC0.le) hD
  have hDC : C ≤ D := (le_mul_of_one_le_right hC0.le hw).trans hDu
  have hD0 : 0 < D := by linarith
  -- a part of `C` gives a lower bound of `D`
  have part : ∀ s : ℝ, s ≤ C → s ≤ D := fun s hs => hs.trans hDC
  have hpexp : ∀ r : ℝ, 0 < r → 1 / r ≤ C → (p : ℝ) ≤ Real.exp (r * D) := by
    intro r hr hrC
    have h1 : Real.log (2 + p) ≤ r * D := by
      have h2 : 1 / r * Real.log (2 + p) ≤ D := (mul_le_mul_of_nonneg_right hrC hlog).trans hDl
      rwa [one_div, inv_mul_le_iff₀ hr] at h2
    have h3 := (Real.log_le_iff_le_exp (by linarith)).1 h1
    linarith
  have hexp : ∀ r s : ℝ, 0 < r → s / r ≤ C → s ≤ Real.exp (r * D) := by
    intro r s hr hs
    have h1 := part _ hs
    rw [div_le_iff₀ hr] at h1
    linarith [Real.add_one_le_exp (r * D)]
  refine ⟨part _ (by linarith), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (A + 6) / δ * u ^ (-(21 / 20 : ℝ)) ≤ D :=
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hDu
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h1
    nlinarith
  · have h1 := part ((l₀ + 1) / δ) (by linarith)
    rw [div_le_iff₀ hδ] at h1
    linarith
  · have h1 := hpexp (b / 4) (by positivity) (by
      have : 1 / (b / 4) = 4 / b := by field_simp
      linarith)
    have h2 : D ≤ 4 / b * Real.exp (b / 4 * D) := by
      have h3 := Real.add_one_le_exp (b / 4 * D)
      have h4 : D = 4 / b * (b / 4 * D) := by field_simp
      calc D = 4 / b * (b / 4 * D) := h4
        _ ≤ 4 / b * Real.exp (b / 4 * D) := mul_le_mul_of_nonneg_left (by linarith) t3.le
    have h3 := hexp (b / 4) (4 * G / b) (by positivity) (by
      have : 4 * G / b / (b / 4) = 16 * G / b ^ 2 := by field_simp; ring
      linarith)
    have hE := Real.exp_pos (b / 4 * D)
    calc G * (p * D) ≤ G * (Real.exp (b / 4 * D) * (4 / b * Real.exp (b / 4 * D))) := by gcongr
      _ = 4 * G / b * (Real.exp (b / 4 * D) * Real.exp (b / 4 * D)) := by ring
      _ ≤ Real.exp (b / 4 * D) * (Real.exp (b / 4 * D) * Real.exp (b / 4 * D)) := by gcongr
      _ = Real.exp (b / 4 * D + (b / 4 * D + b / 4 * D)) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (a * (δ * D) / 4) := Real.exp_le_exp.2 (by
        have : a * (δ * D) / 4 = b * D := by rw [hb]; ring
        have : 0 < b * D := by positivity
        linarith)
  · have h1 := hpexp (a / 256) (by positivity) (by
      have : 1 / (a / 256) = 256 / a := by field_simp
      linarith)
    have e : a * D / 256 = a / 256 * D := by ring
    rwa [e]
  · have h1 := hexp (2 * b) G (by positivity) (by
      have : G / (2 * b) = G / b / 2 := by field_simp
      linarith)
    have e : a * (δ * D) / 2 = 2 * b * D := by rw [hb]; ring
    rwa [e]
  · have h1 := hexp (a / 256) G (by positivity) (by
      have : G / (a / 256) = 256 * G / a := by field_simp
      linarith)
    have e : a * D / 256 = a / 256 * D := by ring
    rwa [e]

/-- The numbers for the exceptional event: `t = a δ D`, boxes with the size `C₃ e^{-t}`, the level `e^{-t/2}` for a bad centre, the factor
`e^{-t/4}` for each of the `k` separators, and `t k = a D / 32`. -/
theorem pin_scalars {E C₃ C a D t : ℝ} (hE : 1 ≤ E) (hC₃ : 0 < C₃) (ha : 0 < a) (hD : 0 < D) (ht : 0 < t) (p k : ℕ)
    (htk : t * k = a * D / 32) (hGC : 48 * E + 32 * C₃ ≤ C) (h3 : (48 * E + 32 * C₃) * (p * D) ≤ Real.exp (t / 4))
    (h4 : (p : ℝ) ≤ Real.exp (a * D / 256)) (h5 : 48 * E + 32 * C₃ ≤ Real.exp (t / 2))
    (h6 : 48 * E + 32 * C₃ ≤ Real.exp (a * D / 256)) :
    C₃ * Real.exp (-t) ≤ Real.exp (-(t / 2)) ∧ E * Real.exp (-(t / 2)) ≤ 1 / 4 ∧
      8 * (p * D) * (6 * (E * Real.exp (-(t / 2)))) ≤ Real.exp (-(t / 4)) ∧ Real.exp (-(t / 4)) ≤ 1 ∧
      E * Real.exp (-(t / 4)) ^ k ≤ 1 / 4 ∧ 6 * p * (E * Real.exp (-(t / 4)) ^ k) ≤ C * Real.exp (-(a / 256) * D) ∧
      2 ^ (2 * k) * (8 * (p * D) * ((Real.exp (-(t / 2)))⁻¹ * (C₃ * Real.exp (-t)))) ^ k ≤ C * Real.exp (-(a / 256) * D) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hcancel : ∀ {x r : ℝ}, x ≤ Real.exp r → x * Real.exp (-r) ≤ 1 := fun {x r} hx => by
    have h1 := mul_le_mul_of_nonneg_right hx (Real.exp_pos (-r)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have hhalf : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hquart : Real.exp (-(t / 2)) = Real.exp (-(t / 4)) * Real.exp (-(t / 4)) := by rw [← Real.exp_add]; congr 1; ring
  have hqk : Real.exp (-(t / 4)) ^ k = Real.exp (-(a * D / 256)) * Real.exp (-(a * D / 256)) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    linarith
  have hrw : -(a / 256) * D = -(a * D / 256) := by ring
  have h256 : Real.exp (-(a * D / 256)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < a * D / 256 := by positivity
    linarith)
  replace h3 := hcancel h3
  replace h4 := hcancel h4
  replace h5 := hcancel h5
  replace h6 := hcancel h6
  rw [hrw, hqk, hhalf]
  have he2 := Real.exp_pos (-(t / 2))
  have he4 := Real.exp_pos (-(t / 4))
  have he256 := Real.exp_pos (-(a * D / 256))
  have hq1 : Real.exp (-(t / 4)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  generalize Real.exp (-(t / 4)) = x at *
  generalize Real.exp (-(t / 2)) = y at *
  generalize Real.exp (-(a * D / 256)) = z at *
  have hpDx : 0 ≤ p * D * x := by positivity
  have hEy : 0 < E * y := by positivity
  have hCy : 0 < C₃ * y := by positivity
  have hEz : 0 < E * z := by positivity
  have hCz : 0 < C₃ * z := by positivity
  have hEp : 0 ≤ E * (p * D * x) := by positivity
  have hCp : 0 ≤ C₃ * (p * D * x) := by positivity
  refine ⟨?_, by linarith, ?_, hq1, ?_, ?_, ?_⟩
  · calc C₃ * (y * y) = C₃ * y * y := by ring
      _ ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith) he2.le
      _ = y := one_mul y
  · rw [hquart]
    calc 8 * (p * D) * (6 * (E * (x * x))) = 48 * (E * (p * D * x)) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) he4.le
      _ = x := one_mul x
  · calc E * (z * z) = E * z * z := by ring
      _ ≤ 1 / 4 * 1 := mul_le_mul (by linarith) h256 he256.le (by norm_num)
      _ = 1 / 4 := by norm_num
  · calc 6 * p * (E * (z * z)) = 6 * E * (p * z) * z := by ring
      _ ≤ 6 * E * 1 * z := by gcongr
      _ ≤ C * z := mul_le_mul_of_nonneg_right (by linarith) he256.le
  · have hone : 4 * (8 * (p * D) * (y⁻¹ * (C₃ * (y * y)))) ≤ x := by
      have e : y⁻¹ * (C₃ * (y * y)) = C₃ * y := by field_simp
      rw [e, hquart]
      calc 4 * (8 * (p * D) * (C₃ * (x * x))) = 32 * (C₃ * (p * D * x)) * x := by ring
        _ ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) he4.le
        _ = x := one_mul x
    have hpow : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    rw [hpow, ← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) hone k).trans ?_
    rw [hqk]
    exact mul_le_mul_of_nonneg_right (by linarith) he256.le

end IsingParticleCounting
