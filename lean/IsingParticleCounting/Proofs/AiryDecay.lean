-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.External.Airy.Basic
public import IsingParticleCounting.External.Airy.Properties
public import IsingParticleCounting.External.Airy.Positivity

@[expose] public section

/-!
# Decay of the Airy function on the positive axis

`Ai` and `Ai'` decay at least like `exp (-x)`, and `|Ai'| ≤ √(x+1) Ai` for `x ≥ 1`.
-/

namespace IsingParticleCounting

open Set Filter Topology IsingParticleCounting.Proofs

theorem airyAi_antitoneOn : AntitoneOn airyAi (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_airyAi.continuousOn
    (fun x _ => (hasDerivAt_airyAi x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_airyAi x).deriv]
  exact (airyAi'_neg_of_pos hx).le

theorem airyAi'_monotoneOn : MonotoneOn airyAi' (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_airyAi'.continuousOn
    (fun x _ => (hasDerivAt_airyAi' x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_airyAi' x).deriv]
  exact mul_nonneg (le_of_lt hx) (airyAi_pos_of_nonneg (le_of_lt hx)).le

/-- `Ai' ≤ -Ai` on `[1, ∞)`. -/
theorem airyAi_add_airyAi'_nonpos {x : ℝ} (hx : 1 ≤ x) : airyAi x + airyAi' x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd : ∀ y, HasDerivAt (fun y => (airyAi y + airyAi' y) * Real.exp (-y))
      ((airyAi' y + y * airyAi y) * Real.exp (-y) +
        (airyAi y + airyAi' y) * -Real.exp (-y)) y := fun y =>
    ((hasDerivAt_airyAi y).add (hasDerivAt_airyAi' y)).mul
      (by simpa using (hasDerivAt_neg y).exp)
  have hmono : MonotoneOn (fun y => (airyAi y + airyAi' y) * Real.exp (-y)) (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy1 : 1 < y := hy
    rw [(hd y).deriv]
    have h1 := airyAi_pos_of_nonneg (x := y) (by linarith)
    have h2 := Real.exp_pos (-y)
    have h3 : (airyAi' y + y * airyAi y) * Real.exp (-y) + (airyAi y + airyAi' y) * -Real.exp (-y)
        = (y - 1) * airyAi y * Real.exp (-y) := by ring
    rw [h3]
    exact mul_nonneg (mul_nonneg (by linarith) h1.le) h2.le
  set w := airyAi x + airyAi' x with hw
  -- far out the sum would exceed `Ai 0`
  set y := x + airyAi 0 / w with hy
  have hA0 := airyAi_zero_pos
  have hdiv : 0 < airyAi 0 / w := div_pos hA0 hpos
  have hxy : x ≤ y := by linarith
  have h1 := hmono (show x ∈ Ici (1 : ℝ) from hx) (show y ∈ Ici (1 : ℝ) from hx.trans hxy) hxy
  have h2 : airyAi y + airyAi' y ≤ airyAi 0 := by
    have h3 := airyAi'_neg_of_pos (x := y) (by linarith)
    have h4 := airyAi_antitoneOn (show (0:ℝ) ∈ Ici (0 : ℝ) from le_rfl)
      (show y ∈ Ici (0 : ℝ) from by simp only [mem_Ici]; linarith) (by linarith)
    linarith
  have h5 : w * Real.exp (y - x) ≤ airyAi 0 := by
    have h6 : w * Real.exp (-x) ≤ airyAi 0 * Real.exp (-y) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos y).le
    rwa [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one, neg_add_eq_sub] at h7
  have h8 : y - x + 1 ≤ Real.exp (y - x) := Real.add_one_le_exp _
  have h9 : w * (y - x + 1) ≤ airyAi 0 := (mul_le_mul_of_nonneg_left h8 hpos.le).trans h5
  have h10 : w * (y - x + 1) = airyAi 0 + w := by
    rw [hy]
    field_simp
    ring
  linarith

/-- Exponential decay of `Ai`. -/
theorem airyAi_le_exp {x : ℝ} (hx : 0 ≤ x) :
    airyAi x ≤ airyAi 0 * Real.exp 1 * Real.exp (-x) := by
  have hA0 := airyAi_zero_pos
  have h0 : airyAi x ≤ airyAi 0 := airyAi_antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) hx hx
  rcases le_total x 1 with h1 | h1
  · rw [mul_assoc, ← Real.exp_add]
    have : 1 ≤ Real.exp (1 + -x) := Real.one_le_exp (by linarith)
    nlinarith
  · have hd : ∀ y, HasDerivAt (fun y => airyAi y * Real.exp y)
        (airyAi' y * Real.exp y + airyAi y * Real.exp y) y := fun y =>
      (hasDerivAt_airyAi y).mul (Real.hasDerivAt_exp y)
    have hanti : AntitoneOn (fun y => airyAi y * Real.exp y) (Ici 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
        (fun y _ => (hd y).continuousAt.continuousWithinAt)
        (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [interior_Ici] at hy
      rw [(hd y).deriv, ← add_mul]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [airyAi_add_airyAi'_nonpos (le_of_lt hy)]) (Real.exp_pos y).le
    have h2 := hanti (show (1:ℝ) ∈ Ici (1:ℝ) from le_rfl) h1 h1
    have h3 : airyAi 1 ≤ airyAi 0 :=
      airyAi_antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) (show (1:ℝ) ∈ Ici (0:ℝ) by simp)
        zero_le_one
    have h4 : airyAi x * Real.exp x ≤ airyAi 0 * Real.exp 1 :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le)
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-x)).le
    rwa [mul_assoc (airyAi x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h5

/-- Exponential decay of `Ai` and `Ai'` on `[0, ∞)` with one constant. -/
theorem exists_airyAi_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |airyAi x| ≤ C * Real.exp (-x) ∧ |airyAi' x| ≤ C * Real.exp (-x) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_airyAi'.continuousOn
  have hA0 := airyAi_zero_pos
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have he := Real.exp_pos 1
  set D := airyAi 0 * Real.exp 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * Real.exp 1 + M * Real.exp 1 + D, by positivity, fun x hx => ⟨?_, ?_⟩⟩
  · rw [abs_of_pos (airyAi_pos_of_nonneg hx)]
    refine (airyAi_le_exp hx).trans ?_
    gcongr
    have : 0 ≤ D * Real.exp 1 + M * Real.exp 1 := by positivity
    linarith
  · rcases le_total x 1 with h1 | h1
    · have h2 := hM x ⟨hx, h1⟩
      rw [Real.norm_eq_abs] at h2
      have h3 : 1 ≤ Real.exp 1 * Real.exp (-x) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h4 : M ≤ M * (Real.exp 1 * Real.exp (-x)) := le_mul_of_one_le_right hM0 h3
      have h5 : 0 ≤ (D * Real.exp 1 + D) * Real.exp (-x) := by positivity
      calc |airyAi' x| ≤ M * (Real.exp 1 * Real.exp (-x)) := h2.trans h4
        _ ≤ _ := by linarith
    · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope airyAi airyAi' (show x - 1 < x by linarith)
        continuous_airyAi.continuousOn (fun y _ => hasDerivAt_airyAi y)
      rw [sub_sub_cancel, div_one] at hc'
      have h2 : airyAi' c ≤ airyAi' x := airyAi'_monotoneOn
        (show c ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith [hc.1]) hx hc.2.le
      have h3 := airyAi'_neg_of_pos (x := x) (by linarith)
      have h4 := airyAi_le_exp (x := x - 1) (by linarith)
      have h5 := airyAi_pos_of_nonneg hx
      rw [abs_of_neg h3]
      have h6 : Real.exp (-(x - 1)) = Real.exp 1 * Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      rw [h6] at h4
      have h7 : 0 ≤ (M * Real.exp 1 + D) * Real.exp (-x) := by positivity
      calc -airyAi' x ≤ D * (Real.exp 1 * Real.exp (-x)) := by linarith
        _ ≤ _ := by linarith

/-- `Ai'² ≤ (x + 1) Ai²` for `x ≥ 1`. -/
theorem airyAi'_sq_le {x : ℝ} (hx : 1 ≤ x) : airyAi' x ^ 2 ≤ (x + 1) * airyAi x ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_airyAi_exp_bound
  let G : ℝ → ℝ := fun y => (y + 1) * airyAi y ^ 2 - airyAi' y ^ 2
  have hd : ∀ y, HasDerivAt G (airyAi y * (airyAi y + 2 * airyAi' y)) y := fun y => by
    have h := (((hasDerivAt_id y).add_const 1).mul ((hasDerivAt_airyAi y).pow 2)).sub
      ((hasDerivAt_airyAi' y).pow 2)
    refine h.congr_deriv ?_
    simp
    ring
  have hanti : AntitoneOn G (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Ici] at hy
    have hy1 : 1 < y := hy
    rw [(hd y).deriv]
    have h1 := airyAi_pos_of_nonneg (x := y) (by linarith)
    have h2 := airyAi_add_airyAi'_nonpos hy1.le
    have h3 := airyAi'_neg_of_pos (x := y) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)
  -- `G ≥ -Ai'² → 0`
  have hlim : Tendsto (fun y : ℝ => -(C * Real.exp (-y)) ^ 2) atTop (𝓝 0) := by
    have h := (((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C).pow 2).neg
    simpa using h
  have hG : 0 ≤ G x := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    have h1 := hanti (show x ∈ Ici (1:ℝ) from hx) (show y ∈ Ici (1:ℝ) from hx.trans hy) hy
    have h2 := (hC y (by linarith)).2
    have h3 : airyAi' y ^ 2 ≤ (C * Real.exp (-y)) ^ 2 := by
      rw [← sq_abs]
      gcongr
    have h4 : 0 ≤ (y + 1) * airyAi y ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    simp only [G] at h1 ⊢
    linarith
  simp only [G] at hG
  linarith

end IsingParticleCounting
