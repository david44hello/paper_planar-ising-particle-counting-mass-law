-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Strip.RobinLaplacian
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Free-Fermion Mode Spacing, Uniform Eigenvector Bounds, and Dispersion Inequalities

Proves the exact Lagrange sine-squared sum identity, uniform MVT momentum spacing bounds
(eq. `str:spacing`), uniform eigenvector amplitude and finite-difference bounds (eq. `str:eigbd`),
strict positivity of single-fermion energies above `κ_R / R`, and the `cosh` dispersion bounds
used in that paper's Lemma 2.2(ii) and Lemma 4.1(i)–(ii).

Lemma, table, section and equation numbers in this file refer to D. Goel, doi:10.5281/zenodo.25643382.
-/

namespace IsingParticleCounting.Proofs

open Real

/-- Exact Lagrange sine-squared sum identity (that paper's Lemma 2.2(ii)):
`∑_{j=0}^N sin²(k j + θ) = (N+1)/2 - sin((N+1)k) cos(Nk + 2θ) / (2 sin k)`. -/
theorem lagrange_sin_sq_sum (N : ℕ) (k θ : ℝ) (hsin : Real.sin k ≠ 0) :
    ∑ j ∈ Finset.range (N + 1), Real.sin (k * (j : ℝ) + θ) ^ 2 =
      ((N + 1 : ℝ) / 2) -
        (Real.sin (((N + 1 : ℝ)) * k) * Real.cos ((N : ℝ) * k + 2 * θ)) / (2 * Real.sin k) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, one_mul]
    field_simp [hsin]
    rw [zero_mul, zero_add, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hsin_sq : 2 * Real.sin (k * ((m + 1 : ℕ) : ℝ) + θ) ^ 2 =
        1 - Real.cos (2 * (k * ((m + 1 : ℕ) : ℝ) + θ)) := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (k * ((m + 1 : ℕ) : ℝ) + θ)]
    have htrig :
        Real.sin (((m + 1 + 1 : ℕ) : ℝ) * k) * Real.cos (((m + 1 : ℕ) : ℝ) * k + 2 * θ) -
        Real.sin (((m + 1 : ℕ) : ℝ) * k) * Real.cos ((m : ℝ) * k + 2 * θ) =
        Real.sin k * Real.cos (2 * (k * ((m + 1 : ℕ) : ℝ) + θ)) := by
      have h1 := Real.two_mul_sin_mul_cos (((m + 1 + 1 : ℕ) : ℝ) * k) (((m + 1 : ℕ) : ℝ) * k + 2 * θ)
      have h2 := Real.two_mul_sin_mul_cos (((m + 1 : ℕ) : ℝ) * k) ((m : ℝ) * k + 2 * θ)
      have h3 := Real.two_mul_sin_mul_cos k (2 * (k * ((m + 1 : ℕ) : ℝ) + θ))
      have ha1 : (((m + 1 + 1 : ℕ) : ℝ) * k) + (((m + 1 : ℕ) : ℝ) * k + 2 * θ) =
          k + 2 * (k * ((m + 1 : ℕ) : ℝ) + θ) := by push_cast; ring
      have ha2 : (((m + 1 + 1 : ℕ) : ℝ) * k) - (((m + 1 : ℕ) : ℝ) * k + 2 * θ) =
          k - 2 * θ := by push_cast; ring
      have hb1 : (((m + 1 : ℕ) : ℝ) * k) + ((m : ℝ) * k + 2 * θ) =
          2 * (k * ((m + 1 : ℕ) : ℝ) + θ) - k := by push_cast; ring
      have hb2 : (((m + 1 : ℕ) : ℝ) * k) - ((m : ℝ) * k + 2 * θ) =
          k - 2 * θ := by push_cast; ring
      have hc : Real.sin (k - 2 * (k * ((m + 1 : ℕ) : ℝ) + θ)) =
          -Real.sin (2 * (k * ((m + 1 : ℕ) : ℝ) + θ) - k) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [ha1, ha2] at h1
      rw [hb1, hb2] at h2
      rw [hc] at h3
      nlinarith
    field_simp [hsin]
    push_cast at hsin_sq htrig ⊢
    ring_nf at hsin_sq htrig ⊢
    linear_combination Real.sin k * hsin_sq + htrig

/-- Mean Value Theorem spacing lower bound: if `Φ` has derivative `≤ B` on `[a, b]`,
then `b - a ≥ (Φ b - Φ a) / B`. -/
theorem mvt_spacing_lower_bound {Φ Φ' : ℝ → ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hB : 0 < B)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt Φ (Φ' x) x)
    (hle : ∀ x ∈ Set.Icc a b, Φ' x ≤ B) :
    (Φ b - Φ a) / B ≤ b - a := by
  have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt Φ (Φ' x) x :=
    fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hcont : ContinuousOn Φ (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hbound : Φ b - Φ a ≤ B * (b - a) := by
    by_cases heq : a = b
    · subst heq; simp
    · have hlt : a < b := lt_of_le_of_ne hab heq
      obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope Φ Φ' hlt hcont hdiff
      have hcB : Φ' c ≤ B := hle c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      rw [hmc] at hcB
      have hpos : 0 < b - a := sub_pos.mpr hlt
      exact (div_le_iff₀ hpos).mp hcB
  exact (div_le_iff₀ hB).mpr (by linarith)

/-- Uniform quantization mode spacing bounds (eq. `str:spacing`):
for `Φ(0) = 0`, `Φ(π) = (N+2)π`, `Φ(k_m) = m π`, `0 < Φ' ≤ B` on `[0, π]`. -/
theorem mode_spacing_bounds {N : ℕ} {Φ Φ' : ℝ → ℝ} {B : ℝ} (hB : 0 < B)
    (hΦ0 : Φ 0 = 0) (hΦpi : Φ Real.pi = ((N + 2 : ℕ) : ℝ) * Real.pi)
    (hderiv : ∀ x ∈ Set.Icc 0 Real.pi, HasDerivAt Φ (Φ' x) x)
    (hle : ∀ x ∈ Set.Icc 0 Real.pi, Φ' x ≤ B)
    {k : ℕ → ℝ} (hk_mem : ∀ m, 1 ≤ m → m ≤ N + 1 → k m ∈ Set.Icc 0 Real.pi)
    (hk_mono : ∀ m, 1 ≤ m → m ≤ N → k m ≤ k (m + 1))
    (hk_root : ∀ m, 1 ≤ m → m ≤ N + 1 → Φ (k m) = (m : ℝ) * Real.pi) :
    (∀ m, 1 ≤ m → m ≤ N + 1 → (m : ℝ) * Real.pi / B ≤ k m) ∧
    (Real.pi / B ≤ Real.pi - k (N + 1)) ∧
    (∀ m, 1 ≤ m → m ≤ N → Real.pi / B ≤ k (m + 1) - k m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm1 hmN
    have hsub := hk_mem m hm1 hmN
    have h := mvt_spacing_lower_bound hsub.1 hB
      (fun x hx => hderiv x ⟨hx.1, hx.2.trans hsub.2⟩)
      (fun x hx => hle x ⟨hx.1, hx.2.trans hsub.2⟩)
    rw [hk_root m hm1 hmN, hΦ0, sub_zero, sub_zero] at h
    exact h
  · have hsub := hk_mem (N + 1) (by omega) le_rfl
    have h := mvt_spacing_lower_bound hsub.2 hB
      (fun x hx => hderiv x ⟨hsub.1.trans hx.1, hx.2⟩)
      (fun x hx => hle x ⟨hsub.1.trans hx.1, hx.2⟩)
    rw [hΦpi, hk_root (N + 1) (by omega) le_rfl] at h
    have heq : ((N + 2 : ℕ) : ℝ) * Real.pi - ((N + 1 : ℕ) : ℝ) * Real.pi = Real.pi := by
      push_cast; ring
    rwa [heq] at h
  · intro m hm1 hmN
    have hsub1 := hk_mem m hm1 (by omega)
    have hsub2 := hk_mem (m + 1) (by omega) (by omega)
    have h := mvt_spacing_lower_bound (hk_mono m hm1 hmN) hB
      (fun x hx => hderiv x ⟨hsub1.1.trans hx.1, hx.2.trans hsub2.2⟩)
      (fun x hx => hle x ⟨hsub1.1.trans hx.1, hx.2.trans hsub2.2⟩)
    rw [hk_root (m + 1) (by omega) (by omega), hk_root m hm1 (by omega)] at h
    have heq : ((m + 1 : ℕ) : ℝ) * Real.pi - (m : ℝ) * Real.pi = Real.pi := by
      push_cast; ring
    rwa [heq] at h

/-- `sin x ≥ (3 / π) * x` on `[0, π / 6]` (by MVT and monotonicity of `cos` on `[0, π]`). -/
theorem three_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 6) :
    (3 / Real.pi) * x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (3 / Real.pi) * t
  let f' : ℝ → ℝ := fun t => Real.cos t - 3 / Real.pi
  have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t =>
    (Real.hasDerivAt_sin t).sub (by simpa using (hasDerivAt_id t).const_mul (3 / Real.pi))
  have hf0 : f 0 = 0 := by simp [f]
  have hf6 : f (Real.pi / 6) = 0 := by
    simp only [f, Real.sin_pi_div_six]
    field_simp [ne_of_gt Real.pi_pos]; ring
  by_contra hlt
  push_neg at hlt
  have hfx : f x < 0 := sub_neg.mpr hlt
  have hx_pos : 0 < x := by
    by_contra h0; have : x = 0 := le_antisymm (not_lt.mp h0) hx0; subst this; linarith
  have hx_lt6 : x < Real.pi / 6 := by
    by_contra h6; have : x = Real.pi / 6 := le_antisymm hx1 (not_lt.mp h6); subst this; linarith
  obtain ⟨c₁, hc₁, hmc₁⟩ := exists_hasDerivAt_eq_slope f f' hx_pos
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  obtain ⟨c₂, hc₂, hmc₂⟩ := exists_hasDerivAt_eq_slope f f' hx_lt6
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  rw [hf0, sub_zero, sub_zero] at hmc₁
  rw [hf6, zero_sub] at hmc₂
  have h1 : f' c₁ < 0 := by rw [hmc₁]; exact div_neg_of_neg_of_pos hfx hx_pos
  have h2 : 0 < f' c₂ := by rw [hmc₂]; exact div_pos (by linarith) (sub_pos.mpr hx_lt6)
  have hcos : Real.cos c₂ ≤ Real.cos c₁ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hc₁.1)
      (by linarith [hc₂.2, Real.pi_pos]) (le_of_lt (hc₁.2.trans hc₂.1))
  dsimp only [f'] at h1 h2
  linarith

/-- Lower bound `sin k ≥ 3 / (2 N)` for `k ∈ [π / (2N), π - π / (2N)]` and `N ≥ 3`. -/
theorem sin_ge_three_div_two_N {N : ℕ} (hN : 3 ≤ N) {k : ℝ}
    (hk1 : Real.pi / (2 * (N : ℝ)) ≤ k) (hk2 : k ≤ Real.pi - Real.pi / (2 * (N : ℝ))) :
    3 / (2 * (N : ℝ)) ≤ Real.sin k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have ha_le : Real.pi / (2 * (N : ℝ)) ≤ Real.pi / 6 := by
    apply div_le_div_of_nonneg_left (le_of_lt hpi) (by norm_num)
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsin_a : 3 / (2 * (N : ℝ)) ≤ Real.sin (Real.pi / (2 * (N : ℝ))) := by
    have h := three_div_pi_mul_le_sin (le_of_lt ha_pos) ha_le
    have heq : 3 / Real.pi * (Real.pi / (2 * (N : ℝ))) = 3 / (2 * (N : ℝ)) := by
      field_simp [ne_of_gt hpi]
    linarith
  by_cases hmid : k ≤ Real.pi / 2
  · exact hsin_a.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith) hmid hk1)
  · push_neg at hmid
    have hsub1 : Real.pi / (2 * (N : ℝ)) ≤ Real.pi - k := by linarith
    have hsub2 : Real.pi - k ≤ Real.pi / 2 := by linarith
    have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith) hsub2 hsub1
    rw [Real.sin_pi_sub] at hmono
    exact hsin_a.trans hmono

/-- Uniform eigenvector normalization & amplitude/difference bounds (eq. `str:eigbd`). -/
theorem uniform_eigenvector_bounds {N : ℕ} {W R k θ c : ℝ}
    (hN : 3 ≤ N) (hWR : 4 ≤ W * R)
    (hN_approx : |(N : ℝ) - 2 * W * R| ≤ 1)
    (hk1 : Real.pi / (2 * (N : ℝ)) ≤ k) (hk2 : k ≤ Real.pi - Real.pi / (2 * (N : ℝ)))
    (hnorm : c ^ 2 * (∑ j ∈ Finset.range (N + 1), Real.sin (k * (j : ℝ) + θ) ^ 2) = 1) :
    |c| ≤ 2 / Real.sqrt (W * R) ∧
    (∀ j : ℕ, |c * Real.sin (k * (j : ℝ) + θ)| ≤ 2 / Real.sqrt (W * R)) ∧
    (∀ j : ℕ, 1 ≤ j →
      |c * Real.sin (k * (j : ℝ) + θ) - c * Real.sin (k * ((j - 1 : ℕ) : ℝ) + θ)| ≤
        2 * |k| / Real.sqrt (W * R)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hWRpos : 0 < W * R := by linarith
  have hsin_lb : 3 / (2 * (N : ℝ)) ≤ Real.sin k := sin_ge_three_div_two_N hN hk1 hk2
  have hsin_pos : 0 < Real.sin k := lt_of_lt_of_le (by positivity) hsin_lb
  have hlag := lagrange_sin_sq_sum N k θ (ne_of_gt hsin_pos)
  have hnum_le : |Real.sin (((N + 1 : ℝ)) * k) * Real.cos ((N : ℝ) * k + 2 * θ)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have hfrac_le :
      (Real.sin (((N + 1 : ℝ)) * k) * Real.cos ((N : ℝ) * k + 2 * θ)) / (2 * Real.sin k) ≤
        (N : ℝ) / 3 := by
    have h1 : Real.sin (((N + 1 : ℝ)) * k) * Real.cos ((N : ℝ) * k + 2 * θ) ≤ 1 :=
      (le_abs_self _).trans hnum_le
    have h2 : 3 / (N : ℝ) ≤ 2 * Real.sin k := by
      have : 2 * (3 / (2 * (N : ℝ))) = 3 / (N : ℝ) := by field_simp [ne_of_gt hNpos]
      linarith
    calc (Real.sin (((N + 1 : ℝ)) * k) * Real.cos ((N : ℝ) * k + 2 * θ)) / (2 * Real.sin k)
        ≤ 1 / (2 * Real.sin k) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ 1 / (3 / (N : ℝ)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      _ = (N : ℝ) / 3 := by field_simp
  have hN_ge : 2 * W * R - 1 ≤ (N : ℝ) := by linarith [(abs_le.mp hN_approx).1]
  have hsum_lb : W * R / 4 ≤ ∑ j ∈ Finset.range (N + 1), Real.sin (k * (j : ℝ) + θ) ^ 2 := by
    rw [hlag]
    linarith
  have hc_sq_le : c ^ 2 ≤ 4 / (W * R) := by
    have hmul : c ^ 2 * (W * R / 4) ≤ 1 := by
      calc c ^ 2 * (W * R / 4)
          ≤ c ^ 2 * (∑ j ∈ Finset.range (N + 1), Real.sin (k * (j : ℝ) + θ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_lb (sq_nonneg c)
        _ = 1 := hnorm
    rw [le_div_iff₀ hWRpos]
    linarith
  have hc_abs : |c| ≤ 2 / Real.sqrt (W * R) := by
    have hsq : |c| ^ 2 ≤ (2 / Real.sqrt (W * R)) ^ 2 := by
      rw [sq_abs, div_pow, Real.sq_sqrt (le_of_lt hWRpos)]
      norm_num
      exact hc_sq_le
    have hrhs : 0 ≤ 2 / Real.sqrt (W * R) := by positivity
    nlinarith [abs_nonneg c]
  refine ⟨hc_abs, ?_, ?_⟩
  · intro j
    rw [abs_mul]
    calc |c| * |Real.sin (k * (j : ℝ) + θ)|
        ≤ |c| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg c)
      _ = |c| := mul_one _
      _ ≤ 2 / Real.sqrt (W * R) := hc_abs
  · intro j hj
    rw [← mul_sub, abs_mul]
    have hlip : |Real.sin (k * (j : ℝ) + θ) - Real.sin (k * ((j - 1 : ℕ) : ℝ) + θ)| ≤ |k| := by
      have h1 := Real.abs_sin_sub_sin_le (k * (j : ℝ) + θ) (k * ((j - 1 : ℕ) : ℝ) + θ)
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj]; simp
      rw [hcast] at h1
      have hdiff : k * (j : ℝ) + θ - (k * ((j : ℝ) - 1) + θ) = k := by ring
      rw [hdiff] at h1
      simpa [hcast] using h1
    calc |c| * |Real.sin (k * (j : ℝ) + θ) - Real.sin (k * ((j - 1 : ℕ) : ℝ) + θ)|
        ≤ (2 / Real.sqrt (W * R)) * |k| :=
          mul_le_mul hc_abs hlip (abs_nonneg _) (by positivity)
      _ = 2 * |k| / Real.sqrt (W * R) := by ring

/-- Strict absence of boundary zero modes: `cosh γ = cosh a + 2 sin²(k/2)` with `a > 0, k ∈ (0, π)`
implies `γ > a`. -/
theorem gamma_gt_of_cosh_eq {γ a k : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a)
    (hk0 : 0 < k) (hkpi : k < Real.pi)
    (hcosh : Real.cosh γ = Real.cosh a + 2 * Real.sin (k / 2) ^ 2) :
    a < γ := by
  have hsin_pos : 0 < Real.sin (k / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hlt : Real.cosh a < Real.cosh γ := by nlinarith [sq_pos_of_pos hsin_pos]
  by_contra hle
  push_neg at hle
  have hmono : Real.cosh γ ≤ Real.cosh a := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hγ, abs_of_pos ha]
    exact hle
  linarith

/-- Convexity lower bound for `cosh`: for `a > 0` and `δ ≥ 0`,
`cosh (a + δ) - cosh a ≥ a * δ`. -/
theorem cosh_add_sub_cosh_ge {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    a * δ ≤ Real.cosh (a + δ) - Real.cosh a := by
  have hsinh_ge : a ≤ Real.sinh a := by
    have hdiff : ∀ x ∈ Set.Icc (0 : ℝ) a, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh x - 1) x :=
      fun x _ => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hmono : MonotoneOn (fun t => Real.sinh t - t) (Set.Icc 0 a) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
        (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hdiff x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdiff x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          exact sub_nonneg.mpr (Real.one_le_cosh x))
    have h0a : Real.sinh 0 - 0 ≤ Real.sinh a - a :=
      hmono ⟨le_rfl, le_of_lt ha⟩ ⟨le_of_lt ha, le_rfl⟩ (le_of_lt ha)
    rw [Real.sinh_zero] at h0a
    linarith
  have hdiff2 : ∀ x ∈ Set.Icc a (a + δ),
      HasDerivAt (fun t => Real.cosh t - a * t) (Real.sinh x - a) x :=
    fun x _ => (Real.hasDerivAt_cosh x).sub (by simpa using (hasDerivAt_id x).const_mul a)
  have hmono2 : MonotoneOn (fun t => Real.cosh t - a * t) (Set.Icc a (a + δ)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a (a + δ))
      (fun x hx => (hdiff2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (hdiff2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hdiff2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
        have hsinh_mono : Real.sinh a ≤ Real.sinh x := Real.sinh_le_sinh.mpr (le_of_lt hx.1)
        linarith)
  have := hmono2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp only at this
  nlinarith

/-- Dispersion upper bound (Lemma 4.1(ii)): if `cosh γ < cosh a + e` (`a > 0, e > 0, γ ≥ 0`),
then `γ < a + e / a`. -/
theorem gamma_lt_of_cosh_lt {γ a e : ℝ} (hγ : 0 ≤ γ) (ha : 0 < a) (he : 0 < e)
    (hlt : Real.cosh γ < Real.cosh a + e) :
    γ < a + e / a := by
  by_contra hge
  push_neg at hge
  have hδ : 0 ≤ γ - a := by
    have : 0 < e / a := div_pos he ha
    linarith
  have hconv := cosh_add_sub_cosh_ge ha hδ
  rw [add_sub_cancel] at hconv
  have hmul : e ≤ a * (γ - a) := by
    have := mul_le_mul_of_nonneg_left (show e / a ≤ γ - a by linarith) (le_of_lt ha)
    rwa [mul_div_cancel₀ _ (ne_of_gt ha)] at this
  linarith

/-- Lower dispersion bound (Lemma 4.1(i)): if `cosh γ ≤ 4`, `0 ≤ γ`, and
`cosh γ ≥ 1 + 2 sin²(k/2)` with `k ∈ [0, π]`, then `γ ≥ k / π`. -/
theorem gamma_ge_k_div_pi {γ k : ℝ} (hγ : 0 ≤ γ) (hk0 : 0 ≤ k) (hkpi : k ≤ Real.pi)
    (hupper : Real.cosh γ ≤ 4)
    (hlower : 1 + 2 * Real.sin (k / 2) ^ 2 ≤ Real.cosh γ) :
    k / Real.pi ≤ γ := by
  -- First show `cosh γ - 1 ≤ 2 γ²` for `γ ≥ 0` with `cosh γ ≤ 4` (since `cosh γ ≤ 4 ⇒ γ ≤ 3`,
  -- and on `[0, 3]`, `(2 x² + 1 - cosh x)'' = 4 - cosh x ≥ 0`!)
  have hquad : Real.cosh γ - 1 ≤ 2 * γ ^ 2 := by
    have hdiff2 : ∀ x ∈ Set.Icc (0 : ℝ) γ,
        HasDerivAt (fun t => 4 * t - Real.sinh t) (4 - Real.cosh x) x :=
      fun x _ => HasDerivAt.sub (by simpa using (hasDerivAt_id x).const_mul (4 : ℝ))
        (Real.hasDerivAt_sinh x)
    have hcosh_le : ∀ x ∈ Set.Icc (0 : ℝ) γ, Real.cosh x ≤ 4 := fun x hx => by
      have h1 : Real.cosh x ≤ Real.cosh γ := by
        rw [Real.cosh_le_cosh, abs_of_nonneg hx.1, abs_of_nonneg hγ]; exact hx.2
      exact h1.trans hupper
    have hmono1 : MonotoneOn (fun t => 4 * t - Real.sinh t) (Set.Icc 0 γ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 γ)
        (fun x hx => (hdiff2 x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hdiff2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdiff2 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          linarith [hcosh_le x ⟨le_of_lt hx.1, le_of_lt hx.2⟩])
    have hdiff1 : ∀ x ∈ Set.Icc (0 : ℝ) γ,
        HasDerivAt (fun t => 2 * t ^ 2 + 1 - Real.cosh t) (4 * x - Real.sinh x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + 1) (4 * x) x := by
        have h := ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).add_const (1 : ℝ)
        refine h.congr_deriv ?_
        simp; ring
      exact h1.sub (Real.hasDerivAt_cosh x)
    have hmono2 : MonotoneOn (fun t => 2 * t ^ 2 + 1 - Real.cosh t) (Set.Icc 0 γ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 γ)
        (fun x hx => (hdiff1 x hx).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hdiff1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hdiff1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
          have := hmono1 ⟨le_rfl, hγ⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
          simpa using this)
    have := hmono2 ⟨le_rfl, hγ⟩ ⟨hγ, le_rfl⟩ hγ
    simp at this
    linarith
  have hsin_lb : (k / Real.pi) ≤ Real.sin (k / 2) := by
    have h := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ k / 2) (by linarith : k / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (k / 2) = k / Real.pi := by field_simp [ne_of_gt Real.pi_pos]
    linarith
  have hsq : (k / Real.pi) ^ 2 ≤ γ ^ 2 := by
    have h1 : 2 * (k / Real.pi) ^ 2 ≤ 2 * Real.sin (k / 2) ^ 2 := by
      have : (k / Real.pi) ^ 2 ≤ Real.sin (k / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      linarith
    linarith
  have hpi_pos : 0 ≤ k / Real.pi := by positivity
  nlinarith

end IsingParticleCounting.Proofs
