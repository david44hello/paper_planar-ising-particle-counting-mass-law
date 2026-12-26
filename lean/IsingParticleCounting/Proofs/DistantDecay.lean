-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.DistantPatch

@[expose] public section

/-!
# From the starting bound to exponential decay with a rate proportional to the field

`patchRatio_decay`: suppose `Y(s) ≤ C / (u s)²` for `s ≥ s₀`, and that two unit patches at distance `s` have the relative error
`C₁ e^{-7s}`. Then `Y(s) ≤ C' e^{-c u s}` for `s ≥ 1`. The recursion `Y(s) ≤ G e^{-s} + G Y(s/2 - 1)²` is iterated from `s = M / u` on.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config} {R : ℕ}

theorem PatchRatio.mono_dist {s s' y : ℝ} (h : PatchRatio R μ s y) (hs : s ≤ s') : PatchRatio R μ s' y := fun U V hU hUV b c =>
  h U V hU (fun x hx z hz => hs.trans (hUV x hx z hz)) b c

/-- The bound for all distances at least one half. -/
theorem LocalBound.patchRatio {C₀ : ℝ} (hL : LocalBound C₀ R μ) (h : FKGLaw μ) (hR : 1 ≤ R) {s : ℝ} (hs : 1 / 2 ≤ s) :
    PatchRatio R μ s (Real.exp C₀) := by
  intro U V hU hUV b c
  have hd : Disjoint U V := hUV.disjoint (by linarith)
  have hG := hL.patch hR ∅ (fun _ => true) hU hs hUV
  have hG0 := h.Gam_nonneg ∅ (fun _ => true) U V
  obtain ⟨_, h2⟩ := h.density_bounds ∅ (fun _ => true) hd (fun _ => b) fun _ => c
  rw [h.cpr_empty, h.cpr_empty, h.cpr_empty] at h2
  have hp := mul_pos (h.pos U fun _ => b) (h.pos V fun _ => c)
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hG) hp.le
  have h4 : 1 ≤ Real.exp C₀ := Real.one_le_exp (hG0.trans hG)
  have h5 := (h.pos (U ∪ V) (two U b c)).le
  change pr μ (U ∪ V) (two U b c) ≤ _ at h2
  rw [abs_le]
  constructor
  · nlinarith
  · linarith

/-- The recursion with `r = s / 2 - 1`. -/
theorem FKGLaw.patchRatio_half (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ C₁ : ℝ} (hL : LocalBound C₀ R μ) (hR : 1 ≤ R)
    (hK : ∀ s : ℝ, 1 ≤ s → TwoPatchRatio R μ s (C₁ * Real.exp (-7 * s))) {s y : ℝ} (hs : 4 ≤ s) (hY : PatchRatio R μ (s / 2 - 1) y) :
    PatchRatio R μ s (224 * Real.exp C₀ * (1 + |C₁| * Real.exp 5) * (Real.exp (-s) + y ^ 2)) := by
  have hr : 1 ≤ s / 2 - 1 := by linarith
  have e1 : s - (s / 2 - 1) - 2 = s / 2 - 1 := by ring
  have h1 := h.patchRatio_step (s := s) (y' := y) hM hL hR hr (by linarith) hY (by rw [e1]; exact hY) (hK _ hr)
  refine h1.mono ?_
  set r := s / 2 - 1 with hrdef
  have h2 : r * Real.exp r * (C₁ * Real.exp (-7 * r)) ≤ |C₁| * Real.exp 5 * Real.exp (-s) := by
    have h3 : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have h4 : r * Real.exp r * (C₁ * Real.exp (-7 * r)) ≤ Real.exp r * Real.exp r * (|C₁| * Real.exp (-7 * r)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity))
    refine h4.trans ?_
    have e2 : Real.exp r * Real.exp r * (|C₁| * Real.exp (-7 * r)) = |C₁| * Real.exp (-5 * r) := by
      rw [show Real.exp r * Real.exp r * (|C₁| * Real.exp (-7 * r)) = |C₁| * (Real.exp r * Real.exp r * Real.exp (-7 * r)) by ring,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [e2, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    rw [hrdef]; linarith
  have h5 : 0 < Real.exp (-s) := Real.exp_pos _
  have h6 : 0 ≤ |C₁| * Real.exp 5 := by positivity
  rw [mul_assoc (224 * Real.exp C₀)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg y]

/-- **Exponential decay with a rate proportional to the field.** -/
theorem patchRatio_decay (C₀ C₁ C s₀ : ℝ) (hC : 0 ≤ C) (hs₀ : 1 ≤ s₀) :
    ∃ C' c : ℝ, 0 < C' ∧ 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ R : ℕ, 1 ≤ R → ∀ μ : Measure Config, FKGLaw μ → MarkovLaw μ →
      LocalBound C₀ R μ → (∀ s : ℝ, 1 ≤ s → TwoPatchRatio R μ s (C₁ * Real.exp (-7 * s))) →
      (∀ s : ℝ, s₀ ≤ s → PatchRatio R μ s (C / (u * s) ^ 2)) →
      ∀ s : ℝ, 1 ≤ s → PatchRatio R μ s (C' * Real.exp (-c * u * s)) := by
  set G : ℝ := 224 * Real.exp C₀ * (1 + |C₁| * Real.exp 5) + 1 with hG
  have hG1 : 1 ≤ G := by rw [hG]; have : 0 ≤ 224 * Real.exp C₀ * (1 + |C₁| * Real.exp 5) := by positivity
                         linarith
  have hG0 : 0 < G := by linarith
  set M : ℝ := s₀ + 8 * G ^ 2 + 8 * G * C + 1 with hM
  have hGC : 0 ≤ 8 * G * C := by positivity
  have hG2 : 0 ≤ 8 * G ^ 2 := by positivity
  have hM1 : 1 ≤ M := by linarith
  set c : ℝ := 1 / (4 * M + 4) with hc
  have hc0 : 0 < c := by positivity
  have hcM : c * (2 * M + 2) = 1 / 2 := by rw [hc]; field_simp; ring
  have hc8 : c ≤ 1 / 8 := by rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨Real.exp C₀ * Real.exp (c * M) + 1, c, by positivity, hc0, fun u hu hu1 R hR μ h hMk hL hK hstart s hs => ?_⟩
  set s₁ : ℝ := M / u with hs₁
  have hMs : M ≤ s₁ := by rw [hs₁, le_div_iff₀ hu]; nlinarith
  have hus₁ : u * s₁ = M := by rw [hs₁]; field_simp
  have key : ∀ k : ℕ, ∀ s : ℝ, s₁ ≤ s → s ≤ 2 * s₁ + 2 + k → PatchRatio R μ s (1 / (4 * G) * Real.exp (-c * u * s)) := by
    intro k
    induction k with
    | zero =>
      intro s hs1 hs2
      rw [Nat.cast_zero, add_zero] at hs2
      refine (hstart s (by linarith)).mono ?_
      have h1 : M ≤ u * s := by rw [← hus₁]; exact mul_le_mul_of_nonneg_left hs1 hu.le
      have h2 : C / (u * s) ^ 2 ≤ 1 / (8 * G) := by
        rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
        have h3 : M ≤ (u * s) ^ 2 := by nlinarith
        nlinarith
      have h3 : 1 / 2 ≤ Real.exp (-c * u * s) := by
        have h4 : c * (u * s) ≤ 1 / 2 := by
          rw [← hcM]
          refine mul_le_mul_of_nonneg_left ?_ hc0.le
          have := mul_le_mul_of_nonneg_left hs2 hu.le
          nlinarith
        have h5 := Real.add_one_le_exp (-c * u * s)
        linarith
      refine h2.trans ?_
      calc 1 / (8 * G) = 1 / (4 * G) * (1 / 2) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    | succ k ih =>
      intro s hs1 hs2
      push_cast at hs2
      by_cases hle : s ≤ 2 * s₁ + 2 + k
      · exact ih s hs1 hle
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hgt : 2 * s₁ + 2 < s := by linarith [not_le.1 hle]
      refine (h.patchRatio_half hMk hL hR hK (by linarith) (ih (s / 2 - 1) (by linarith) (by linarith))).mono ?_
      set E := Real.exp (-c * u * s) with hE
      have hE0 : 0 < E := Real.exp_pos _
      have h1 : (1 / (4 * G) * Real.exp (-c * u * (s / 2 - 1))) ^ 2 ≤ 1 / (8 * G ^ 2) * E := by
        have h2 : Real.exp (-c * u * (s / 2 - 1)) ^ 2 = E * Real.exp (2 * c * u) := by
          rw [← Real.exp_natCast_mul, hE, ← Real.exp_add]; congr 1; push_cast; ring
        have h3 : Real.exp (2 * c * u) ≤ 2 := by
          have h4 : 2 * c * u ≤ 1 / 4 := by nlinarith
          have h5 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
          have h6 := Real.exp_le_exp.2 h4
          norm_num at h5
          linarith
        rw [mul_pow, h2]
        calc (1 / (4 * G)) ^ 2 * (E * Real.exp (2 * c * u)) ≤ (1 / (4 * G)) ^ 2 * (E * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hE0.le) (by positivity)
          _ = _ := by field_simp; norm_num
      have h2 : Real.exp (-s) ≤ 1 / (8 * G ^ 2) * E := by
        have h3 : 8 * G ^ 2 ≤ Real.exp (s / 2) := by
          have := Real.add_one_le_exp (s / 2)
          linarith
        have h4 : Real.exp (-s) ≤ Real.exp (-(s / 2)) * E := by
          rw [hE, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h6 : c * u * s ≤ 1 / 2 * s := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
          linarith
        have h5 : Real.exp (-(s / 2)) ≤ 1 / (8 * G ^ 2) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) h3
        exact h4.trans (mul_le_mul_of_nonneg_right h5 hE0.le)
      have h3 : 224 * Real.exp C₀ * (1 + |C₁| * Real.exp 5) ≤ G := by linarith
      calc _ ≤ G * (1 / (8 * G ^ 2) * E + 1 / (8 * G ^ 2) * E) :=
            mul_le_mul h3 (add_le_add h2 h1) (by positivity) hG0.le
        _ = _ := by field_simp; norm_num
  by_cases hle : s₁ ≤ s
  · obtain ⟨k, hk⟩ := exists_nat_ge (s - (2 * s₁ + 2))
    refine (key k s hle (by linarith)).mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h1 : 1 / (4 * G) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : 0 < Real.exp C₀ * Real.exp (c * M) := by positivity
    linarith
  · refine (hL.patchRatio h hR (by linarith)).mono ?_
    have h1 : u * s ≤ M := by rw [← hus₁]; exact mul_le_mul_of_nonneg_left (not_le.1 hle).le hu.le
    have h2 : 1 ≤ Real.exp (c * M) * Real.exp (-c * u * s) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have := mul_le_mul_of_nonneg_left h1 hc0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos C₀).le
    have h4 := (Real.exp_pos (-c * u * s)).le
    nlinarith

end IsingParticleCounting
