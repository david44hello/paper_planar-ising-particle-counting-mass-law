-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorInfinite
public import IsingParticleCounting.Proofs.SeparatorRate
public import IsingParticleCounting.Proofs.SeparatorScalar

@[expose] public section

/-!
# Uniform mixing with a rate that does not depend on the field

Let `μ` be a law with the lattice condition, the Markov property and bounded local cross ratios. If the two-patch bound decays with
the rate `7` and the bound for one patch against all other spins decays with a rate proportional to `u`, then at distances
`d ≥ C a_u(p)` the ratio bound holds with a rate that does not depend on `u` (`ratioMixing_of_start`). The first step is the bound
for one patch with such a rate (`patchRatio_of_start`).
-/

open MeasureTheory

namespace IsingParticleCounting

/-- A set `U` with a small cross ratio against every finite part of `V` satisfies the ratio bound for all events of the spins
on `V`. -/
theorem FKGLaw.ratio_of_Gam_le {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) (m : S → Bool) (U : Finset S)
    (V : Set S) {G : ℝ} (hG1 : G ≤ 1) (hUV : ∀ x ∈ U, x ∉ V)
    (hG : ∀ V' : Finset S, (V' : Set S) ⊆ V → Gam μ ∅ m U V' ≤ G) (ξ : S → Bool) {A : Set (S → Bool)}
    (hA : MeasurableSet[spinAlg V] A) :
    |μ.real (cyl U ξ ∩ A) - μ.real (cyl U ξ) * μ.real A| ≤ 2 * G * (μ.real (cyl U ξ) * μ.real A) := by
  have := h.prob
  refine ratio_of_finite (measurableSet_cyl U ξ) V (fun V' hV' ζ => ?_) hA
  have hdis : Disjoint U V' := Finset.disjoint_left.2 fun x hx hx' => hUV x hx (hV' hx')
  have e : μ.real (cyl U ξ ∩ cyl V' ζ) = cpr μ ∅ m (U ∪ V') (U.piecewise ξ ζ) := by
    rw [h.cpr_empty, pr, cyl_union, Finset.sdiff_eq_self_of_disjoint hdis.symm]
  have hU : μ.real (cyl U ξ) = cpr μ ∅ m U ξ := by rw [h.cpr_empty, pr]
  have hV : μ.real (cyl V' ζ) = cpr μ ∅ m V' ζ := by rw [h.cpr_empty, pr]
  obtain ⟨h1, h2⟩ := h.density_bounds ∅ m hdis ξ ζ
  rw [← e, ← hU, ← hV] at h1 h2
  set q := μ.real (cyl U ξ) * μ.real (cyl V' ζ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hg0 := h.Gam_nonneg ∅ m U V'
  have hg := hG V' hV'
  set g := Gam μ ∅ m U V'
  have h3 := abs_le.1 (Real.abs_exp_sub_one_le (x := g) (by rw [abs_of_nonneg hg0]; linarith))
  have h4 := Real.add_one_le_exp (-g)
  rw [abs_of_nonneg hg0] at h3
  have h5 : Real.exp g * q ≤ (1 + 2 * G) * q := mul_le_mul_of_nonneg_right (by linarith [h3.2]) hq0
  have h6 : (1 - 2 * G) * q ≤ Real.exp (-g) * q := mul_le_mul_of_nonneg_right (by linarith) hq0
  rw [abs_le]
  constructor <;> linarith

/-- **A rate for one patch that does not depend on the field**: `Y(s) ≤ 20 C₁ e^{-s}` for `s ≥ A u^(-21/20)`. -/
theorem patchRatio_of_start (C₀ C₁ c₁ : ℝ) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) :
    ∃ A : ℝ, 60 ≤ A ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ R : ℕ, 1 ≤ R → ∀ μ : Measure Config,
      FKGLaw μ → MarkovLaw μ → LocalBound C₀ R μ →
      (∀ s : ℝ, 1 ≤ s → TwoPatchRatio R μ s (C₁ * Real.exp (-7 * s))) →
      (∀ s : ℝ, 1 ≤ s → PatchRatio R μ s (C₁ * Real.exp (-c₁ * u * s))) →
      ∀ s : ℝ, A * u ^ (-(21 / 20 : ℝ)) ≤ s → PatchRatio R μ s (20 * C₁ * Real.exp (-s)) := by
  obtain ⟨A, hA60, hA⟩ := exists_cube_mul_exp_le (1200 * Real.exp C₀ * C₁) (c₁ / 18) (by positivity) (by positivity)
  refine ⟨A, hA60, fun u hu hu1 R hR μ h hM hL hK hY s hs => ?_⟩
  have hw : 1 ≤ u ^ (-(21 / 20 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have hs60 : 60 ≤ s := by
    have := le_mul_of_one_le_right (by linarith : 0 ≤ A) hw
    linarith
  have hcube := hA u hu hu1 s hs
  have hsmall : 1200 * Real.exp C₀ * s ^ 3 * (C₁ * Real.exp (-c₁ * u * (s / 18))) ≤ 1 / 4 := by
    have e : -c₁ * u * (s / 18) = -(c₁ / 18) * u * s := by ring
    rw [e]
    refine le_trans (le_of_eq ?_) hcube
    ring
  have key := h.patchRatio_improve hM hL hR hs60 (hY (s / 18) (by linarith)) (hK (s / 3) (by linarith)) hsmall
  intro U V hU hUV b c
  refine (key U V hU hUV b c).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _)))
  have h1 := mul_le_mul_of_nonneg_left (mul_exp_le_exp_neg (by linarith : 0 ≤ s)) (by positivity : 0 ≤ 20 * C₁)
  refine le_trans (le_of_eq ?_) h1
  ring

/-- **Uniform mixing.** Suppose that the two-patch bound decays like `C₁ e^{-7s}`, and that the bound for one patch and any other set
decays like `C₁ e^{-c₁us}`. Then the ratio bound holds at all distances `d ≥ C a_u(p)` with the relative error `C e^{-cd}`, where
the constants `C` and `c` do not depend on `u`, on the scale `R`, or on the law. -/
theorem ratioMixing_of_start (C₀ C₁ c₁ : ℝ) (_hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) :
    ∃ (C c : ℝ) (R₁ : ℕ), 0 < C ∧ 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ R : ℕ, R₁ ≤ R → ∀ μ : Measure Config,
      FKGLaw μ → MarkovLaw μ → LocalBound C₀ R μ →
      (∀ s : ℝ, 1 ≤ s → TwoPatchRatio R μ s (C₁ * Real.exp (-7 * s))) →
      (∀ s : ℝ, 1 ≤ s → PatchRatio R μ s (C₁ * Real.exp (-c₁ * u * s))) →
      RatioMixingOf μ C c u R := by
  obtain ⟨A, hA60, hA⟩ := patchRatio_of_start C₀ C₁ c₁ hC₁ hc₁
  set C₃ : ℝ := 2880 * Real.exp C₀ * C₁ with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  set D : ℝ := 6 * A + 1152 * C₃ + 48 with hD
  have hD0 : 0 < D := by linarith
  refine ⟨D, 1 / 12, 1, hD0, by norm_num, fun u hu hu1 R hR μ h hM hL hK hY => ?_⟩
  have hrate := hA u hu hu1 R hR μ h hM hL hK hY
  intro p U V d hU hd hUV ξ E hE
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ha := one_le_aU hu hu1 hp
  have hDd : D ≤ d := (le_mul_of_one_le_right hD0.le ha).trans hd
  obtain ⟨hs1, hs2⟩ := sq_mul_exp_le (D := D) hC₃0 (by linarith) (by linarith) hu hu1 hp hd
  -- the rate at the distance `d / 6`
  have hd6 : A * u ^ (-(21 / 20 : ℝ)) ≤ d / 6 := by
    have h1 : 0 ≤ u ^ (-(21 / 20 : ℝ)) := Real.rpow_nonneg hu.le _
    have h2 : 0 ≤ Real.log (2 + (p : ℝ)) := Real.log_nonneg (by linarith)
    have h3 : 6 * A * u ^ (-(21 / 20 : ℝ)) ≤ D * aU u p :=
      mul_le_mul (by linarith) (by rw [aU]; linarith) h1 hD0.le
    linarith
  have e : 144 * Real.exp C₀ * (p : ℝ) ^ 2 * d * (20 * C₁ * Real.exp (-(d / 6))) =
      C₃ * (p : ℝ) ^ 2 * d * Real.exp (-(d / 6)) := by rw [hC₃]; ring
  have hG : ∀ V' : Finset Site, (V' : Set Site) ⊆ V → Gam μ ∅ ξ U V' ≤ 24 * C₃ * Real.exp (-(1 / 12) * d) := by
    intro V' hV'
    have h1 := h.mix_many hM hL hR (N := ∅) (V := V') (by linarith : 20 ≤ d) hU
      (fun x hx y hy => hUV x hx y (hV' hy)) (Finset.empty_subset _) ξ (hrate (d / 6) hd6) (by rw [e]; exact hs1.trans hs2)
    rw [e] at h1
    exact h1.trans hs1
  have key := h.ratio_of_Gam_le ξ U V (by linarith) (fun x hx hx' => by
    have := hUV x hx x hx'
    rw [siteDist_self] at this
    linarith) hG ξ hE
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h1 : 48 * C₃ * Real.exp (-(1 / 12) * d) ≤ D * Real.exp (-(1 / 12) * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  linarith

end IsingParticleCounting
