-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Airy.Properties
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Strict Positivity of `Ai(x)` on `(-z₁, ∞)` via Macdonald Integral Representation

Proves the Macdonald `K_{1/3}` / `K_{2/3}` integral representations of `airyAi` and `airyAi'`
on `(0, ∞)` directly from elementary calculus and Euler's Gamma reflection formula:
1. `macdonaldK ν z := ∫ t in Set.Ioi 0, exp (-z * cosh t) * cosh (ν * t)` is positive and
   differentiable in `z > 0`, obeying `K'(ν, z) + (ν / z) K(ν, z) = -K(1 - ν, z)` by a single
   integration by parts.
2. `airyK x := (1 / (π √3)) * √x * K(1/3, (2/3) x^{3/2})` satisfies `airyK''(x) = x * airyK(x)`
   on `(0, ∞)` with `airyK(0⁺) = airyC1` and `airyK'(0⁺) = -airyC2` via dominated convergence and
   `Γ(1/3) Γ(2/3) = 2π / √3`.
3. Wronskian uniqueness on `(0, ∞)` yields `airyAi x = airyK x > 0` and `airyAi' x = airyK' x < 0`
   for all `x > 0`, hence **`0 < airyAi x` for all `x > -airyFirstZero`**.
-/

namespace IsingParticleCounting.Proofs

open IsingParticleCounting MeasureTheory Filter
open scoped Topology Real

/-- Macdonald modified Bessel function of the second kind (integral representation):
`K_ν(z) = ∫_0^∞ exp(-z cosh t) cosh(ν t) dt`. -/
noncomputable def macdonaldK (ν z : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)

/-- Elementary domination: for every `z > 0` and `c ≥ 0`, there is `C > 0` with
`exp (-z * cosh t) * exp (c * t) ≤ C * exp (-t)` for all `t : ℝ`. -/
theorem exp_neg_mul_cosh_mul_exp_le {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    ∃ C > 0, ∀ t : ℝ, Real.exp (-z * Real.cosh t) * Real.exp (c * t) ≤ C * Real.exp (-t) := by
  let a : ℝ := 2 * (c + 1) / z
  have ha : 0 < a := by positivity
  let t0 : ℝ := Real.log a
  refine ⟨Real.exp ((c + 1) * (t0 - 1)), Real.exp_pos _, fun t => ?_⟩
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlin : 1 + (t - t0) ≤ Real.exp (t - t0) := by linarith [Real.add_one_le_exp (t - t0)]
  have hexp_t : a * (1 + (t - t0)) ≤ Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_left hlin ha.le
    have heq : a * Real.exp (t - t0) = Real.exp t := by
      rw [← Real.exp_log ha, ← Real.exp_add]
      congr 1; dsimp only [t0]; ring
    linarith
  have hcosh_ge : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-t) := Real.exp_pos _
    linarith
  have hz_cosh : (c + 1) * (1 + (t - t0)) ≤ z * Real.cosh t := by
    have h1 : (z / 2) * (a * (1 + (t - t0))) = (c + 1) * (1 + (t - t0)) := by
      dsimp only [a]; field_simp [hz.ne']
    have h2 : (z / 2) * (a * (1 + (t - t0))) ≤ (z / 2) * Real.exp t :=
      mul_le_mul_of_nonneg_left hexp_t (by positivity)
    have h3 : (z / 2) * Real.exp t ≤ z * Real.cosh t := by
      have : (z / 2) * Real.exp t = z * (Real.exp t / 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcosh_ge hz.le
    linarith
  linarith

theorem integrableOn_exp_neg_mul_cosh_mul_exp {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (c * t))
      (Set.Ioi 0) volume := by
  obtain ⟨C, _, hC⟩ := exp_neg_mul_cosh_mul_exp_le hz hc
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (-t)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp ((-1 : ℝ) * t)) (Set.Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    have h2 : (fun t : ℝ => C * Real.exp (-t)) = fun t : ℝ => C * Real.exp ((-1 : ℝ) * t) := by
      funext t; congr 1; congr 1; ring
    rw [h2]
    exact h1.const_mul C
  have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (c * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC t

theorem tendsto_exp_neg_mul_cosh_mul_exp {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    Tendsto (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (c * t)) atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exp_neg_mul_cosh_mul_exp_le hz hc
  refine squeeze_zero (fun t => by positivity) hC ?_
  simpa [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C

theorem cosh_le_exp_abs_mul {a t : ℝ} (ht : 0 ≤ t) :
    Real.cosh (a * t) ≤ Real.exp (|a| * t) := by
  rw [Real.cosh_eq]
  have h1 : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) ht
  have h2 : -(a * t) ≤ |a| * t := by
    have : -a ≤ |a| := neg_le_abs a
    have := mul_le_mul_of_nonneg_right this ht
    linarith
  have e1 := Real.exp_le_exp.mpr h1
  have e2 := Real.exp_le_exp.mpr h2
  linarith

theorem abs_sinh_le_exp_abs_mul {a t : ℝ} (ht : 0 ≤ t) :
    |Real.sinh (a * t)| ≤ Real.exp (|a| * t) := by
  rw [Real.sinh_eq, abs_le]
  have h1 : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) ht
  have h2 : -(a * t) ≤ |a| * t := by
    have := mul_le_mul_of_nonneg_right (neg_le_abs a) ht
    linarith
  have e1 := Real.exp_le_exp.mpr h1
  have e2 := Real.exp_le_exp.mpr h2
  have p1 : 0 < Real.exp (a * t) := Real.exp_pos _
  have p2 : 0 < Real.exp (-(a * t)) := Real.exp_pos _
  constructor <;> linarith

theorem integrableOn_macdonaldK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.cosh (ν * t))
      (Set.Ioi 0) volume := by
  have hdom := integrableOn_exp_neg_mul_cosh_mul_exp hz (abs_nonneg ν)
  have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)) :=
    (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
  exact mul_le_mul_of_nonneg_left (cosh_le_exp_abs_mul ht.le) (Real.exp_pos _).le

theorem macdonaldK_pos (ν : ℝ) {z : ℝ} (hz : 0 < z) : 0 < macdonaldK ν z := by
  unfold macdonaldK
  have hint := integrableOn_macdonaldK ν hz
  have hsub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
  have hmono1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-z * Real.cosh t) * Real.cosh (ν * t) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh (ν * t) := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards with t
    exact mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le
  have hconst_int : IntegrableOn (fun _ : ℝ => Real.exp (-z * Real.cosh 1))
      (Set.Ioc (0 : ℝ) 1) volume := integrableOn_const (by simp)
  have hmono2 : ∫ _ in Set.Ioc (0 : ℝ) 1, Real.exp (-z * Real.cosh 1) ≤
      ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-z * Real.cosh t) * Real.cosh (ν * t) := by
    refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Ioc fun t ht => ?_
    have hcosh_le : Real.cosh t ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_pos ht.1, abs_of_pos zero_lt_one]
      exact ht.2
    have hexp_ge : Real.exp (-z * Real.cosh 1) ≤ Real.exp (-z * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcosh_ge1 : 1 ≤ Real.cosh (ν * t) := Real.one_le_cosh (ν * t)
    calc Real.exp (-z * Real.cosh 1) = Real.exp (-z * Real.cosh 1) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-z * Real.cosh t) * Real.cosh (ν * t) :=
          mul_le_mul hexp_ge hcosh_ge1 zero_le_one (Real.exp_pos _).le
  have hval : ∫ _ in Set.Ioc (0 : ℝ) 1, Real.exp (-z * Real.cosh 1) =
      Real.exp (-z * Real.cosh 1) := by
    simp
  have hpos : 0 < Real.exp (-z * Real.cosh 1) := Real.exp_pos _
  linarith

/-- Differentiating `macdonaldK ν` under the integral sign on `(0, ∞)`. -/
theorem hasDerivAt_macdonaldK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (macdonaldK ν)
      (-∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)) z := by
  let F : ℝ → ℝ → ℝ := fun w t => Real.exp (-w * Real.cosh t) * Real.cosh (ν * t)
  let F' : ℝ → ℝ → ℝ := fun w t => -(Real.exp (-w * Real.cosh t) * Real.cosh t * Real.cosh (ν * t))
  let bound : ℝ → ℝ := fun t => Real.exp (-(z / 2) * Real.cosh t) * Real.exp ((1 + |ν|) * t)
  have hball : Metric.ball z (z / 2) ∈ nhds z := Metric.ball_mem_nhds z (half_pos hz)
  have hF_meas : ∀ᶠ w in nhds z, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun w =>
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_macdonaldK ν hz
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
      Real.continuous_cosh).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrableOn_exp_neg_mul_cosh_mul_exp (half_pos hz) (by positivity)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z (z / 2), ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
    have hw_ge : z / 2 ≤ w := by linarith
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)
      (Real.cosh_pos _).le)]
    have hexp_le : Real.exp (-w * Real.cosh t) ≤ Real.exp (-(z / 2) * Real.cosh t) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.cosh_pos t])
    have hc1 : Real.cosh t ≤ Real.exp t := by
      simpa [one_mul, abs_one] using cosh_le_exp_abs_mul (a := 1) ht.le
    have hc2 : Real.cosh (ν * t) ≤ Real.exp (|ν| * t) := cosh_le_exp_abs_mul ht.le
    have hadd : Real.exp t * Real.exp (|ν| * t) = Real.exp ((1 + |ν|) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-w * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)
        ≤ Real.exp (-(z / 2) * Real.cosh t) * Real.exp t * Real.exp (|ν| * t) :=
          mul_le_mul (mul_le_mul hexp_le hc1 (Real.cosh_pos _).le (Real.exp_pos _).le)
            hc2 (Real.cosh_pos _).le (by positivity)
      _ = Real.exp (-(z / 2) * Real.cosh t) * Real.exp ((1 + |ν|) * t) := by
          rw [mul_assoc, hadd]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ∀ w ∈ Metric.ball z (z / 2), HasDerivAt (F · t) (F' w t) w := by
    filter_upwards with t w _
    have h1 : HasDerivAt (fun u : ℝ => -u * Real.cosh t) (-Real.cosh t) w := by
      simpa using (hasDerivAt_id w).neg.mul_const (Real.cosh t)
    have h2 := (Real.hasDerivAt_exp (-w * Real.cosh t)).comp w h1
    refine (h2.mul_const (Real.cosh (ν * t))).congr_deriv ?_
    dsimp only [F']; ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hint_neg : (∫ t in Set.Ioi (0 : ℝ), F' z t) =
      -(∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh t * Real.cosh (ν * t)) := by
    dsimp only [F']
    exact integral_neg _
  rw [hint_neg] at hd
  exact hd

/-- Single integration-by-parts identity for `macdonaldK`:
`∫_0^∞ exp(-z cosh t) sinh t sinh(ν t) dt = (ν / z) K_ν(z)`. -/
theorem macdonaldK_ibp (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t) =
      (ν / z) * macdonaldK ν z := by
  let G : ℝ → ℝ := fun t => -(1 / z) * Real.exp (-z * Real.cosh t) * Real.sinh (ν * t)
  let g : ℝ → ℝ := fun t =>
    Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t) -
    (ν / z) * (Real.exp (-z * Real.cosh t) * Real.cosh (ν * t))
  have hG_cont : ContinuousAt G 0 :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh))).mul
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousAt
  have hG_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G (g t) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => -z * Real.cosh u) (-z * Real.sinh t) t :=
      (Real.hasDerivAt_cosh t).const_mul (-z)
    have h2 : HasDerivAt (fun u : ℝ => -(1 / z) * Real.exp (-z * Real.cosh u))
        (Real.exp (-z * Real.cosh t) * Real.sinh t) t := by
      refine (((Real.hasDerivAt_exp (-z * Real.cosh t)).comp t h1).const_mul (-(1 / z))).congr_deriv ?_
      field_simp [hz.ne']
    have h3 : HasDerivAt (fun u : ℝ => Real.sinh (ν * u)) (ν * Real.cosh (ν * t)) t := by
      have hm : HasDerivAt (fun u : ℝ => ν * u) ν t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul ν
      refine ((Real.hasDerivAt_sinh (ν * t)).comp t hm).congr_deriv ?_
      ring
    refine (h2.mul h3).congr_deriv ?_
    dsimp only [g]
    field_simp [hz.ne']
    ring
  have hG_tendsto : Tendsto G atTop (nhds 0) := by
    have h0 := (tendsto_exp_neg_mul_cosh_mul_exp hz (abs_nonneg ν)).const_mul (1 / z)
    rw [mul_zero] at h0
    refine squeeze_zero_norm' (a := fun t => (1 / z) * (Real.exp (-z * Real.cosh t) * Real.exp (|ν| * t)))
      ?_ h0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hz),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_sinh_le_exp_abs_mul ht) (Real.exp_pos _).le)
      (one_div_pos.mpr hz).le
  have hint1 : IntegrableOn
      (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))
      (Set.Ioi 0) volume := by
    have hdom := integrableOn_exp_neg_mul_cosh_mul_exp hz (by positivity : (0 : ℝ) ≤ 1 + |ν|)
    have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul Real.continuous_sinh).mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs1 : |Real.sinh t| ≤ Real.exp t := by
      simpa [one_mul, abs_one] using abs_sinh_le_exp_abs_mul (a := 1) ht.le
    have hs2 : |Real.sinh (ν * t)| ≤ Real.exp (|ν| * t) := abs_sinh_le_exp_abs_mul ht.le
    have hadd : Real.exp t * Real.exp (|ν| * t) = Real.exp ((1 + |ν|) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-z * Real.cosh t) * |Real.sinh t| * |Real.sinh (ν * t)|
        ≤ Real.exp (-z * Real.cosh t) * Real.exp t * Real.exp (|ν| * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (Real.exp_pos _).le) hs2 (abs_nonneg _) (by positivity)
      _ = Real.exp (-z * Real.cosh t) * Real.exp ((1 + |ν|) * t) := by rw [mul_assoc, hadd]
  have hint2 : IntegrableOn
      (fun t : ℝ => (ν / z) * (Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)))
      (Set.Ioi 0) volume := (integrableOn_macdonaldK ν hz).const_mul (ν / z)
  have hint_g : IntegrableOn g (Set.Ioi 0) volume := hint1.sub hint2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont.continuousWithinAt hG_deriv hint_g hG_tendsto
  have hG0 : G 0 = 0 := by simp [G]
  rw [hG0, sub_zero] at hftc
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), g t =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) -
      (ν / z) * macdonaldK ν z := by
    dsimp only [g, macdonaldK]
    rw [integral_sub hint1 hint2, integral_const_mul]
  linarith

/-- Key differential recurrence for `macdonaldK`:
`K'(ν, z) = -(ν / z) K_ν(z) - K_{1 - ν}(z)` for all `ν : ℝ` and `z > 0`. -/
theorem hasDerivAt_macdonaldK_recurrence (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (macdonaldK ν) (-(ν / z) * macdonaldK ν z - macdonaldK (1 - ν) z) z := by
  refine (hasDerivAt_macdonaldK ν hz).congr_deriv ?_
  have hident : ∀ t : ℝ,
      Real.exp (-z * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) =
      Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t) +
      Real.exp (-z * Real.cosh t) * Real.cosh ((1 - ν) * t) := fun t => by
    have htrig : Real.cosh t * Real.cosh (ν * t) - Real.sinh t * Real.sinh (ν * t) =
        Real.cosh ((1 - ν) * t) := by
      have h := Real.cosh_sub t (ν * t)
      have harg : t - ν * t = (1 - ν) * t := by ring
      rw [harg] at h
      exact h.symm
    linear_combination Real.exp (-z * Real.cosh t) * htrig
  have hint_sinh : IntegrableOn
      (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t))
      (Set.Ioi 0) volume := by
    have hdom := integrableOn_exp_neg_mul_cosh_mul_exp hz (by positivity : (0 : ℝ) ≤ 1 + |ν|)
    have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.sinh t * Real.sinh (ν * t)) :=
      ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul Real.continuous_sinh).mul
        (Real.continuous_sinh.comp (continuous_const.mul continuous_id))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hs1 : |Real.sinh t| ≤ Real.exp t := by
      simpa [one_mul, abs_one] using abs_sinh_le_exp_abs_mul (a := 1) ht.le
    have hs2 : |Real.sinh (ν * t)| ≤ Real.exp (|ν| * t) := abs_sinh_le_exp_abs_mul ht.le
    have hadd : Real.exp t * Real.exp (|ν| * t) = Real.exp ((1 + |ν|) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-z * Real.cosh t) * |Real.sinh t| * |Real.sinh (ν * t)|
        ≤ Real.exp (-z * Real.cosh t) * Real.exp t * Real.exp (|ν| * t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs1 (Real.exp_pos _).le) hs2 (abs_nonneg _) (by positivity)
      _ = Real.exp (-z * Real.cosh t) * Real.exp ((1 + |ν|) * t) := by rw [mul_assoc, hadd]
  have hint_1m := integrableOn_macdonaldK (1 - ν) hz
  have hsum : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.cosh t * Real.cosh (ν * t) =
      (ν / z) * macdonaldK ν z + macdonaldK (1 - ν) z := by
    simp_rw [hident]
    rw [integral_add hint_sinh hint_1m, macdonaldK_ibp ν hz]
    rfl
  rw [hsum]
  ring

/-- Macdonald candidate for `airyAi` on `(0, ∞)`. -/
noncomputable def airyK (x : ℝ) : ℝ :=
  (1 / (Real.pi * Real.sqrt 3)) * Real.sqrt x *
    macdonaldK (1 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ))

/-- Macdonald candidate for `airyAi'` on `(0, ∞)`. -/
noncomputable def airyK' (x : ℝ) : ℝ :=
  -(1 / (Real.pi * Real.sqrt 3)) * x *
    macdonaldK (2 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ))

theorem airyK_pos {x : ℝ} (hx : 0 < x) : 0 < airyK x := by
  unfold airyK
  have hK := macdonaldK_pos (1 / 3) (by positivity : 0 < (2 / 3) * x ^ (3 / 2 : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  positivity

theorem airyK'_neg {x : ℝ} (hx : 0 < x) : airyK' x < 0 := by
  unfold airyK'
  have hK := macdonaldK_pos (2 / 3) (by positivity : 0 < (2 / 3) * x ^ (3 / 2 : ℝ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < (1 / (Real.pi * Real.sqrt 3)) * x * macdonaldK (2 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ)) := by
    positivity
  linarith

private theorem hasDerivAt_z_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (2 / 3) * t ^ (3 / 2 : ℝ)) (Real.sqrt x) x := by
  have hd := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne')).const_mul (2 / 3 : ℝ)
  refine hd.congr_deriv ?_
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

private theorem rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

theorem hasDerivAt_airyK {x : ℝ} (hx : 0 < x) : HasDerivAt airyK (airyK' x) x := by
  set z : ℝ := (2 / 3) * x ^ (3 / 2 : ℝ)
  have hz : 0 < z := by positivity
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun t => Real.sqrt_eq_rpow t)).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    ring
  have hK_d := (hasDerivAt_macdonaldK_recurrence (1 / 3) hz).comp x (hasDerivAt_z_of_pos hx)
  have hprod := ((hsqrt_d.const_mul (1 / (Real.pi * Real.sqrt 3))).mul hK_d)
  refine hprod.congr_deriv ?_
  dsimp only [airyK', Function.comp_def]
  change 1 / (Real.pi * Real.sqrt 3) * (1 / (2 * Real.sqrt x)) * macdonaldK (1 / 3) z +
      1 / (Real.pi * Real.sqrt 3) * Real.sqrt x *
        ((-(1 / 3 / z) * macdonaldK (1 / 3) z - macdonaldK (1 - 1 / 3) z) * Real.sqrt x) =
      -(1 / (Real.pi * Real.sqrt 3)) * x * macdonaldK (2 / 3) z
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
  have hz_eq : z = (2 / 3) * (x * Real.sqrt x) := by dsimp only [z]; rw [rpow_three_halves_eq hx]
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hcoeff : 1 / (2 * Real.sqrt x) - Real.sqrt x * (1 / 3 / z) * Real.sqrt x = 0 := by
    rw [hz_eq]
    field_simp [hx.ne', hsqx.ne']
    nlinarith [hsq]
  calc 1 / (Real.pi * Real.sqrt 3) * (1 / (2 * Real.sqrt x)) * macdonaldK (1 / 3) z +
        1 / (Real.pi * Real.sqrt 3) * Real.sqrt x *
          ((-(1 / 3 / z) * macdonaldK (1 / 3) z - macdonaldK (2 / 3) z) * Real.sqrt x)
      = 1 / (Real.pi * Real.sqrt 3) *
          (1 / (2 * Real.sqrt x) - Real.sqrt x * (1 / 3 / z) * Real.sqrt x) * macdonaldK (1 / 3) z -
        1 / (Real.pi * Real.sqrt 3) * (Real.sqrt x * Real.sqrt x) * macdonaldK (2 / 3) z := by ring
    _ = -(1 / (Real.pi * Real.sqrt 3)) * x * macdonaldK (2 / 3) z := by
        rw [hcoeff, hsq]; ring

theorem hasDerivAt_airyK' {x : ℝ} (hx : 0 < x) : HasDerivAt airyK' (x * airyK x) x := by
  set z : ℝ := (2 / 3) * x ^ (3 / 2 : ℝ)
  have hz : 0 < z := by positivity
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hK_d := (hasDerivAt_macdonaldK_recurrence (2 / 3) hz).comp x (hasDerivAt_z_of_pos hx)
  have hlin : HasDerivAt (fun t : ℝ => -(1 / (Real.pi * Real.sqrt 3)) * t)
      (-(1 / (Real.pi * Real.sqrt 3))) x := by
    simpa [mul_one] using (hasDerivAt_id x).const_mul (-(1 / (Real.pi * Real.sqrt 3)))
  have hprod := hlin.mul hK_d
  refine hprod.congr_deriv ?_
  dsimp only [airyK, Function.comp_def]
  change -(1 / (Real.pi * Real.sqrt 3)) * macdonaldK (2 / 3) z +
      -(1 / (Real.pi * Real.sqrt 3)) * x *
        ((-(2 / 3 / z) * macdonaldK (2 / 3) z - macdonaldK (1 - 2 / 3) z) * Real.sqrt x) =
      x * (1 / (Real.pi * Real.sqrt 3) * Real.sqrt x * macdonaldK (1 / 3) z)
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have hz_eq : z = (2 / 3) * (x * Real.sqrt x) := by dsimp only [z]; rw [rpow_three_halves_eq hx]
  have hcoeff : 1 - x * (2 / 3 / z) * Real.sqrt x = 0 := by
    rw [hz_eq]
    field_simp [hx.ne', hsqx.ne']
    ring
  calc -(1 / (Real.pi * Real.sqrt 3)) * macdonaldK (2 / 3) z +
        -(1 / (Real.pi * Real.sqrt 3)) * x *
          ((-(2 / 3 / z) * macdonaldK (2 / 3) z - macdonaldK (1 / 3) z) * Real.sqrt x)
      = -(1 / (Real.pi * Real.sqrt 3)) * (1 - x * (2 / 3 / z) * Real.sqrt x) * macdonaldK (2 / 3) z +
        x * (1 / (Real.pi * Real.sqrt 3) * Real.sqrt x * macdonaldK (1 / 3) z) := by ring
    _ = x * (1 / (Real.pi * Real.sqrt 3) * Real.sqrt x * macdonaldK (1 / 3) z) := by
        rw [hcoeff]; ring

/-- Integrability of the Gamma integrand `exp (-u) * u ^ (ν - 1)` on `(0, ∞)` for `0 < ν < 1`. -/
theorem integrableOn_gamma_kernel {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) (Set.Ioi 0) volume := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; by_cases h : u ≤ 1; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hu, _⟩ | hu); exact hu; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun u : ℝ => u ^ (ν - 1)) (Set.Ioc 0 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := ν - 1) (by linarith)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1))
        (volume.restrict (Set.Ioc 0 1)) := by
      refine (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul ?_
      exact (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioc 0 1) =>
        Or.inl (ne_of_gt hu.1)).aestronglyMeasurable measurableSet_Ioc
    refine hrpow.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.1.le _))]
    have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    calc Real.exp (-u) * u ^ (ν - 1) ≤ 1 * u ^ (ν - 1) :=
          mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.1.le _)
      _ = u ^ (ν - 1) := one_mul _
  · have hexp_int : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi 1) volume := by
      have h1 := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1
      have h2 : (fun u : ℝ => Real.exp (-u)) = fun u : ℝ => Real.exp ((-1 : ℝ) * u) := by
        funext u; congr 1; ring
      rwa [h2]
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1))
        (volume.restrict (Set.Ioi 1)) := by
      refine (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul ?_
      exact (continuousOn_id.rpow_const fun u (hu : u ∈ Set.Ioi 1) =>
        Or.inl (by dsimp only [id]; linarith [Set.mem_Ioi.mp hu])).aestronglyMeasurable
        measurableSet_Ioi
    refine hexp_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _))]
    have hrpow_le : u ^ (ν - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu.le (by linarith)
    calc Real.exp (-u) * u ^ (ν - 1) ≤ Real.exp (-u) * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
      _ = Real.exp (-u) := mul_one _

/-- Small-argument asymptotics of `macdonaldK`:
for `0 < ν < 1`, `z ^ ν * K_ν(z) → 2 ^ (ν - 1) * Γ(ν)` as `z → 0⁺`. -/
theorem tendsto_rpow_mul_macdonaldK {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto (fun z : ℝ => z ^ ν * macdonaldK ν z) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν)) := by
  let I1 : ℝ → ℝ := fun z =>
    z ^ ν * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.exp (ν * t)
  let I2 : ℝ → ℝ := fun z =>
    z ^ ν * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.exp (-ν * t)
  have hsplit : ∀ z : ℝ, 0 < z → z ^ ν * macdonaldK ν z = (1 / 2) * I1 z + (1 / 2) * I2 z := by
    intro z hz
    dsimp only [macdonaldK, I1, I2]
    have h1 := integrableOn_exp_neg_mul_cosh_mul_exp hz hν0.le
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (-ν * t))
        (Set.Ioi 0) volume := by
      have hdom := integrableOn_exp_neg_mul_cosh_mul_exp hz le_rfl
      have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (-ν * t)) :=
        (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      refine hdom.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      rw [Real.norm_of_nonneg (by positivity)]
      simp only [zero_mul, Real.exp_zero, mul_one]
      have : Real.exp (-ν * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-z * Real.cosh t)]
    have hfun : (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.cosh (ν * t)) =
        fun t : ℝ => (1 / 2 : ℝ) * (Real.exp (-z * Real.cosh t) * Real.exp (ν * t) +
          Real.exp (-z * Real.cosh t) * Real.exp (-ν * t)) := by
      funext t
      rw [Real.cosh_eq (ν * t), show -(ν * t) = -ν * t by ring]
      ring
    rw [hfun, integral_const_mul, integral_add h1 h2]
    ring
  -- Part 2: `I2 z → 0` since `0 ≤ I2 z ≤ z ^ ν * (1 / ν)`
  have hI2 : Tendsto I2 (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun z : ℝ => z ^ ν * (1 / ν)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hr : Tendsto (fun z : ℝ => z ^ ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := ((Real.continuous_rpow_const hν0.le).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [Real.zero_rpow hν0.ne'] at h
      simpa [zero_mul] using hr.mul_const (1 / ν)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      dsimp only [I2]
      exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hz).le _)
        (setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hzpos : 0 < z := Set.mem_Ioi.mp hz
      dsimp only [I2]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hzpos.le _)
      have hneg_int : IntegrableOn (fun t : ℝ => Real.exp (-ν * t)) (Set.Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have h2_int : IntegrableOn (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (-ν * t))
          (Set.Ioi 0) volume := by
        have hcont : Continuous (fun t : ℝ => Real.exp (-z * Real.cosh t) * Real.exp (-ν * t)) :=
          (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))
        refine hneg_int.mono' hcont.aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_of_nonneg (by positivity)]
        have : Real.exp (-z * Real.cosh t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos t])
        nlinarith [Real.exp_pos (-ν * t)]
      have hle : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh t) * Real.exp (-ν * t) ≤
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ν * t) := by
        refine setIntegral_mono_on h2_int hneg_int measurableSet_Ioi fun t _ => ?_
        have : Real.exp (-z * Real.cosh t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.cosh_pos t])
        nlinarith [Real.exp_pos (-ν * t)]
      have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ν * t) = 1 / ν := by
        rw [integral_exp_mul_Ioi (by linarith : -ν < 0) 0]
        simp [div_neg, neg_div]
      linarith
  -- Part 1: change of variables `u = (z / 2) * exp t` gives
  -- `I1 z = 2 ^ ν * ∫ u in Ioi 0, indicator (Ioi (z / 2)) (exp (-u - z^2 / (4u)) * u^(ν-1)) u`
  have hI1_eq : ∀ z : ℝ, 0 < z →
      I1 z = (2 : ℝ) ^ ν * ∫ u in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ioi (z / 2))
          (fun u : ℝ => Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1)) u := by
    intro z hz
    let φ : ℝ → ℝ := fun t => (z / 2) * Real.exp t
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (z / 2) := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
        nlinarith
      · intro hu
        have hu_pos : 0 < u := lt_trans (half_pos hz) hu
        refine ⟨Real.log (2 * u / z), ?_, ?_⟩
        · rw [Real.log_pos_iff (by positivity)]
          rw [one_lt_div hz]; linarith
        · rw [Real.exp_log (by positivity)]; field_simp [hz.ne']
    have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ t) (Set.Ioi 0) t := fun t _ =>
      ((Real.hasDerivAt_exp t).const_mul (z / 2)).hasDerivWithinAt
    have hφ_inj : Set.InjOn φ (Set.Ioi 0) := fun t₁ _ t₂ _ h => by
      dsimp only [φ] at h
      have : Real.exp t₁ = Real.exp t₂ := mul_left_cancel₀ (half_pos hz).ne' h
      exact Real.exp_injective this
    let g : ℝ → ℝ := fun u => Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1)
    have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj g
    rw [hφ_img] at hchg
    have hsub_ind : ∫ u in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi (z / 2)) g u =
        ∫ u in Set.Ioi (z / 2), g u := by
      rw [setIntegral_indicator measurableSet_Ioi]
      have : Set.Ioi (0 : ℝ) ∩ Set.Ioi (z / 2) = Set.Ioi (z / 2) :=
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (half_pos hz).le)
      rw [this]
    rw [hsub_ind, hchg]
    dsimp only [I1]
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hφ_pos : 0 < φ t := mul_pos (half_pos hz) (Real.exp_pos t)
    dsimp only [g]
    rw [smul_eq_mul, abs_of_pos hφ_pos]
    have hpow : φ t * (φ t) ^ (ν - 1) = (φ t) ^ ν := by
      calc φ t * (φ t) ^ (ν - 1)
          = (φ t) ^ (1 : ℝ) * (φ t) ^ (ν - 1) := by rw [Real.rpow_one]
        _ = (φ t) ^ (1 + (ν - 1)) := (Real.rpow_add hφ_pos _ _).symm
        _ = (φ t) ^ ν := by congr 1; ring
    have hpow2 : (2 : ℝ) ^ ν * (φ t) ^ ν = z ^ ν * Real.exp (ν * t) := by
      dsimp only [φ]
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hφ_pos.le]
      have heq : 2 * ((z / 2) * Real.exp t) = z * Real.exp t := by ring
      rw [heq, Real.mul_rpow hz.le (Real.exp_pos t).le, ← Real.exp_mul, mul_comm t ν]
    have hexp_eq : -φ t - z ^ 2 / (4 * φ t) = -z * Real.cosh t := by
      dsimp only [φ]
      rw [Real.cosh_eq, Real.exp_neg]
      field_simp [hz.ne', (Real.exp_pos t).ne']
      ring
    rw [hexp_eq]
    calc z ^ ν * (Real.exp (-z * Real.cosh t) * Real.exp (ν * t))
        = Real.exp (-z * Real.cosh t) * (z ^ ν * Real.exp (ν * t)) := by ring
      _ = Real.exp (-z * Real.cosh t) * ((2 : ℝ) ^ ν * (φ t) ^ ν) := by rw [hpow2]
      _ = (2 : ℝ) ^ ν * (Real.exp (-z * Real.cosh t) * (φ t * (φ t) ^ (ν - 1))) := by
          rw [hpow]; ring
      _ = (2 : ℝ) ^ ν * (φ t * (Real.exp (-z * Real.cosh t) * (φ t) ^ (ν - 1))) := by ring
  -- Part 1 limit by dominated convergence on `Ioi 0`
  have hI1 : Tendsto I1 (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℝ) ^ ν * Real.Gamma ν)) := by
    have hlim_int : Tendsto
        (fun z : ℝ => ∫ u in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioi (z / 2))
            (fun u : ℝ => Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1)) u)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (ν - 1))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ => Real.exp (-u) * u ^ (ν - 1)) ?_ ?_
        (integrableOn_gamma_kernel hν0 hν1) ?_
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1))
            (Set.Ioi 0) := by
          refine (Real.continuous_exp.comp_continuousOn ?_).mul ?_
          · exact continuousOn_neg.sub
              (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
                fun u hu => mul_ne_zero (by norm_num) (ne_of_gt hu))
          · exact continuousOn_id.rpow_const fun u hu => Or.inl (ne_of_gt hu)
        exact (hcont.aestronglyMeasurable measurableSet_Ioi).indicator measurableSet_Ioi
      · filter_upwards [self_mem_nhdsWithin] with z hz
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        by_cases hmem : u ∈ Set.Ioi (z / 2)
        · rw [Set.indicator_of_mem hmem,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _))]
          have hnn : 0 ≤ z ^ 2 / (4 * u) := by positivity
          have hle : Real.exp (-u - z ^ 2 / (4 * u)) ≤ Real.exp (-u) :=
            Real.exp_le_exp.mpr (by linarith)
          exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu_pos.le _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu_pos.le _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := Set.mem_Ioi.mp hu
        have hev : ∀ᶠ z in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            Set.indicator (Set.Ioi (z / 2))
              (fun v : ℝ => Real.exp (-v - z ^ 2 / (4 * v)) * v ^ (ν - 1)) u =
            Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1) := by
          have hmem : Set.Ioo (0 : ℝ) (2 * u) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
            Ioo_mem_nhdsGT (by positivity)
          filter_upwards [hmem] with z hz
          exact Set.indicator_of_mem (show z / 2 < u by linarith [hz.2]) _
        refine Tendsto.congr' (EventuallyEq.symm hev) ?_
        have hcont_z : Continuous (fun z : ℝ => Real.exp (-u - z ^ 2 / (4 * u)) * u ^ (ν - 1)) :=
          (Real.continuous_exp.comp (continuous_const.sub ((continuous_pow 2).div_const _))).mul
            continuous_const
        have h0 := (hcont_z.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h0
    rw [← Real.Gamma_eq_integral hν0] at hlim_int
    refine (hlim_int.const_mul ((2 : ℝ) ^ ν)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hI1_eq z (Set.mem_Ioi.mp hz)).symm
  -- Combine `I1` and `I2`
  have hcomb := (hI1.const_mul (1 / 2 : ℝ)).add (hI2.const_mul (1 / 2 : ℝ))
  have htarget : (1 / 2 : ℝ) * ((2 : ℝ) ^ ν * Real.Gamma ν) + (1 / 2 : ℝ) * 0 =
      (2 : ℝ) ^ (ν - 1) * Real.Gamma ν := by
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (ν - 1) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [mul_zero, add_zero, ← mul_assoc, hpow]
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (hsplit z (Set.mem_Ioi.mp hz)).symm

private theorem gamma_one_third_mul_two_third :
    Real.Gamma (1 / 3 : ℝ) * Real.Gamma (2 / 3 : ℝ) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at h
  rw [h]; ring

private theorem tendsto_z_zero_right :
    Tendsto (fun x : ℝ => (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun x : ℝ => (2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    have h := (hcont.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hx) _)

theorem tendsto_airyK_zero_right :
    Tendsto airyK (nhdsWithin 0 (Set.Ioi 0)) (nhds airyC1) := by
  have hK := (tendsto_rpow_mul_macdonaldK (ν := 1 / 3) (by norm_num) (by norm_num)).comp
    tendsto_z_zero_right
  let c0 : ℝ := (1 / (Real.pi * Real.sqrt 3)) * ((2 / 3 : ℝ) ^ (-(1 / 3 : ℝ)))
  have heq : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      airyK x = c0 * (((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) *
        macdonaldK (1 / 3) ((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    dsimp only [airyK, c0]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) (Real.rpow_nonneg hxpos.le _),
      ← Real.rpow_mul hxpos.le, show (3 / 2 : ℝ) * (1 / 3 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have hcancel : (2 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), neg_add_cancel, Real.rpow_zero]
    calc (1 / (Real.pi * Real.sqrt 3)) * Real.sqrt x *
          macdonaldK (1 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ))
        = (1 / (Real.pi * Real.sqrt 3)) * 1 * Real.sqrt x *
          macdonaldK (1 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ)) := by ring
      _ = (1 / (Real.pi * Real.sqrt 3)) *
          ((2 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (1 / 3 : ℝ)) * Real.sqrt x *
          macdonaldK (1 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ)) := by rw [hcancel]
      _ = _ := by ring
  have hlim := hK.const_mul c0
  have hval : c0 * ((2 : ℝ) ^ ((1 / 3 : ℝ) - 1) * Real.Gamma (1 / 3)) = airyC1 := by
    dsimp only [c0, airyC1]
    have h3 : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
        Real.rpow_one]
    have h23 : (2 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
    have h2pow : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ ((1 / 3 : ℝ) - 1) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(1 / 3 : ℝ) + ((1 / 3 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one, one_div]
    have hG := gamma_one_third_mul_two_third
    have hG2_ne : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3_23_ne : (3 : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    rw [h23]
    have hstep1 : (1 / (Real.pi * Real.sqrt 3)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
        ((2 : ℝ) ^ ((1 / 3 : ℝ) - 1) * Real.Gamma (1 / 3)) =
        (1 / (Real.pi * Real.sqrt 3)) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ ((1 / 3 : ℝ) - 1)) *
        ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3)) := by ring
    rw [hstep1, h2pow]
    field_simp [Real.pi_ne_zero, hsq3_ne, hG2_ne, h3_23_ne]
    calc (3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3) * (3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)
        = ((3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
      _ = 3 * (2 * Real.pi / Real.sqrt 3) := by rw [h3, hG]
      _ = (Real.sqrt 3 * Real.sqrt 3) * (2 * Real.pi / Real.sqrt 3) := by rw [hsq3_sq]
      _ = Real.pi * Real.sqrt 3 * 2 := by field_simp [hsq3_ne]
  rw [hval] at hlim
  exact hlim.congr' (EventuallyEq.symm heq)

theorem tendsto_airyK'_zero_right :
    Tendsto airyK' (nhdsWithin 0 (Set.Ioi 0)) (nhds (-airyC2)) := by
  have hK := (tendsto_rpow_mul_macdonaldK (ν := 2 / 3) (by norm_num) (by norm_num)).comp
    tendsto_z_zero_right
  let c0 : ℝ := -(1 / (Real.pi * Real.sqrt 3)) * ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)))
  have heq : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      airyK' x = c0 * (((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
        macdonaldK (2 / 3) ((2 / 3 : ℝ) * x ^ (3 / 2 : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := Set.mem_Ioi.mp hx
    dsimp only [airyK', c0]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) (Real.rpow_nonneg hxpos.le _),
      ← Real.rpow_mul hxpos.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one]
    have hcancel : (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), neg_add_cancel, Real.rpow_zero]
    calc -(1 / (Real.pi * Real.sqrt 3)) * x *
          macdonaldK (2 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ))
        = -(1 / (Real.pi * Real.sqrt 3)) * 1 * x *
          macdonaldK (2 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ)) := by ring
      _ = -(1 / (Real.pi * Real.sqrt 3)) *
          ((2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ)) * x *
          macdonaldK (2 / 3) ((2 / 3) * x ^ (3 / 2 : ℝ)) := by rw [hcancel]
      _ = _ := by ring
  have hlim := hK.const_mul c0
  have hval : c0 * ((2 : ℝ) ^ ((2 / 3 : ℝ) - 1) * Real.Gamma (2 / 3)) = -airyC2 := by
    dsimp only [c0, airyC2]
    have h3 : (3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
        Real.rpow_one]
    have h23 : (2 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) = (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), neg_neg]
    have h2pow : (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ ((2 / 3 : ℝ) - 1) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(2 / 3 : ℝ) + ((2 / 3 : ℝ) - 1) = -1 by ring, Real.rpow_neg_one, one_div]
    have hG := gamma_one_third_mul_two_third
    have hG1_ne : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3_13_ne : (3 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    rw [h23]
    have hstep1 : -(1 / (Real.pi * Real.sqrt 3)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ)) *
        ((2 : ℝ) ^ ((2 / 3 : ℝ) - 1) * Real.Gamma (2 / 3)) =
        -(1 / (Real.pi * Real.sqrt 3)) * ((2 : ℝ) ^ (-(2 / 3 : ℝ)) * (2 : ℝ) ^ ((2 / 3 : ℝ) - 1)) *
        ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3)) := by ring
    rw [hstep1, h2pow]
    field_simp [Real.pi_ne_zero, hsq3_ne, hG1_ne, h3_13_ne]
    calc -((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3) * (3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))
        = -(((3 : ℝ) ^ (2 / 3 : ℝ) * (3 : ℝ) ^ (1 / 3 : ℝ)) *
            (Real.Gamma (1 / 3) * Real.Gamma (2 / 3))) := by ring
      _ = -(3 * (2 * Real.pi / Real.sqrt 3)) := by rw [h3, hG]
      _ = -((Real.sqrt 3 * Real.sqrt 3) * (2 * Real.pi / Real.sqrt 3)) := by rw [hsq3_sq]
      _ = -(Real.pi * Real.sqrt 3 * 2) := by field_simp [hsq3_ne]
  rw [hval] at hlim
  exact hlim.congr' (EventuallyEq.symm heq)

/-! ### Wronskian identification `airyK = airyAi` on `(0, ∞)` -/

private theorem airyF_zero : airyF 0 = 1 := by
  unfold airyF
  rw [(summable_airyF 0).tsum_eq_zero_add]
  have hfun : (fun n : ℕ => airyA (n + 1) * (0 : ℝ) ^ (3 * (n + 1))) = fun _ => 0 := by
    funext n; rw [zero_pow (by omega), mul_zero]
  rw [hfun, tsum_zero]; simp [airyA]

private theorem airyF'_zero : airyF' 0 = 0 := by
  unfold airyF'
  have hfun : (fun n : ℕ => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * (0 : ℝ) ^ (3 * n + 2)) =
      fun _ => 0 := by
    funext n; rw [zero_pow (by omega), mul_zero]
  rw [hfun, tsum_zero]

private theorem airyG_zero : airyG 0 = 0 := by
  unfold airyG
  have hfun : (fun n : ℕ => airyB n * (0 : ℝ) ^ (3 * n + 1)) = fun _ => 0 := by
    funext n; rw [zero_pow (by omega), mul_zero]
  rw [hfun, tsum_zero]

private theorem airyG'_zero : airyG' 0 = 1 := by
  unfold airyG'
  have hs : Summable (fun n : ℕ => airyB n * ((3 * n + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (3 * n)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    rw [zero_pow (by omega), mul_zero]
  rw [hs.tsum_eq_zero_add]
  have hfun : (fun n : ℕ => airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (3 * (n + 1))) =
      fun _ => 0 := by
    funext n; rw [zero_pow (by omega), mul_zero]
  rw [hfun, tsum_zero]; simp [airyB]

theorem airyFG_wronskian (x : ℝ) : airyF x * airyG' x - airyF' x * airyG x = 1 := by
  let W : ℝ → ℝ := fun t => airyF t * airyG' t - airyF' t * airyG t
  have hW_deriv : ∀ t : ℝ, HasDerivAt W 0 t := fun t => by
    have h1 := (hasDerivAt_airyF t).mul (hasDerivAt_airyG' t)
    have h2 := (hasDerivAt_airyF' t).mul (hasDerivAt_airyG t)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hconst : W x = W 0 := is_const_of_deriv_eq_zero (fun t => (hW_deriv t).differentiableAt)
    (fun t => (hW_deriv t).deriv) x 0
  have hW0 : W 0 = 1 := by simp [W, airyF_zero, airyF'_zero, airyG_zero, airyG'_zero]
  exact hconst.trans hW0

/-- Identification `airyK x = airyAi x` and `airyK' x = airyAi' x` for all `x > 0`. -/
theorem airyK_eq_airyAi_and_deriv {x : ℝ} (hx : 0 < x) :
    airyK x = airyAi x ∧ airyK' x = airyAi' x := by
  let W1 : ℝ → ℝ := fun t => airyK t * airyG' t - airyK' t * airyG t
  let W2 : ℝ → ℝ := fun t => airyF t * airyK' t - airyF' t * airyK t
  have hW1_d : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt W1 0 t := fun t ht => by
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have h1 := (hasDerivAt_airyK htpos).mul (hasDerivAt_airyG' t)
    have h2 := (hasDerivAt_airyK' htpos).mul (hasDerivAt_airyG t)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hW2_d : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt W2 0 t := fun t ht => by
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have h1 := (hasDerivAt_airyF t).mul (hasDerivAt_airyK' htpos)
    have h2 := (hasDerivAt_airyF' t).mul (hasDerivAt_airyK htpos)
    refine (h1.sub h2).congr_deriv ?_
    ring
  have is_const_Ioi : ∀ (W : ℝ → ℝ), (∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt W 0 t) →
      ∀ t > 0, W t = W x := by
    intro W hWd t ht
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · obtain ⟨c, _, hmc⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hlt
        (fun y hy => (hWd y (lt_of_lt_of_le ht hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hWd y (lt_trans ht hy.1))
      have hsub : W x - W t = 0 := (div_eq_zero_iff.mp hmc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
      linarith
    · rfl
    · obtain ⟨c, _, hmc⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hgt
        (fun y hy => (hWd y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
        (fun y hy => hWd y (lt_trans hx hy.1))
      have hsub : W t - W x = 0 := (div_eq_zero_iff.mp hmc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
      linarith
  have hW1_const : ∀ t > 0, W1 t = W1 x := is_const_Ioi W1 hW1_d
  have hW2_const : ∀ t > 0, W2 t = W2 x := is_const_Ioi W2 hW2_d
  have hG_t : Tendsto airyG (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (hasDerivAt_airyG 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [airyG_zero] at h
  have hG'_t : Tendsto airyG' (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (hasDerivAt_airyG' 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [airyG'_zero] at h
  have hF_t : Tendsto airyF (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h := (hasDerivAt_airyF 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [airyF_zero] at h
  have hF'_t : Tendsto airyF' (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h := (hasDerivAt_airyF' 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [airyF'_zero] at h
  have hW1_lim : Tendsto W1 (nhdsWithin 0 (Set.Ioi 0)) (nhds airyC1) := by
    simpa [W1] using (tendsto_airyK_zero_right.mul hG'_t).sub (tendsto_airyK'_zero_right.mul hG_t)
  have hW2_lim : Tendsto W2 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-airyC2)) := by
    simpa [W2] using (hF_t.mul tendsto_airyK'_zero_right).sub (hF'_t.mul tendsto_airyK_zero_right)
  have hW1_c : Tendsto W1 (nhdsWithin 0 (Set.Ioi 0)) (nhds (W1 x)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hW1_const t ht).symm)
  have hW2_c : Tendsto W2 (nhdsWithin 0 (Set.Ioi 0)) (nhds (W2 x)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hW2_const t ht).symm)
  have hW1_eq : W1 x = airyC1 := tendsto_nhds_unique hW1_c hW1_lim
  have hW2_eq : W2 x = -airyC2 := tendsto_nhds_unique hW2_c hW2_lim
  have hwr := airyFG_wronskian x
  constructor
  · unfold airyAi
    have hid : W1 x * airyF x + W2 x * airyG x = airyK x * (airyF x * airyG' x - airyF' x * airyG x) := by
      dsimp only [W1, W2]; ring
    rw [hW1_eq, hW2_eq, hwr, mul_one] at hid
    linarith
  · unfold airyAi'
    have hid : W1 x * airyF' x + W2 x * airyG' x = airyK' x * (airyF x * airyG' x - airyF' x * airyG x) := by
      dsimp only [W1, W2]; ring
    rw [hW1_eq, hW2_eq, hwr, mul_one] at hid
    linarith

/-- **Strict positivity of `Ai(x)` for all `x ≥ 0`.** -/
theorem airyAi_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < airyAi x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact airyAi_zero_pos
  · rw [← (airyK_eq_airyAi_and_deriv hpos).1]
    exact airyK_pos hpos

/-- **Strict positivity of `Ai(x)` on the entire half-line `(-z₁, ∞)`.** -/
theorem airyAi_pos_of_gt_neg_airyFirstZero {x : ℝ} (hx : -airyFirstZero < x) :
    0 < airyAi x := by
  by_cases h0 : 0 ≤ x
  · exact airyAi_pos_of_nonneg h0
  · push Not at h0
    have hneg : x = -(-x) := by ring
    rw [hneg]
    exact airyAi_neg_pos_of_lt_airyFirstZero (by linarith) (by linarith)

/-- **Strict negativity of `Ai'(x)` for all `x > 0`.** -/
theorem airyAi'_neg_of_pos {x : ℝ} (hx : 0 < x) : airyAi' x < 0 := by
  rw [← (airyK_eq_airyAi_and_deriv hx).2]
  exact airyK'_neg hx

end IsingParticleCounting.Proofs
