-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.Airy.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Concrete Airy Function Properties, ODE, and First Negative Zero

Proves entireness, continuity, the Airy ODE `Ai''(x) = x · Ai(x)`, positivity on `[-3/2, 0]`,
strict existence and bounds `3/2 ≤ z₁ ≤ 39/10 < 4` for the first negative zero `-z₁` of `Ai`
via the Picone identity on `[1, 39/10]` (zero Gamma numerics required), `Ai(-z₁) = 0`, and
the Picone Sturm–Liouville variational lower bound for `-ϕ'' + y ϕ`.
-/

namespace IsingParticleCounting.Proofs

open IsingParticleCounting

/-- Elementary factorial domination: `airyA n ≤ 1 / n!`. -/
theorem airyA_le_inv_factorial (n : ℕ) : airyA n ≤ 1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [airyA]
  | succ k ih =>
    rw [airyA]
    have ha : (0 : ℝ) < ((3 * (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < (((3 * (k + 1) - 1 : ℕ) : ℝ)) := Nat.cast_pos.mpr (by omega)
    have h1 : (0 : ℝ) < ((3 * (k + 1) : ℕ) : ℝ) * (((3 * (k + 1) - 1 : ℕ) : ℝ)) := mul_pos ha hb
    have hkp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcmp : ((k + 1 : ℕ) : ℝ) ≤ ((3 * (k + 1) : ℕ) : ℝ) * (((3 * (k + 1) - 1 : ℕ) : ℝ)) := by
      have hnat : k + 1 ≤ (3 * (k + 1)) * (3 * (k + 1) - 1) := by
        have h2 : 1 ≤ 3 * (k + 1) - 1 := by omega
        calc k + 1 ≤ 3 * (k + 1) := by omega
          _ = (3 * (k + 1)) * 1 := (Nat.mul_one _).symm
          _ ≤ (3 * (k + 1)) * (3 * (k + 1) - 1) := Nat.mul_le_mul_left _ h2
      exact_mod_cast hnat
    have hstep : airyA k / (((3 * (k + 1) : ℕ) : ℝ) * (((3 * (k + 1) - 1 : ℕ) : ℝ))) ≤
        1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) :=
      calc airyA k / (((3 * (k + 1) : ℕ) : ℝ) * (((3 * (k + 1) - 1 : ℕ) : ℝ)))
          ≤ (1 / (k.factorial : ℝ)) / (((3 * (k + 1) : ℕ) : ℝ) * (((3 * (k + 1) - 1 : ℕ) : ℝ))) :=
            div_le_div_of_nonneg_right ih (le_of_lt h1)
        _ ≤ (1 / (k.factorial : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hkp1 hcmp
        _ = 1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    exact hstep

/-- Elementary factorial domination: `airyB n ≤ 1 / n!`. -/
theorem airyB_le_inv_factorial (n : ℕ) : airyB n ≤ 1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [airyB]
  | succ k ih =>
    rw [airyB]
    have h1 : (0 : ℝ) < ((3 * (k + 1) + 1 : ℕ) : ℝ) * ((3 * (k + 1) : ℕ) : ℝ) := by positivity
    have hkp1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcmp : ((k + 1 : ℕ) : ℝ) ≤ ((3 * (k + 1) + 1 : ℕ) : ℝ) * ((3 * (k + 1) : ℕ) : ℝ) := by
      have hnat : k + 1 ≤ (3 * (k + 1) + 1) * (3 * (k + 1)) := by nlinarith
      exact_mod_cast hnat
    have hstep : airyB k / (((3 * (k + 1) + 1 : ℕ) : ℝ) * ((3 * (k + 1) : ℕ) : ℝ)) ≤
        1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) :=
      calc airyB k / (((3 * (k + 1) + 1 : ℕ) : ℝ) * ((3 * (k + 1) : ℕ) : ℝ))
          ≤ (1 / (k.factorial : ℝ)) / (((3 * (k + 1) + 1 : ℕ) : ℝ) * ((3 * (k + 1) : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right ih (le_of_lt h1)
        _ ≤ (1 / (k.factorial : ℝ)) / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hkp1 hcmp
        _ = 1 / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    exact hstep

/-- Key recurrence identity for `airyA`: `(3(n+1)) * (3n+2) * airyA (n+1) = airyA n`. -/
theorem airyA_recurrence (n : ℕ) :
    ((3 * (n + 1) : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ) * airyA (n + 1) = airyA n := by
  rw [airyA]
  have hsub : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [hsub]
  have hne : ((3 * (n + 1) : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

/-- Key recurrence identity for `airyB`: `(3(n+1)+1) * (3(n+1)) * airyB (n+1) = airyB n`. -/
theorem airyB_recurrence (n : ℕ) :
    ((3 * (n + 1) + 1 : ℕ) : ℝ) * ((3 * (n + 1) : ℕ) : ℝ) * airyB (n + 1) = airyB n := by
  rw [airyB]
  have hne : ((3 * (n + 1) + 1 : ℕ) : ℝ) * ((3 * (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

theorem summable_airyF (x : ℝ) : Summable (fun n : ℕ => airyA n * x ^ (3 * n)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (|x| ^ 3) ^ n / (n.factorial : ℝ)) ?_ ?_
  · exact Real.summable_pow_div_factorial (|x| ^ 3)
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyA_pos n), abs_pow, pow_mul]
    calc airyA n * (|x| ^ 3) ^ n
        ≤ (1 / (n.factorial : ℝ)) * (|x| ^ 3) ^ n :=
          mul_le_mul_of_nonneg_right (airyA_le_inv_factorial n) (by positivity)
      _ = (|x| ^ 3) ^ n / (n.factorial : ℝ) := by ring

theorem summable_airyG (x : ℝ) : Summable (fun n : ℕ => airyB n * x ^ (3 * n + 1)) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => |x| * ((|x| ^ 3) ^ n / (n.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial (|x| ^ 3)).mul_left |x|
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyB_pos n), abs_pow, pow_succ, pow_mul]
    calc airyB n * ((|x| ^ 3) ^ n * |x|)
        ≤ (1 / (n.factorial : ℝ)) * ((|x| ^ 3) ^ n * |x|) :=
          mul_le_mul_of_nonneg_right (airyB_le_inv_factorial n) (by positivity)
      _ = |x| * ((|x| ^ 3) ^ n / (n.factorial : ℝ)) := by ring

private theorem summable_airyF_deriv_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * R ^ (3 * n + 2)) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (le_of_lt (airyA_pos _)) (Nat.cast_nonneg _)) (pow_nonneg hR _))
    (fun n => ?_)
    ((Real.summable_pow_div_factorial (R ^ 3)).mul_left (R ^ 2))
  have hrec := airyA_recurrence n
  have h1 : airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) ≤ airyA n := by
    have hge1 : (1 : ℝ) ≤ ((3 * n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * n + 2)
    have hnn : 0 ≤ airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) :=
      mul_nonneg (le_of_lt (airyA_pos _)) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hge1 hnn
    linarith [hrec]
  have h2 : airyA n ≤ 1 / (n.factorial : ℝ) := airyA_le_inv_factorial n
  calc airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * R ^ (3 * n + 2)
      ≤ (1 / (n.factorial : ℝ)) * R ^ (3 * n + 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hR _)
    _ = R ^ 2 * ((R ^ 3) ^ n / (n.factorial : ℝ)) := by
        rw [pow_add, pow_mul]; ring

private theorem summable_airyG_deriv_bound (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => airyB n * ((3 * n + 1 : ℕ) : ℝ) * R ^ (3 * n)) := by
  have hshift : Summable (fun n : ℕ =>
      airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * R ^ (3 * (n + 1))) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (le_of_lt (airyB_pos _)) (Nat.cast_nonneg _)) (pow_nonneg hR _))
      (fun n => ?_)
      ((Real.summable_pow_div_factorial (R ^ 3)).mul_left (R ^ 3))
    have hrec := airyB_recurrence n
    have h1 : airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) ≤ airyB n := by
      have hge1 : (1 : ℝ) ≤ ((3 * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 3 * (n + 1))
      have hnn : 0 ≤ airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) :=
        mul_nonneg (le_of_lt (airyB_pos _)) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hge1 hnn
      linarith [hrec]
    have h2 : airyB n ≤ 1 / (n.factorial : ℝ) := airyB_le_inv_factorial n
    calc airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * R ^ (3 * (n + 1))
        ≤ (1 / (n.factorial : ℝ)) * R ^ (3 * (n + 1)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hR _)
      _ = R ^ 3 * ((R ^ 3) ^ n / (n.factorial : ℝ)) := by
          rw [mul_add, pow_add, pow_mul]; ring
  exact (summable_nat_add_iff 1).mp hshift

/-- First derivative of `airyF`. -/
noncomputable def airyF' (x : ℝ) : ℝ :=
  ∑' n : ℕ, airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * x ^ (3 * n + 2)

/-- First derivative of `airyG`. -/
noncomputable def airyG' (x : ℝ) : ℝ :=
  ∑' n : ℕ, airyB n * ((3 * n + 1 : ℕ) : ℝ) * x ^ (3 * n)

/-- First derivative of `airyAi`. -/
noncomputable def airyAi' (x : ℝ) : ℝ :=
  airyC1 * airyF' x - airyC2 * airyG' x

theorem hasDerivAt_airyF (x : ℝ) : HasDerivAt airyF (airyF' x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [Metric.mem_ball, R]
  have hsum_term : ∀ y, airyF y = 1 + ∑' n : ℕ, airyA (n + 1) * y ^ (3 * (n + 1)) := by
    intro y
    unfold airyF
    rw [(summable_airyF y).tsum_eq_zero_add]
    simp [airyA]
  have hfun : airyF = fun y => 1 + ∑' n : ℕ, airyA (n + 1) * y ^ (3 * (n + 1)) :=
    funext hsum_term
  rw [hfun]
  have hd : HasDerivAt (fun y => ∑' n : ℕ, airyA (n + 1) * y ^ (3 * (n + 1))) (airyF' x) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n y => airyA (n + 1) * y ^ (3 * (n + 1)))
      (g' := fun n y => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * y ^ (3 * n + 2))
      (u := fun n => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * R ^ (3 * n + 2))
      (t := Metric.ball (0 : ℝ) R)
      (summable_airyF_deriv_bound R (le_of_lt hR))
      Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected
      ?_ ?_ hx ((summable_nat_add_iff 1).mpr (summable_airyF x)) hx
    · intro n y _
      have hpow : HasDerivAt (fun t : ℝ => t ^ (3 * (n + 1)))
          (((3 * (n + 1) : ℕ) : ℝ) * y ^ (3 * n + 2)) y := by
        simpa [show 3 * (n + 1) - 1 = 3 * n + 2 by omega] using hasDerivAt_pow (3 * (n + 1)) y
      simpa [mul_assoc] using hpow.const_mul (airyA (n + 1))
    · intro n y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (airyA_pos (n + 1)),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hy) _)
        (mul_nonneg (le_of_lt (airyA_pos _)) (Nat.cast_nonneg _))
  simpa using hd.const_add (1 : ℝ)

theorem hasDerivAt_airyF' (x : ℝ) : HasDerivAt airyF' (x * airyF x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [Metric.mem_ball, R]
  have hbound : Summable (fun n : ℕ => airyA n * R ^ (3 * n + 1)) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (le_of_lt (airyA_pos n)) (pow_nonneg (le_of_lt hR) _))
      (fun n => ?_)
      ((Real.summable_pow_div_factorial (R ^ 3)).mul_left R)
    calc airyA n * R ^ (3 * n + 1)
        ≤ (1 / (n.factorial : ℝ)) * R ^ (3 * n + 1) :=
          mul_le_mul_of_nonneg_right (airyA_le_inv_factorial n) (pow_nonneg (le_of_lt hR) _)
      _ = R * ((R ^ 3) ^ n / (n.factorial : ℝ)) := by
          rw [pow_succ, pow_mul]; ring
  have hsum_x : Summable (fun n : ℕ => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * x ^ (3 * n + 2)) := by
    refine Summable.of_norm_bounded (summable_airyF_deriv_bound R (le_of_lt hR)) ?_
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (airyA_pos _),
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (by linarith) _)
      (mul_nonneg (le_of_lt (airyA_pos _)) (Nat.cast_nonneg _))
  have hd : HasDerivAt airyF' (∑' n : ℕ, airyA n * x ^ (3 * n + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n y => airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) * y ^ (3 * n + 2))
      (g' := fun n y => airyA n * y ^ (3 * n + 1))
      (u := fun n => airyA n * R ^ (3 * n + 1))
      (t := Metric.ball (0 : ℝ) R)
      hbound Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      ?_ ?_ hx hsum_x hx
    · intro n y _
      have hpow : HasDerivAt (fun t : ℝ => t ^ (3 * n + 2))
          (((3 * n + 2 : ℕ) : ℝ) * y ^ (3 * n + 1)) y := by
        simpa [show 3 * n + 2 - 1 = 3 * n + 1 by omega] using hasDerivAt_pow (3 * n + 2) y
      have h1 := hpow.const_mul (airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ))
      refine h1.congr_deriv ?_
      have hrec := airyA_recurrence n
      calc airyA (n + 1) * ((3 * (n + 1) : ℕ) : ℝ) *
            (((3 * n + 2 : ℕ) : ℝ) * y ^ (3 * n + 1))
          = (((3 * (n + 1) : ℕ) : ℝ) * ((3 * n + 2 : ℕ) : ℝ) * airyA (n + 1)) *
              y ^ (3 * n + 1) := by ring
        _ = airyA n * y ^ (3 * n + 1) := by rw [hrec]
    · intro n y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyA_pos n), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hy) _)
        (le_of_lt (airyA_pos n))
  have hmul : (∑' n : ℕ, airyA n * x ^ (3 * n + 1)) = x * airyF x := by
    unfold airyF
    rw [← tsum_mul_left]
    congr 1; ext n; rw [pow_succ]; ring
  rwa [hmul] at hd

theorem hasDerivAt_airyG (x : ℝ) : HasDerivAt airyG (airyG' x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [Metric.mem_ball, R]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n y => airyB n * y ^ (3 * n + 1))
    (g' := fun n y => airyB n * ((3 * n + 1 : ℕ) : ℝ) * y ^ (3 * n))
    (u := fun n => airyB n * ((3 * n + 1 : ℕ) : ℝ) * R ^ (3 * n))
    (t := Metric.ball (0 : ℝ) R)
    (summable_airyG_deriv_bound R (le_of_lt hR))
    Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
    ?_ ?_ hx (summable_airyG x) hx
  · intro n y _
    have hpow : HasDerivAt (fun t : ℝ => t ^ (3 * n + 1))
        (((3 * n + 1 : ℕ) : ℝ) * y ^ (3 * n)) y := by
      simpa using hasDerivAt_pow (3 * n + 1) y
    simpa [mul_assoc] using hpow.const_mul (airyB n)
  · intro n y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (airyB_pos n),
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hy) _)
      (mul_nonneg (le_of_lt (airyB_pos _)) (Nat.cast_nonneg _))

theorem hasDerivAt_airyG' (x : ℝ) : HasDerivAt airyG' (x * airyG x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [Metric.mem_ball, R]
  have hsum_term : ∀ y, airyG' y =
      1 + ∑' n : ℕ, airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * y ^ (3 * (n + 1)) := by
    intro y
    unfold airyG'
    have hs : Summable (fun n : ℕ => airyB n * ((3 * n + 1 : ℕ) : ℝ) * y ^ (3 * n)) := by
      refine Summable.of_norm_bounded (summable_airyG_deriv_bound (|y| + 1) (by positivity)) ?_
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (airyB_pos n),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (by linarith) _)
        (mul_nonneg (le_of_lt (airyB_pos _)) (Nat.cast_nonneg _))
    rw [hs.tsum_eq_zero_add]
    simp [airyB]
  have hfun : airyG' = fun y =>
      1 + ∑' n : ℕ, airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * y ^ (3 * (n + 1)) :=
    funext hsum_term
  rw [hfun]
  have hbound : Summable (fun n : ℕ => airyB n * R ^ (3 * n + 2)) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (le_of_lt (airyB_pos n)) (pow_nonneg (le_of_lt hR) _))
      (fun n => ?_)
      ((Real.summable_pow_div_factorial (R ^ 3)).mul_left (R ^ 2))
    calc airyB n * R ^ (3 * n + 2)
        ≤ (1 / (n.factorial : ℝ)) * R ^ (3 * n + 2) :=
          mul_le_mul_of_nonneg_right (airyB_le_inv_factorial n) (pow_nonneg (le_of_lt hR) _)
      _ = R ^ 2 * ((R ^ 3) ^ n / (n.factorial : ℝ)) := by
          rw [pow_add, pow_mul]; ring
  have hsum_x : Summable (fun n : ℕ =>
      airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * x ^ (3 * (n + 1))) := by
    have hs : Summable (fun n : ℕ => airyB n * ((3 * n + 1 : ℕ) : ℝ) * x ^ (3 * n)) := by
      refine Summable.of_norm_bounded (summable_airyG_deriv_bound R (le_of_lt hR)) ?_
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (airyB_pos n),
        abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) (by linarith) _)
        (mul_nonneg (le_of_lt (airyB_pos _)) (Nat.cast_nonneg _))
    exact (summable_nat_add_iff 1).mpr hs
  have hd : HasDerivAt
      (fun y => ∑' n : ℕ, airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * y ^ (3 * (n + 1)))
      (∑' n : ℕ, airyB n * x ^ (3 * n + 2)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n y => airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) * y ^ (3 * (n + 1)))
      (g' := fun n y => airyB n * y ^ (3 * n + 2))
      (u := fun n => airyB n * R ^ (3 * n + 2))
      (t := Metric.ball (0 : ℝ) R)
      hbound Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected
      ?_ ?_ hx hsum_x hx
    · intro n y _
      have hpow : HasDerivAt (fun t : ℝ => t ^ (3 * (n + 1)))
          (((3 * (n + 1) : ℕ) : ℝ) * y ^ (3 * n + 2)) y := by
        simpa [show 3 * (n + 1) - 1 = 3 * n + 2 by omega] using hasDerivAt_pow (3 * (n + 1)) y
      have h1 := hpow.const_mul (airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ))
      refine h1.congr_deriv ?_
      have hrec := airyB_recurrence n
      calc airyB (n + 1) * ((3 * (n + 1) + 1 : ℕ) : ℝ) *
            (((3 * (n + 1) : ℕ) : ℝ) * y ^ (3 * n + 2))
          = (((3 * (n + 1) + 1 : ℕ) : ℝ) * ((3 * (n + 1) : ℕ) : ℝ) * airyB (n + 1)) *
              y ^ (3 * n + 2) := by ring
        _ = airyB n * y ^ (3 * n + 2) := by rw [hrec]
    · intro n y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (airyB_pos n), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (le_of_lt hy) _)
        (le_of_lt (airyB_pos n))
  have hmul : (∑' n : ℕ, airyB n * x ^ (3 * n + 2)) = x * airyG x := by
    unfold airyG
    rw [← tsum_mul_left]
    congr 1; ext n; rw [show 3 * n + 2 = (3 * n + 1) + 1 by omega, pow_succ]; ring
  rw [hmul] at hd
  simpa using hd.const_add (1 : ℝ)

theorem hasDerivAt_airyAi (x : ℝ) : HasDerivAt airyAi (airyAi' x) x := by
  unfold airyAi airyAi'
  exact ((hasDerivAt_airyF x).const_mul airyC1).sub ((hasDerivAt_airyG x).const_mul airyC2)

theorem hasDerivAt_airyAi' (x : ℝ) : HasDerivAt airyAi' (x * airyAi x) x := by
  unfold airyAi' airyAi
  have h := ((hasDerivAt_airyF' x).const_mul airyC1).sub ((hasDerivAt_airyG' x).const_mul airyC2)
  refine h.congr_deriv ?_
  ring

theorem airyAi_ode (x : ℝ) : HasDerivAt (fun t => deriv airyAi t) (x * airyAi x) x := by
  have hfun : (fun t => deriv airyAi t) = airyAi' := funext fun t => (hasDerivAt_airyAi t).deriv
  rw [hfun]
  exact hasDerivAt_airyAi' x

theorem continuous_airyAi : Continuous airyAi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airyAi x).continuousAt

theorem continuous_airyAi' : Continuous airyAi' :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_airyAi' x).continuousAt

/-- Partial-sum identity for pairing consecutive terms. -/
private theorem sum_range_two_mul (a : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a (2 * k) + a (2 * k + 1)) = ∑ n ∈ Finset.range (2 * N), a n := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Pairing consecutive terms of a summable real series. -/
private theorem tsum_pair_nat {a : ℕ → ℝ} (ha : Summable a) :
    (∑' n : ℕ, a n) = ∑' k : ℕ, (a (2 * k) + a (2 * k + 1)) := by
  have heven : Summable (fun k : ℕ => a (2 * k)) :=
    ha.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k : ℕ => a (2 * k + 1)) :=
    ha.comp_injective (fun _ _ h => by omega)
  have hpair : Summable (fun k : ℕ => a (2 * k) + a (2 * k + 1)) := heven.add hodd
  have h1 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (a (2 * k) + a (2 * k + 1)))
      Filter.atTop (nhds (∑' k : ℕ, (a (2 * k) + a (2 * k + 1)))) :=
    hpair.hasSum.tendsto_sum_nat
  have h2 : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), a n)
      Filter.atTop (nhds (∑' n : ℕ, a n)) :=
    ha.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  simp_rw [sum_range_two_mul] at h1
  exact tendsto_nhds_unique h2 h1

theorem airyF_neg_ge_of_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 2) :
    (7 / 16 : ℝ) ≤ airyF (-z) := by
  unfold airyF
  have hs := summable_airyF (-z)
  rw [tsum_pair_nat hs]
  have hpair_nonneg : ∀ k : ℕ,
      0 ≤ airyA (2 * k) * (-z) ^ (3 * (2 * k)) +
        airyA (2 * k + 1) * (-z) ^ (3 * (2 * k + 1)) := by
    intro k
    have hpow1 : (-z) ^ (3 * (2 * k)) = z ^ (6 * k) := by
      rw [show 3 * (2 * k) = 2 * (3 * k) by omega, pow_mul, neg_sq, ← pow_mul,
        show 2 * (3 * k) = 6 * k by omega]
    have hpow2 : (-z) ^ (3 * (2 * k + 1)) = -(z ^ (6 * k) * z ^ 3) := by
      rw [show 3 * (2 * k + 1) = 6 * k + 3 by omega, pow_add,
        show 6 * k = 2 * (3 * k) by omega, pow_mul, neg_sq, ← pow_mul,
        show 2 * (3 * k) = 6 * k by omega, Odd.neg_pow (by decide : Odd 3)]
      ring
    rw [hpow1, hpow2]
    have hrec := airyA_recurrence (2 * k)
    have hden_ge : (6 : ℝ) ≤ ((3 * (2 * k + 1) : ℕ) : ℝ) * ((3 * (2 * k) + 2 : ℕ) : ℝ) := by
      have : 6 ≤ (3 * (2 * k + 1)) * (3 * (2 * k) + 2) := by nlinarith
      exact_mod_cast this
    have hz3 : z ^ 3 ≤ 27 / 8 := by
      have := pow_le_pow_left₀ hz0 hz1 3; norm_num at this; exact this
    have hA_le : airyA (2 * k + 1) * z ^ 3 ≤ airyA (2 * k) := by
      have h1 : airyA (2 * k + 1) * z ^ 3 ≤ airyA (2 * k + 1) * 6 := by
        nlinarith [airyA_pos (2 * k + 1)]
      have h2 : airyA (2 * k + 1) * 6 ≤
          airyA (2 * k + 1) * (((3 * (2 * k + 1) : ℕ) : ℝ) * ((3 * (2 * k) + 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_ge (le_of_lt (airyA_pos (2 * k + 1)))
      have h3 : airyA (2 * k + 1) * (((3 * (2 * k + 1) : ℕ) : ℝ) * ((3 * (2 * k) + 2 : ℕ) : ℝ)) =
          airyA (2 * k) := by rw [← hrec]; ring
      linarith
    nlinarith [pow_nonneg hz0 (6 * k)]
  have hsum_pair : Summable (fun k : ℕ =>
      airyA (2 * k) * (-z) ^ (3 * (2 * k)) + airyA (2 * k + 1) * (-z) ^ (3 * (2 * k + 1))) :=
    (hs.comp_injective (fun _ _ h => by omega)).add (hs.comp_injective (fun _ _ h => by omega))
  rw [hsum_pair.tsum_eq_zero_add]
  have htail : 0 ≤ ∑' k : ℕ, (airyA (2 * (k + 1)) * (-z) ^ (3 * (2 * (k + 1))) +
      airyA (2 * (k + 1) + 1) * (-z) ^ (3 * (2 * (k + 1) + 1))) :=
    tsum_nonneg (fun k => hpair_nonneg (k + 1))
  have h0 : (7 / 16 : ℝ) ≤ airyA 0 * (-z) ^ 0 + airyA 1 * (-z) ^ 3 := by
    have hA0 : airyA 0 = 1 := rfl
    have hA1 : airyA 1 = 1 / 6 := by norm_num [airyA]
    rw [hA0, hA1, pow_zero]
    have hz3 : z ^ 3 ≤ 27 / 8 := by
      have := pow_le_pow_left₀ hz0 hz1 3; norm_num at this; exact this
    have : (-z) ^ 3 = -(z ^ 3) := by ring
    rw [this]; linarith
  have hsim : airyA (2 * 0) * (-z) ^ (3 * (2 * 0)) + airyA (2 * 0 + 1) * (-z) ^ (3 * (2 * 0 + 1)) =
      airyA 0 * (-z) ^ 0 + airyA 1 * (-z) ^ 3 := by norm_num
  rw [hsim]
  linarith

theorem airyG_neg_nonpos_of_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 2) :
    airyG (-z) ≤ 0 := by
  unfold airyG
  have hs := summable_airyG (-z)
  rw [tsum_pair_nat hs]
  refine tsum_nonpos (fun k => ?_)
  have hpow1 : (-z) ^ (3 * (2 * k) + 1) = -(z ^ (6 * k + 1)) := by
    rw [show 3 * (2 * k) + 1 = 6 * k + 1 by omega, pow_succ,
      show 6 * k = 2 * (3 * k) by omega, pow_mul, neg_sq, ← pow_mul,
      show 2 * (3 * k) = 6 * k by omega]
    ring
  have hpow2 : (-z) ^ (3 * (2 * k + 1) + 1) = z ^ (6 * k + 1) * z ^ 3 := by
    rw [show 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) by omega, pow_mul, neg_sq, ← pow_mul,
      show 2 * (3 * k + 2) = (6 * k + 1) + 3 by omega, pow_add]
  rw [hpow1, hpow2]
  have hrec := airyB_recurrence (2 * k)
  have hden_ge : (12 : ℝ) ≤ ((3 * (2 * k + 1) + 1 : ℕ) : ℝ) * ((3 * (2 * k + 1) : ℕ) : ℝ) := by
    have : 12 ≤ (3 * (2 * k + 1) + 1) * (3 * (2 * k + 1)) := by nlinarith
    exact_mod_cast this
  have hz3 : z ^ 3 ≤ 27 / 8 := by
    have := pow_le_pow_left₀ hz0 hz1 3; norm_num at this; exact this
  have hB_le : airyB (2 * k + 1) * z ^ 3 ≤ airyB (2 * k) := by
    have h1 : airyB (2 * k + 1) * z ^ 3 ≤ airyB (2 * k + 1) * 12 := by
      nlinarith [airyB_pos (2 * k + 1)]
    have h2 : airyB (2 * k + 1) * 12 ≤
        airyB (2 * k + 1) * (((3 * (2 * k + 1) + 1 : ℕ) : ℝ) * ((3 * (2 * k + 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hden_ge (le_of_lt (airyB_pos (2 * k + 1)))
    have h3 : airyB (2 * k + 1) * (((3 * (2 * k + 1) + 1 : ℕ) : ℝ) * ((3 * (2 * k + 1) : ℕ) : ℝ)) =
        airyB (2 * k) := by rw [← hrec]; ring
    linarith
  nlinarith [pow_nonneg hz0 (6 * k + 1)]

theorem airyAi_pos_on_Icc_zero_three_halves {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 2) :
    0 < airyAi (-z) := by
  unfold airyAi
  have hF := airyF_neg_ge_of_Icc hz0 hz1
  have hG := airyG_neg_nonpos_of_Icc hz0 hz1
  nlinarith [airyC1_pos, airyC2_pos]

theorem airyAi_zero_pos : 0 < airyAi 0 := by
  simpa using airyAi_pos_on_Icc_zero_three_halves (z := 0) (by norm_num) (by norm_num)

/-- General Picone identity: if `u > 0` satisfies `u'' = V u` on `[a, b]` and `φ(a) = φ(b) = 0`,
then `0 ≤ ∫_a^b ((φ')^2 + V φ^2)`. -/
theorem picone_nonneg {a b : ℝ} (hab : a ≤ b)
    {u u' V φ φ' : ℝ → ℝ}
    (hu_pos : ∀ x ∈ Set.Icc a b, 0 < u x)
    (hu : ∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x)
    (hu' : ∀ x ∈ Set.Icc a b, HasDerivAt u' (V x * u x) x)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hcont_V : ContinuousOn V (Set.Icc a b))
    (hcont_φ' : ContinuousOn φ' (Set.Icc a b))
    (hcont_u' : ContinuousOn u' (Set.Icc a b)) :
    0 ≤ ∫ x in a..b, (φ' x ^ 2 + V x * φ x ^ 2) := by
  let F : ℝ → ℝ := fun x => (u' x / u x) * φ x ^ 2
  let G : ℝ → ℝ := fun x =>
    φ' x ^ 2 + V x * φ x ^ 2 - (φ' x - (u' x / u x) * φ x) ^ 2
  have hF_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (G x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hux : u x ≠ 0 := ne_of_gt (hu_pos x hx)
    have hq : HasDerivAt (fun t => u' t / u t)
        ((V x * u x * u x - u' x * u' x) / (u x) ^ 2) x :=
      (hu' x hx).div (hu x hx) hux
    have hφ2 : HasDerivAt (fun t => φ t ^ 2) (2 * φ x * φ' x) x := by
      refine ((hφ x hx).pow 2).congr_deriv ?_
      simp [mul_comm, mul_assoc]
    have hmul := hq.mul hφ2
    refine hmul.congr_deriv ?_
    simp only [G]
    field_simp [hux]
    ring
  have hcont_u : ContinuousOn u (Set.Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hcont_φ : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hcont_G : ContinuousOn G (Set.Icc a b) := by
    have hq : ContinuousOn (fun x => u' x / u x) (Set.Icc a b) :=
      hcont_u'.div hcont_u (fun x hx => ne_of_gt (hu_pos x hx))
    exact ((hcont_φ'.pow 2).add (hcont_V.mul (hcont_φ.pow 2))).sub
      ((hcont_φ'.sub (hq.mul hcont_φ)).pow 2)
  have hcont_rhs : ContinuousOn (fun x => φ' x ^ 2 + V x * φ x ^ 2) (Set.Icc a b) :=
    (hcont_φ'.pow 2).add (hcont_V.mul (hcont_φ.pow 2))
  have hftc : ∫ x in a..b, G x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_G.intervalIntegrable_of_Icc hab)
  have hF0 : F b - F a = 0 := by simp [F, hφa, hφb]
  have hle : ∫ x in a..b, G x ≤ ∫ x in a..b, (φ' x ^ 2 + V x * φ x ^ 2) := by
    refine intervalIntegral.integral_mono_on hab
      (hcont_G.intervalIntegrable_of_Icc hab) (hcont_rhs.intervalIntegrable_of_Icc hab) ?_
    intro x _
    simp only [G]
    nlinarith [sq_nonneg (φ' x - u' x / u x * φ x)]
  linarith [hftc, hF0]

/-- Existence of a zero of `Ai(-z)` in `(3/2, 39/10]` via Picone's identity on `[1, 39/10]`. -/
theorem exists_airyAi_neg_zero : ∃ z ∈ Set.Icc (3 / 2 : ℝ) (39 / 10 : ℝ), airyAi (-z) = 0 := by
  have hex_le : ∃ z ∈ Set.Icc (1 : ℝ) (39 / 10 : ℝ), airyAi (-z) ≤ 0 := by
    by_contra h
    push Not at h
    let u : ℝ → ℝ := fun z => airyAi (-z)
    let u' : ℝ → ℝ := fun z => -airyAi' (-z)
    let V : ℝ → ℝ := fun z => -z
    let φ : ℝ → ℝ := fun z => (z - 1) * (39 / 10 - z)
    let φ' : ℝ → ℝ := fun z => 49 / 10 - 2 * z
    have hpic : 0 ≤ ∫ z in (1 : ℝ)..(39 / 10 : ℝ), (φ' z ^ 2 + V z * φ z ^ 2) := by
      refine picone_nonneg (u := u) (u' := u') (V := V) (φ := φ) (φ' := φ')
        (by norm_num) h ?_ ?_ ?_ (by simp [φ]) (by simp [φ]) ?_ ?_ ?_
      · intro z _
        have h1 := (hasDerivAt_airyAi (-z)).comp z (hasDerivAt_neg z)
        simpa [u, u', Function.comp_def] using h1
      · intro z _
        have h1 := ((hasDerivAt_airyAi' (-z)).comp z (hasDerivAt_neg z)).neg
        refine h1.congr_deriv ?_
        simp [V, u]
      · intro z _
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 z := (hasDerivAt_id z).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => 39 / 10 - t) (-1) z := by
          have h := (hasDerivAt_id z).neg.const_add (39 / 10 : ℝ)
          simpa [sub_eq_add_neg] using h
        refine (h1.mul h2).congr_deriv ?_
        simp [φ']; ring
      · exact continuousOn_neg
      · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_airyAi'.comp continuous_neg).neg.continuousOn
    let P : ℝ → ℝ := fun z =>
      (49 / 10 : ℝ) ^ 2 * z - (49 / 10 : ℝ) * 2 * z ^ 2 + (4 / 3 : ℝ) * z ^ 3
      - ((1 / 6 : ℝ) * z ^ 6 - (98 / 50 : ℝ) * z ^ 5 + (3181 / 400 : ℝ) * z ^ 4
          - (3822 / 300 : ℝ) * z ^ 3 + (1521 / 200 : ℝ) * z ^ 2)
    have hP : ∀ z ∈ Set.uIcc (1 : ℝ) (39 / 10 : ℝ),
        HasDerivAt P (φ' z ^ 2 + V z * φ z ^ 2) z := by
      intro z _
      dsimp only [P, φ', V, φ]
      have hd :=
        ((((((hasDerivAt_id z).const_mul ((49 / 10 : ℝ) ^ 2)).sub
          (((hasDerivAt_pow 2 z).const_mul ((49 / 10 : ℝ) * 2)))).add
          ((hasDerivAt_pow 3 z).const_mul (4 / 3 : ℝ))).sub
          ((((((hasDerivAt_pow 6 z).const_mul (1 / 6 : ℝ)).sub
            ((hasDerivAt_pow 5 z).const_mul (98 / 50 : ℝ))).add
            ((hasDerivAt_pow 4 z).const_mul (3181 / 400 : ℝ))).sub
            ((hasDerivAt_pow 3 z).const_mul (3822 / 300 : ℝ))).add
            ((hasDerivAt_pow 2 z).const_mul (1521 / 200 : ℝ)))))
      refine hd.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      norm_num
      ring
    have hint : ∫ z in (1 : ℝ)..(39 / 10 : ℝ), (φ' z ^ 2 + V z * φ z ^ 2) =
        P (39 / 10) - P 1 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt hP ?_
      exact (((continuous_const.sub (continuous_const.mul continuous_id)).pow 2).add
        (continuous_neg.mul (((continuous_id.sub continuous_const).mul
          (continuous_const.sub continuous_id)).pow 2))).intervalIntegrable _ _
    have hval : P (39 / 10) - P 1 < 0 := by norm_num [P]
    linarith
  rcases hex_le with ⟨z₁, hz₁, hle⟩
  have hge32 : 3 / 2 ≤ z₁ := by
    by_contra hlt
    push Not at hlt
    have hpos := airyAi_pos_on_Icc_zero_three_halves (by linarith [hz₁.1]) (le_of_lt hlt)
    linarith
  have hcont : ContinuousOn (fun z => airyAi (-z)) (Set.Icc (3 / 2 : ℝ) z₁) :=
    (continuous_airyAi.comp continuous_neg).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (airyAi (-z₁)) (airyAi (-(3 / 2 : ℝ))) :=
    ⟨hle, le_of_lt (airyAi_pos_on_Icc_zero_three_halves (by norm_num) (by norm_num))⟩
  rcases intermediate_value_Icc' hge32 hcont h0_mem with ⟨z, hz, hzero⟩
  exact ⟨z, ⟨hz.1, hz.2.trans hz₁.2⟩, hzero⟩

theorem airyFirstZero_ge_three_halves : (3 / 2 : ℝ) ≤ airyFirstZero := by
  unfold airyFirstZero
  rcases exists_airyAi_neg_zero with ⟨z₀, hz₀, hzero₀⟩
  have hne : {z : ℝ | 0 < z ∧ airyAi (-z) = 0}.Nonempty :=
    ⟨z₀, by linarith [hz₀.1], hzero₀⟩
  refine le_csInf hne ?_
  intro z hz
  by_contra hlt
  push Not at hlt
  have hpos := airyAi_pos_on_Icc_zero_three_halves (le_of_lt hz.1) (le_of_lt hlt)
  linarith [hz.2]

theorem airyFirstZero_pos : 0 < airyFirstZero := by
  linarith [airyFirstZero_ge_three_halves]

theorem airyFirstZero_le_39_10 : airyFirstZero ≤ 39 / 10 := by
  unfold airyFirstZero
  rcases exists_airyAi_neg_zero with ⟨z₀, hz₀, hzero₀⟩
  have hbdd : BddBelow {z : ℝ | 0 < z ∧ airyAi (-z) = 0} := ⟨0, fun _ h => le_of_lt h.1⟩
  exact (csInf_le hbdd ⟨by linarith [hz₀.1], hzero₀⟩).trans hz₀.2

theorem airyFirstZero_lt_four : airyFirstZero < 4 := by
  linarith [airyFirstZero_le_39_10]

theorem airyAi_neg_airyFirstZero : airyAi (-airyFirstZero) = 0 := by
  let S : Set ℝ := {z : ℝ | 0 < z ∧ airyAi (-z) = 0}
  rcases exists_airyAi_neg_zero with ⟨z₀, hz₀, hzero₀⟩
  have hne : S.Nonempty := ⟨z₀, by linarith [hz₀.1], hzero₀⟩
  have hbdd : BddBelow S := ⟨0, fun _ h => le_of_lt h.1⟩
  have hmem_cl : airyFirstZero ∈ closure S := csInf_mem_closure hne hbdd
  have hclosed : IsClosed {z : ℝ | airyAi (-z) = 0} :=
    isClosed_eq (continuous_airyAi.comp continuous_neg) continuous_const
  have hsub : S ⊆ {z : ℝ | airyAi (-z) = 0} := fun _ h => h.2
  exact hclosed.closure_subset_iff.mpr hsub hmem_cl

/-- Strict positivity of `Ai(-z)` on `[0, z₁)`. -/
theorem airyAi_neg_pos_of_lt_airyFirstZero {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < airyFirstZero) :
    0 < airyAi (-z) := by
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (fun t => airyAi (-t)) (Set.Icc 0 z) :=
    (continuous_airyAi.comp continuous_neg).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (airyAi (-z)) (airyAi (-0)) :=
    ⟨hle, le_of_lt (by simpa using airyAi_zero_pos)⟩
  rcases intermediate_value_Icc' hz0 hcont h0_mem with ⟨w, hw, hw0⟩
  have hw_pos : 0 < w := by
    by_contra h
    have : w = 0 := le_antisymm (not_lt.mp h) hw.1
    rw [this] at hw0
    simp only [neg_zero] at hw0
    linarith [airyAi_zero_pos]
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ airyAi (-t) = 0} := ⟨0, fun _ h => le_of_lt h.1⟩
  have hle_inf : airyFirstZero ≤ w := csInf_le hbdd ⟨hw_pos, hw0⟩
  linarith [hw.2]

end IsingParticleCounting.Proofs
