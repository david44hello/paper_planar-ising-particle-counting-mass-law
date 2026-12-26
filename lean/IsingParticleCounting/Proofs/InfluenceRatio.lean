-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceCov

@[expose] public section

/-!
# The influence of the sign of the boundary: monotonicity

On a finite graph let `J, b, k ≥ 0`. The boundary acts as the field `b` or `-b`. The influence on the spin `x` is the difference
`spinInfl J b k x` of its means in the fields `k + b` and `k - b`, and `logZRatio J b k` is the logarithm of the quotient of the two
partition functions. The influence decreases if `k` increases. Therefore `logZRatio` is a concave and submodular function of `k`.
-/

open Finset Filter Topology

namespace LatticeGibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The influence of the sign of the boundary field `b` on the mean of the spin at `x`. -/
noncomputable def spinInfl (J : V → V → ℝ) (b k : V → ℝ) (x : V) : ℝ :=
  spinMean J (fun v => k v + b v) x - spinMean J (fun v => k v - b v) x

/-- The logarithm of the quotient of the partition functions for the two signs of the boundary field. -/
noncomputable def logZRatio (J : V → V → ℝ) (b k : V → ℝ) : ℝ :=
  Real.log (partitionFn J fun v => k v + b v) - Real.log (partitionFn J fun v => k v - b v)

omit [DecidableEq V] in
omit [DecidableEq V] in
theorem weight_add_field (J : V → V → ℝ) (g d : V → ℝ) (t : ℝ) (σ : V → Bool) :
    weight J (fun v => g v + t * d v) σ = weight J g σ * Real.exp (t * linearSpin d σ) := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  simp only [interaction, linearSpin, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_assoc]

theorem hasDerivAt_log_partitionFn (J : V → V → ℝ) (g d : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => Real.log (partitionFn J fun v => g v + t * d v))
      (∑ x, d x * spinMean J (fun v => g v + s * d v) x) s := by
  have hZ : HasDerivAt (fun t => partitionFn J fun v => g v + t * d v)
      (∑ σ : V → Bool, weight J (fun v => g v + s * d v) σ * linearSpin d σ) s := by
    unfold partitionFn
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have e : (fun t => weight J (fun v => g v + t * d v) σ) = fun t => weight J g σ * Real.exp (t * linearSpin d σ) :=
      funext fun t => weight_add_field J g d t σ
    rw [e, weight_add_field]
    have h1 : HasDerivAt (fun t : ℝ => t * linearSpin d σ) (linearSpin d σ) s := by
      simpa using (hasDerivAt_id s).mul_const (linearSpin d σ)
    refine (h1.exp.const_mul (weight J g σ)).congr_deriv ?_
    ring
  refine (hZ.log (partitionFn_pos _ _).ne').congr_deriv ?_
  rw [← gibbsMean_linearSpin, gibbsMean]

theorem hasDerivAt_logZRatio (J : V → V → ℝ) (b k d : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => logZRatio J b fun v => k v + t * d v) (∑ x, d x * spinInfl J b (fun v => k v + s * d v) x) s := by
  have h1 := hasDerivAt_log_partitionFn J (fun v => k v + b v) d s
  have h2 := hasDerivAt_log_partitionFn J (fun v => k v - b v) d s
  have e1 : ∀ t : ℝ, (fun v => k v + b v + t * d v) = fun v => k v + t * d v + b v := fun t => funext fun v => by ring
  have e2 : ∀ t : ℝ, (fun v => k v - b v + t * d v) = fun v => k v + t * d v - b v := fun t => funext fun v => by ring
  simp only [e1] at h1
  simp only [e2] at h2
  refine (h1.sub h2).congr_deriv ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [spinInfl]; ring

section Bounds

variable {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
include hJ hb

theorem spinInfl_nonneg (k : V → ℝ) (x : V) : 0 ≤ spinInfl J b k x :=
  sub_nonneg.2 (spinMean_mono J hJ (fun v => by linarith [hb v]) x)

/-- The influence decreases if the field increases. -/
theorem spinInfl_anti {k k' : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hkk : ∀ v, k v ≤ k' v) (x : V) :
    spinInfl J b k' x ≤ spinInfl J b k x := by
  let d : V → ℝ := fun v => k' v - k v
  let f : ℝ → ℝ := fun t => spinInfl J b (fun v => k v + t * d v) x
  let D : ℝ → ℝ := fun s => ∑ y, d y * (spinCov J (fun v => k v + s * d v + b v) x y - spinCov J (fun v => k v + s * d v - b v) x y)
  have hf : ∀ s, HasDerivAt f (D s) s := by
    intro s
    have h1 := hasDerivAt_spinMean_field J (fun v => k v + b v) d x s
    have h2 := hasDerivAt_spinMean_field J (fun v => k v - b v) d x s
    have e1 : ∀ t : ℝ, (fun v => k v + b v + t * d v) = fun v => k v + t * d v + b v := fun t => funext fun v => by ring
    have e2 : ∀ t : ℝ, (fun v => k v - b v + t * d v) = fun v => k v + t * d v - b v := fun t => funext fun v => by ring
    simp only [e1] at h1
    simp only [e2] at h2
    refine (h1.sub h2).congr_deriv ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope f D (show (0 : ℝ) < 1 from zero_lt_one)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have hD : D s ≤ 0 := Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hkk y))
    (sub_nonpos.2 (GHS.spinCov_add_le_sub J hJ (fun v => k v + s * d v) b
      (fun v => add_nonneg (hk v) (mul_nonneg hs.1.le (sub_nonneg.2 (hkk v)))) hb x y))
  have h0 : f 0 = spinInfl J b k x := by simp [f]
  have h1 : f 1 = spinInfl J b k' x := by simp [f, d]
  rw [heq, h0, h1] at hD
  linarith

/-- The increment of `logZRatio` is at most the influence at the start. -/
theorem logZRatio_sub_le {k d : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hd : ∀ v, 0 ≤ d v) :
    logZRatio J b (fun v => k v + d v) - logZRatio J b k ≤ ∑ x, d x * spinInfl J b k x := by
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun t => logZRatio J b fun v => k v + t * d v) _ (show (0 : ℝ) < 1 from zero_lt_one)
    (fun t _ => (hasDerivAt_logZRatio J b k d t).continuousAt.continuousWithinAt) (fun t _ => hasDerivAt_logZRatio J b k d t)
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at heq
  rw [← heq]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (spinInfl_anti hJ hb hk (fun v => le_add_of_nonneg_right (mul_nonneg hs.1.le (hd v))) x) (hd x)

/-- The increment of `logZRatio` is at least the influence at the end. -/
theorem le_logZRatio_sub {k d : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hd : ∀ v, 0 ≤ d v) :
    ∑ x, d x * spinInfl J b (fun v => k v + d v) x ≤ logZRatio J b (fun v => k v + d v) - logZRatio J b k := by
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope (fun t => logZRatio J b fun v => k v + t * d v) _ (show (0 : ℝ) < 1 from zero_lt_one)
    (fun t _ => (hasDerivAt_logZRatio J b k d t).continuousAt.continuousWithinAt) (fun t _ => hasDerivAt_logZRatio J b k d t)
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at heq
  rw [← heq]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (spinInfl_anti hJ hb (fun v => add_nonneg (hk v) (mul_nonneg hs.1.le (hd v)))
      (fun v => by nlinarith [hs.2, hd v]) x) (hd x)

/-- The increment of `logZRatio` decreases if the field at the start increases. -/
theorem logZRatio_sub_anti {k k' d : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hkk : ∀ v, k v ≤ k' v) (hd : ∀ v, 0 ≤ d v) :
    logZRatio J b (fun v => k' v + d v) - logZRatio J b k' ≤ logZRatio J b (fun v => k v + d v) - logZRatio J b k := by
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope
    (fun t => (logZRatio J b fun v => k v + t * d v) - logZRatio J b fun v => k' v + t * d v) _ (show (0 : ℝ) < 1 from zero_lt_one)
    (fun t _ => ((hasDerivAt_logZRatio J b k d t).sub (hasDerivAt_logZRatio J b k' d t)).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_logZRatio J b k d t).sub (hasDerivAt_logZRatio J b k' d t))
  simp only [one_mul, zero_mul, add_zero, sub_zero, div_one] at heq
  have h1 : ∑ x, d x * spinInfl J b (fun v => k' v + s * d v) x ≤ ∑ x, d x * spinInfl J b (fun v => k v + s * d v) x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (spinInfl_anti hJ hb (fun v => add_nonneg (hk v) (mul_nonneg hs.1.le (hd v))) (fun v => by linarith [hkk v]) x) (hd x)
  linarith

theorem logZRatio_le_add {k d : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hd : ∀ v, 0 ≤ d v) :
    logZRatio J b k ≤ logZRatio J b fun v => k v + d v := by
  have h1 := le_logZRatio_sub hJ hb hk hd
  have h2 : 0 ≤ ∑ x, d x * spinInfl J b (fun v => k v + d v) x :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hd x) (spinInfl_nonneg hJ hb _ x)
  linarith

end Bounds

theorem partitionFn_neg (J : V → V → ℝ) (g : V → ℝ) : partitionFn J (fun v => -g v) = partitionFn J g := by
  unfold partitionFn
  have hinv : Function.Involutive fun (σ : V → Bool) v => !σ v := fun σ => by funext v; simp
  rw [← Equiv.sum_comp hinv.toPerm]
  exact Finset.sum_congr rfl fun σ _ => weight_flip J g σ

/-- Without a field the two partition functions are equal. -/
theorem logZRatio_zero (J : V → V → ℝ) (b : V → ℝ) : logZRatio J b (fun _ => 0) = 0 := by
  have : (fun v => (0 : ℝ) - b v) = fun v => -(0 + b v) := funext fun v => by ring
  rw [logZRatio, this, partitionFn_neg, sub_self]

/-- Without a field the influence is twice the mean in the field of the boundary. -/
theorem spinInfl_zero (J : V → V → ℝ) (b : V → ℝ) (x : V) : spinInfl J b (fun _ => 0) x = 2 * spinMean J (fun v => 0 + b v) x := by
  have : (fun v => (0 : ℝ) - b v) = fun v => -(0 + b v) := funext fun v => by ring
  rw [spinInfl, this, spinMean_neg]
  ring

end LatticeGibbs
