-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Gap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# A gap from the decay of correlations on a dense subspace, in a complex Hilbert space

`T` is a symmetric contraction that fixes the unit vector `e`. If the correlations of the vectors of a dense subspace decay at the rate `r`,
with constants that depend on the vector, then `‖T f‖ ≤ r ‖f‖` for all `f` orthogonal to `e`.
-/

namespace IsingParticleCounting

open Filter Topology TransferGap
open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem gap_of_dense_correlations (T : X →L[ℂ] X) (hT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hc : ∀ x, ‖T x‖ ≤ ‖x‖) {e : X} (he : ‖e‖ = 1)
    (hTe : T e = e) {D : Submodule ℂ X} (hD : Dense (D : Set X)) {r : ℝ} (hr : 0 < r)
    (h : ∀ v ∈ D, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖⟪v, (T ^ n) v⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, v⟫_ℂ‖ ≤ C * r ^ n) {f : X} (hf : ⟪e, f⟫_ℂ = 0) :
    ‖T f‖ ≤ r * ‖f‖ := by
  let _ : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  have hre : ∀ x y : X, ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := fun x y => rfl
  have hpow : ∀ (S : X →L[ℂ] X) (n : ℕ) (x : X), (S ^ (n + 1)) x = S ((S ^ n) x) := fun S n x => by rw [pow_succ']; rfl
  -- `B = T² - ⟨e, ·⟩ e`
  set P : X →L[ℂ] X := (innerSL ℂ e).smulRight e with hP
  have hPx : ∀ x, P x = ⟪e, x⟫_ℂ • e := fun x => by simp [hP]
  set B : X →L[ℂ] X := T ^ 2 - P with hB
  have hBx : ∀ x, B x = T (T x) - ⟪e, x⟫_ℂ • e := fun x => by
    rw [hB]; change (T ^ 2) x - P x = _; rw [hPx, pow_two]; rfl
  have heT : ∀ x, ⟪e, T x⟫_ℂ = ⟪e, x⟫_ℂ := fun x => by rw [← hT, hTe]
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  have hBpow : ∀ n : ℕ, 1 ≤ n → ∀ x, (B ^ n) x = (T ^ (2 * n)) x - ⟪e, x⟫_ℂ • e := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro x; rw [pow_one, hBx, mul_one, pow_two]; rfl
    | succ n hn ih =>
      intro x
      rw [hpow, ih, hBx, map_sub, map_sub, map_smul, map_smul, hTe, hTe, inner_sub_right,
        inner_smul_right, hee, mul_one]
      have h1 : ⟪e, (T ^ (2 * n)) x⟫_ℂ = ⟪e, x⟫_ℂ := by
        generalize 2 * n = k
        induction k with
        | zero => simp
        | succ k ihk => rw [hpow, heT, ihk]
      rw [h1, sub_self, zero_smul, sub_zero, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, hpow, hpow]
  set A : X →L[ℝ] X := B.restrictScalars ℝ with hA
  have hAx : ∀ x, A x = B x := fun x => rfl
  have hApow : ∀ (n : ℕ) x, (A ^ n) x = (B ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [hpow, ← ih, pow_succ']; rfl
  have hcs : ∀ x, ‖⟪e, x⟫_ℂ‖ ≤ ‖x‖ := fun x => by
    have := norm_inner_le_norm (𝕜 := ℂ) e x; rwa [he, one_mul] at this
  have hpos : PositiveContraction A := by
    refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_⟩
    · rw [hre, hre, hAx, hAx, hBx, hBx, inner_sub_left, inner_sub_right, hT, hT, inner_smul_left, inner_smul_right,
        inner_conj_symm, mul_comm]
    · rw [hre, hAx, hBx, inner_sub_right, ← hT, inner_smul_right, inner_self_eq_norm_sq_to_K, ← inner_conj_symm x e, Complex.sub_re]
      have h1 : (⟪e, x⟫_ℂ * (starRingEnd ℂ) ⟪e, x⟫_ℂ).re = ‖⟪e, x⟫_ℂ‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h2 : (((‖T x‖ : ℝ) : ℂ) ^ 2).re = ‖T x‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have h3 := hcs (T x)
      rw [heT] at h3
      have h4 : ‖⟪e, x⟫_ℂ‖ ^ 2 ≤ ‖T x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [h1]
      refine sub_nonneg.2 (h4.trans (le_of_eq ?_))
      exact h2.symm
    · -- the vector without its part along `e` is shorter
      have h1 : A x = T (T (x - ⟪e, x⟫_ℂ • e)) := by
        rw [hAx, hBx, map_sub, map_sub, map_smul, map_smul, hTe, hTe]
      rw [h1]
      refine (hc _).trans ((hc _).trans ?_)
      have h2 : ‖x - ⟪e, x⟫_ℂ • e‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪e, x⟫_ℂ‖ ^ 2 := by
        have h3 := norm_add_sq (𝕜 := ℂ) (x - ⟪e, x⟫_ℂ • e) (⟪e, x⟫_ℂ • e)
        rw [sub_add_cancel, inner_smul_right, inner_sub_left, inner_smul_left, hee, inner_conj_symm, mul_one, sub_self, mul_zero, norm_smul,
          he, mul_one] at h3
        simp only [map_zero, mul_zero, add_zero] at h3
        linarith
      exact le_of_sq_le_sq (by rw [h2]; linarith [sq_nonneg ‖⟪e, x⟫_ℂ‖]) (norm_nonneg _)
  have hstep : StepBound A (r ^ 2) := by
    refine hpos.gap_of_dense hD (by positivity) fun v hv => ?_
    obtain ⟨C, hC⟩ := h v hv
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 := hC (2 * n) (by omega)
    rw [pow_mul r] at h1
    refine le_trans ?_ h1
    rw [correlation, hre, hApow, hBpow n hn, inner_sub_right, inner_smul_right, mul_comm ⟪e, v⟫_ℂ]
    exact Complex.re_le_norm _
  have hf2 := hstep f
  have h1 : ‖T f‖ ^ 2 ≤ ‖f‖ * ‖A f‖ := by
    have h2 : ((‖T f‖ : ℝ) : ℂ) ^ 2 = ⟪f, A f⟫_ℂ := by
      rw [hAx, hBx, hf, zero_smul, sub_zero, ← hT, inner_self_eq_norm_sq_to_K]; rfl
    have h3 := norm_inner_le_norm (𝕜 := ℂ) f (A f)
    rw [← h2, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h3
    exact h3
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖T f‖ ^ 2 ≤ ‖f‖ * ‖A f‖ := h1
    _ ≤ ‖f‖ * (r ^ 2 * ‖f‖) := mul_le_mul_of_nonneg_left hf2 (norm_nonneg _)
    _ = (r * ‖f‖) ^ 2 := by ring

/-- The decay of correlations passes from a set of vectors to its span. -/
theorem decay_span (T : X →L[ℂ] X) (e : X) (r : ℝ) {S : Set X}
    (h : ∀ v ∈ S, ∀ w ∈ S, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖⟪v, (T ^ n) w⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, w⟫_ℂ‖ ≤ C * r ^ n) :
    ∀ v ∈ Submodule.span ℂ S, ∀ w ∈ Submodule.span ℂ S, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖⟪v, (T ^ n) w⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, w⟫_ℂ‖ ≤ C * r ^ n := by
  have h1 : ∀ v ∈ S, ∀ w ∈ Submodule.span ℂ S, ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖⟪v, (T ^ n) w⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, w⟫_ℂ‖ ≤ C * r ^ n := by
    intro v hv w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact h v hv w hw
    | zero => exact ⟨0, fun n _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨C, hC⟩ := hx
      obtain ⟨K, hK⟩ := hy
      refine ⟨C + K, fun n hn => ?_⟩
      have e1 : ⟪v, (T ^ n) (x + y)⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, x + y⟫_ℂ =
          (⟪v, (T ^ n) x⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, x⟫_ℂ) + (⟪v, (T ^ n) y⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, y⟫_ℂ) := by
        rw [map_add, inner_add_right, inner_add_right]; ring
      rw [e1, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hC n hn) (hK n hn))
    | smul a x _ hx =>
      obtain ⟨C, hC⟩ := hx
      refine ⟨‖a‖ * C, fun n hn => ?_⟩
      have e1 : ⟪v, (T ^ n) (a • x)⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, a • x⟫_ℂ = a * (⟪v, (T ^ n) x⟫_ℂ - ⟪v, e⟫_ℂ * ⟪e, x⟫_ℂ) := by
        rw [map_smul, inner_smul_right, inner_smul_right]; ring
      rw [e1, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg _)
  intro v hv w hw
  induction hv using Submodule.span_induction with
  | mem v hv => exact h1 v hv w hw
  | zero => exact ⟨0, fun n _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨K, hK⟩ := hy
    refine ⟨C + K, fun n hn => ?_⟩
    have e1 : ⟪x + y, (T ^ n) w⟫_ℂ - ⟪x + y, e⟫_ℂ * ⟪e, w⟫_ℂ =
        (⟪x, (T ^ n) w⟫_ℂ - ⟪x, e⟫_ℂ * ⟪e, w⟫_ℂ) + (⟪y, (T ^ n) w⟫_ℂ - ⟪y, e⟫_ℂ * ⟪e, w⟫_ℂ) := by
      rw [inner_add_left, inner_add_left]; ring
    rw [e1, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC n hn) (hK n hn))
  | smul a x _ hx =>
    obtain ⟨C, hC⟩ := hx
    refine ⟨‖a‖ * C, fun n hn => ?_⟩
    have e1 : ⟪a • x, (T ^ n) w⟫_ℂ - ⟪a • x, e⟫_ℂ * ⟪e, w⟫_ℂ = (starRingEnd ℂ) a * (⟪x, (T ^ n) w⟫_ℂ - ⟪x, e⟫_ℂ * ⟪e, w⟫_ℂ) := by
      rw [inner_smul_left, inner_smul_left]; ring
    rw [e1, norm_mul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC n hn) (norm_nonneg _)

end IsingParticleCounting
