-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Rows
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.StarOrder

@[expose] public section

/-!
# Spectral subspaces of a self-adjoint contraction

Rules for `funOf` and for the spectral subspace `specAbove T c` of the values in `[c, ∞)`.
-/

namespace IsingParticleCounting

open scoped InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {T : X →L[ℂ] X}

theorem mem_specAbove {c : ℝ} {v : X} :
    v ∈ specAbove T c ↔ ∀ g : ℝ → ℝ, Continuous g → (∀ x, c ≤ x → g x = 0) → funOf g T v = 0 := by
  simp only [specAbove, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Subtype.forall]
  exact ⟨fun h g hg h0 => h g ⟨hg, h0⟩, fun h g hg => h g hg.1 hg.2⟩

theorem funOf_mul (hT : IsSelfAdjoint T) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (v : X) :
    funOf (fun x => f x * g x) T v = funOf f T (funOf g T v) := by
  unfold funOf
  rw [cfc_mul f g T hf.continuousOn hg.continuousOn]
  rfl

theorem funOf_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (v : X) :
    funOf (fun x => f x - g x) T v = funOf f T v - funOf g T v := by
  unfold funOf
  rw [cfc_sub f g T hf.continuousOn hg.continuousOn]
  rfl

theorem funOf_one (hT : IsSelfAdjoint T) (v : X) : funOf (fun _ => 1) T v = v := by
  unfold funOf
  rw [cfc_const_one ℝ T]
  rfl

theorem funOf_const (hT : IsSelfAdjoint T) (r : ℝ) (v : X) : funOf (fun _ => r) T v = (r : ℂ) • v := by
  unfold funOf
  rw [cfc_const r T, Algebra.algebraMap_eq_smul_one]
  exact (Complex.coe_smul r v).symm

theorem funOf_pow (hT : IsSelfAdjoint T) (n : ℕ) (v : X) : funOf (fun x => x ^ n) T v = (T ^ n) v := by
  unfold funOf
  rw [cfc_pow_id T n]

/-- Two functions that agree on `[c, ∞)` act in the same way on the spectral subspace. -/
theorem funOf_congr_of_mem {c : ℝ} {v : X} (hv : v ∈ specAbove T c) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, c ≤ x → f x = g x) : funOf f T v = funOf g T v := by
  have := mem_specAbove.1 hv (fun x => f x - g x) (hf.sub hg) fun x hx => by rw [h x hx, sub_self]
  rwa [funOf_sub hf hg, sub_eq_zero] at this

theorem commute_funOf (T : X →L[ℂ] X) (g : ℝ → ℝ) : Commute T (funOf g T) := ((Commute.refl T).cfc_real g).symm

/-- The spectral subspace is invariant under every operator that commutes with `T`. -/
theorem specAbove_invariant {c : ℝ} {B : X →L[ℂ] X} (hB : Commute T B) {v : X} (hv : v ∈ specAbove T c) :
    B v ∈ specAbove T c := by
  refine mem_specAbove.2 fun g hg h0 => ?_
  have h1 : Commute (cfc g T) B := hB.cfc_real g
  have h2 := congrArg (fun A : X →L[ℂ] X => A v) h1.eq
  change funOf g T (B v) = B (funOf g T v) at h2
  rw [h2, mem_specAbove.1 hv g hg h0, map_zero]

/-- A function that vanishes on `(-∞, c]` maps into the spectral subspace. -/
theorem funOf_mem_specAbove (hT : IsSelfAdjoint T) {c : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x, x ≤ c → g x = 0) (v : X) : funOf g T v ∈ specAbove T c := by
  refine mem_specAbove.2 fun f hf hf0 => ?_
  rw [← funOf_mul hT hf hg]
  have : (fun x => f x * g x) = fun _ => (0 : ℝ) := by
    funext x
    rcases le_total c x with h | h
    · rw [hf0 x h, zero_mul]
    · rw [h0 x h, mul_zero]
  rw [this, funOf_const hT]
  simp

theorem norm_funOf_le (hT : IsSelfAdjoint T) {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, |g x| ≤ b) (v : X) :
    ‖funOf g T v‖ ≤ b * ‖v‖ :=
  ((funOf g T).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_cfc_le hb fun x _ => by simpa using h x) (norm_nonneg v))

/-- On the spectral subspace of `[c, ∞)`, `c > 0`, the powers of `T` can be inverted, with the norm at most `c^{-n}`. -/
theorem exists_pow_preimage (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c) (n : ℕ) {v : X} (hv : v ∈ specAbove T c) :
    ∃ w ∈ specAbove T c, (T ^ n) w = v ∧ ‖w‖ ≤ (c ^ n)⁻¹ * ‖v‖ := by
  have hpos : ∀ x : ℝ, 0 < max x c := fun x => lt_max_of_lt_right hc
  have hcont : Continuous fun x : ℝ => (max x c ^ n)⁻¹ :=
    ((continuous_id.max continuous_const).pow n).inv₀ fun x => (pow_pos (hpos x) n).ne'
  refine ⟨funOf (fun x => (max x c ^ n)⁻¹) T v, ?_, ?_, ?_⟩
  · refine specAbove_invariant ?_ hv
    exact (Commute.refl T).cfc_real _ |>.symm
  · rw [← funOf_pow hT, ← funOf_mul hT (continuous_pow n) hcont]
    refine (funOf_congr_of_mem hv (f := fun x => x ^ n * (max x c ^ n)⁻¹) (g := fun _ => 1) ((continuous_pow n).mul hcont)
      continuous_const fun x hx => ?_).trans (funOf_one hT v)
    simp only [max_eq_left hx]
    exact mul_inv_cancel₀ (pow_pos (hc.trans_le hx) n).ne'
  · refine norm_funOf_le hT (inv_nonneg.2 (pow_nonneg hc.le n)) (fun x => ?_) v
    rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg (hpos x).le n))]
    exact inv_anti₀ (pow_pos hc n) (pow_le_pow_left₀ hc.le (le_max_right x c) n)

/-- On the spectral subspace of `[c, ∞)`, `c > 0`, the form of `T^n` is at least `c^n`. -/
theorem pow_mul_norm_sq_le (hT : IsSelfAdjoint T) {c : ℝ} (hc : 0 < c) (n : ℕ) {v : X} (hv : v ∈ specAbove T c) :
    c ^ n * ‖v‖ ^ 2 ≤ (⟪v, (T ^ n) v⟫_ℂ).re := by
  have hcont : Continuous fun x : ℝ => max x c ^ n - c ^ n :=
    ((continuous_id.max continuous_const).pow n).sub continuous_const
  have h1 : (T ^ n) v = funOf (fun x => max x c ^ n - c ^ n) T v + ((c ^ n : ℝ) : ℂ) • v := by
    have hmax : Continuous fun x : ℝ => max x c ^ n := (continuous_id.max continuous_const).pow n
    rw [← funOf_const hT, ← funOf_pow hT, funOf_sub (f := fun x => max x c ^ n) (g := fun _ => c ^ n) hmax continuous_const,
      sub_add_cancel]
    exact funOf_congr_of_mem hv (continuous_pow n) hmax fun x hx => by simp only [max_eq_left hx]
  have h2 : (0 : X →L[ℂ] X) ≤ funOf (fun x => max x c ^ n - c ^ n) T :=
    cfc_nonneg fun x _ => sub_nonneg.2 (pow_le_pow_left₀ hc.le (le_max_right x c) n)
  have h3 : 0 ≤ (⟪v, funOf (fun x => max x c ^ n - c ^ n) T v⟫_ℂ).re := by
    have := (ContinuousLinearMap.nonneg_iff_isPositive.1 h2).re_inner_nonneg_right v
    exact this
  rw [h1, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
  have h4 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) v
    simpa using this
  rw [h4]
  linarith

/-- The projection on a closed invariant subspace of a self-adjoint operator commutes with the operator. -/
theorem starProjection_commute (hT : IsSelfAdjoint T) {K : Submodule ℂ X} [K.HasOrthogonalProjection]
    (hK : ∀ v ∈ K, T v ∈ K) (v : X) : K.starProjection (T v) = T (K.starProjection v) := by
  have hsymm : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hK _ (K.starProjection_apply_mem v)) fun w hw => ?_
  rw [← map_sub, hsymm]
  exact Submodule.starProjection_inner_eq_zero v _ (hK w hw)

end IsingParticleCounting
