-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# A spectral lower bound for a quadratic form

Let `φ₀, …, φ_{J-1}` be orthonormal eigenvectors of a symmetric form `Q` relative to a
nonnegative symmetric form `B`, with eigenvalues below `Λ`. If `Q ≥ Λ B` on the common kernel of
`J` linear functionals, then `Q ≥ Λ B` on the orthogonal complement of the eigenvectors, and
`Q f f` is at least `∑ λ_i ⟨φ_i, f⟩² + Λ (B f f - ∑ ⟨φ_i, f⟩²)`.
-/

namespace IsingParticleCounting

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Spectral lower bound from as many functionals as eigenvectors.** -/
theorem spectral_lower_bound (Q B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hQs : ∀ f g, Q f g = Q g f) (hBs : ∀ f g, B f g = B g f)
    {J : ℕ} (φ : Fin J → E) (lam : Fin J → ℝ) (Lam : ℝ) (hlt : ∀ i, lam i < Lam)
    (hφ : ∀ i j, B (φ i) (φ j) = if i = j then 1 else 0)
    (heig : ∀ i f, Q (φ i) f = lam i * B (φ i) f)
    (ev : Fin J → E →ₗ[ℝ] ℝ) (hev : ∀ f, (∀ m, ev m f = 0) → Lam * B f f ≤ Q f f) (f : E) :
    ∑ i, lam i * B (φ i) f ^ 2 + Lam * (B f f - ∑ i, B (φ i) f ^ 2) ≤ Q f f := by
  let Φ : (Fin J → ℝ) → E := fun b => ∑ i, b i • φ i
  have hBΦ : ∀ b g, B (Φ b) g = ∑ i, b i * B (φ i) g := fun b g => by
    simp [Φ, map_sum, LinearMap.sum_apply]
  have hQΦ : ∀ b g, Q (Φ b) g = ∑ i, b i * (lam i * B (φ i) g) := fun b g => by
    simp [Φ, map_sum, LinearMap.sum_apply, heig]
  have hφΦ : ∀ i b, B (φ i) (Φ b) = b i := fun i b => by
    simp [Φ, map_sum, hφ]
  have hBΦΦ : ∀ b, B (Φ b) (Φ b) = ∑ i, b i ^ 2 := fun b => by
    rw [hBΦ]; exact sum_congr rfl fun i _ => by rw [hφΦ]; ring
  have hQΦΦ : ∀ b, Q (Φ b) (Φ b) = ∑ i, lam i * b i ^ 2 := fun b => by
    rw [hQΦ]; exact sum_congr rfl fun i _ => by rw [hφΦ]; ring
  -- the functionals separate the span of the eigenvectors
  let M : (Fin J → ℝ) →ₗ[ℝ] (Fin J → ℝ) :=
    (LinearMap.pi ev).comp (∑ i, (LinearMap.proj i : (Fin J → ℝ) →ₗ[ℝ] ℝ).smulRight (φ i))
  have hM : ∀ b m, M b m = ev m (Φ b) := fun b m => by
    simp [M, Φ]
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have h1 := hev (Φ b) fun m => by rw [← hM, hb]; rfl
    rw [hBΦΦ, hQΦΦ, mul_sum] at h1
    have h2 : ∀ i ∈ (univ : Finset (Fin J)), 0 ≤ (Lam - lam i) * b i ^ 2 := fun i _ =>
      mul_nonneg (by linarith [hlt i]) (sq_nonneg _)
    have h3 : ∑ i, (Lam - lam i) * b i ^ 2 ≤ 0 := by
      simp only [sub_mul, sum_sub_distrib]
      linarith
    have h4 := (sum_eq_zero_iff_of_nonneg h2).mp (le_antisymm h3 (sum_nonneg h2))
    funext i
    have h5 := h4 i (mem_univ i)
    have h6 : Lam - lam i ≠ 0 := by linarith [hlt i]
    simpa [h6] using h5
  have hsurj : Function.Surjective M := LinearMap.injective_iff_surjective.mp hinj
  -- remove the components along the eigenvectors, then make the functionals vanish
  let c : Fin J → ℝ := fun i => B (φ i) f
  let r : E := f - Φ c
  have hr : ∀ i, B (φ i) r = 0 := fun i => by
    simp only [r, map_sub, hφΦ, c, sub_self]
  obtain ⟨b, hb⟩ := hsurj (fun m => -ev m r)
  have hexp : ∀ b' : Fin J → ℝ, Q (r + Φ b') (r + Φ b') = Q r r + ∑ i, lam i * b' i ^ 2 ∧
      B (r + Φ b') (r + Φ b') = B r r + ∑ i, b' i ^ 2 := by
    intro b'
    have h1 : Q (Φ b') r = 0 := by rw [hQΦ]; simp [hr]
    have h2 : B (Φ b') r = 0 := by rw [hBΦ]; simp [hr]
    constructor
    · simp only [map_add, LinearMap.add_apply, hQΦΦ, hQs r (Φ b'), h1]
      ring
    · simp only [map_add, LinearMap.add_apply, hBΦΦ, hBs r (Φ b'), h2]
      ring
  have h1 := hev (r + Φ b) fun m => by
    rw [map_add, ← hM, hb]; ring
  rw [(hexp b).1, (hexp b).2] at h1
  have h2 : ∑ i, lam i * b i ^ 2 ≤ Lam * ∑ i, b i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlt i).le (sq_nonneg _)
  have hrr : Lam * B r r ≤ Q r r := by nlinarith
  have hf : r + Φ c = f := by simp [r]
  have h3 := hexp c
  rw [hf] at h3
  have h4 : ∑ i, lam i * c i ^ 2 = ∑ i, lam i * B (φ i) f ^ 2 := rfl
  have h5 : ∑ i, c i ^ 2 = ∑ i, B (φ i) f ^ 2 := rfl
  rw [← h4, ← h5, h3.1, h3.2]
  linarith

end IsingParticleCounting
