-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.EndsForm

@[expose] public section

/-!
# The product of two end projections on low energies: the test with the semigroup

For `J = X ∪ F ∪ Z`, `A = X ∪ F`, `B = F ∪ Z` and a vector `f` of low energy, the scalar product of `(E_J - E_A)(E_J - E_B) f` with a unit
vector is bounded by the quadratic form of the semigroup at the time `2 n₁ / R` and the growth of `f` over the time `n₁ / R`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {u : ℝ} {R : ℕ} {X F Z : Finset ℤ}

/-- The weighted inequality of Cauchy and Schwarz for finite sums. -/
theorem sum_mul_mul_le_sqrt {ι : Type*} (s : Finset ι) {p x y : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    ∑ i ∈ s, p i * (x i * y i) ≤ Real.sqrt (∑ i ∈ s, p i * x i ^ 2) * Real.sqrt (∑ i ∈ s, p i * y i ^ 2) := by
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (p i) * x i) fun i => Real.sqrt (p i) * y i
  have h2 : ∀ i, Real.sqrt (p i) * x i * (Real.sqrt (p i) * y i) = p i * (x i * y i) := fun i => by
    have := Real.mul_self_sqrt (hp i)
    calc _ = Real.sqrt (p i) * Real.sqrt (p i) * (x i * y i) := by ring
      _ = _ := by rw [this]
  have h3 : ∀ (x : ι → ℝ) (i : ι), (Real.sqrt (p i) * x i) ^ 2 = p i * x i ^ 2 := fun x i => by rw [mul_pow, Real.sq_sqrt (hp i)]
  simpa only [h2, h3] using h1

open Classical in
theorem norm_inner_ends_le (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) {n₁ : ℕ}
    {bad : (F → Bool) → (F → Bool) → Prop} {η ε θ ρ a : ℝ}
    (H : TwoEnds (fun ω : Trip X F Z => cellPr u R (X ∪ F ∪ Z) (glue X F Z ω)) (fun a f => cellPr u R (X ∪ F) (glue X F Z (a, f, fun _ => false)))
      (fun f z => cellPr u R (F ∪ Z) (glue X F Z (fun _ => false, f, z))) (fun f => cellPr u R F (extendOff F f))
      (fun ω ω' => pairPr u R (n₁ + n₁) (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω'))
      (fun a f a' f' => pairPr u R (n₁ + n₁) (X ∪ F) (glue X F Z (a, f, fun _ => false)) (glue X F Z (a', f', fun _ => false)))
      (fun f z f' z' => pairPr u R (n₁ + n₁) (F ∪ Z) (glue X F Z (fun _ => false, f, z)) (glue X F Z (fun _ => false, f', z')))
      (fun f f' => pairPr u R (n₁ + n₁) F (extendOff F f) (extendOff F f')) bad η ε)
    (hη : η ≤ 1 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hθ0 : 0 < θ) (hθ : θ < 1) {f : RowSpace u R} (hf : f ∈ lowSpace u R a)
    (h1 : ∑ ω, ∑ ω', (if bad ω.2.1 ω'.2.1 then pairPr u R (n₁ + n₁) (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω') else 0) *
      ‖cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) f‖ ^ 2 ≤ ρ)
    (h2 : ∑ ω, ∑ ω', (if bad ω.2.1 ω'.2.1 then pairPr u R (n₁ + n₁) (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω') else 0) *
      ‖cellVal u R (X ∪ F ∪ Z) (glue X F Z ω') f‖ ^ 2 ≤ ρ) {w : RowSpace u R} (hw : ‖w‖ ≤ 1) :
    ‖⟪w, (rowExp u R (X ∪ F ∪ Z : Finset ℤ) - rowExp u R (X ∪ F : Finset ℤ))
      ((rowExp u R (X ∪ F ∪ Z : Finset ℤ) - rowExp u R (F ∪ Z : Finset ℤ)) f)⟫_ℂ‖ ≤
      Real.sqrt (3 * ρ / θ) + Real.sqrt (13 * ε + 6 * η ^ 2 + 2 * θ) * (Real.exp (a * (n₁ / R)) * ‖f‖) := by
  set J := X ∪ F ∪ Z with hJ
  have hAJ : X ∪ F ⊆ J := Finset.subset_union_left
  have hBJ : F ∪ Z ⊆ J := fun i hi => by
    simp only [hJ, Finset.mem_union] at hi ⊢
    tauto
  have hAJ' : ((X ∪ F : Finset ℤ) : Set ℤ) ⊆ (J : Set ℤ) := Finset.coe_subset.2 hAJ
  have hBJ' : ((F ∪ Z : Finset ℤ) : Set ℤ) ⊆ (J : Set ℤ) := Finset.coe_subset.2 hBJ
  -- the vector `v`, orthogonal to the functions of the spins on `A` and on `B` up to the correlation of the ends
  set y : RowSpace u R := rowExp u R J w - rowExp u R (X ∪ F : Finset ℤ) w with hy
  set v : RowSpace u R := y - rowExp u R (F ∪ Z : Finset ℤ) y with hv
  have hJy : rowExp u R J y = y := by
    rw [hy, map_sub, rowExp_rowExp_of_subset (Set.Subset.refl _), rowExp_rowExp_of_subset hAJ']
  have hJv : rowExp u R J v = v := by
    rw [hv, map_sub, hJy, rowExp_rowExp_of_subset hBJ']
  have hny : ‖y‖ ≤ 1 := by
    have h3 := norm_sub_rowExp_le (X ∪ F : Finset ℤ) (rowExp u R J w)
    rw [rowExp_rowExp_of_subset' hAJ'] at h3
    exact h3.trans ((norm_rowExp_le _ _).trans hw)
  have hnv : ‖v‖ ≤ 1 := (norm_sub_rowExp_le _ _).trans hny
  have hflip : ⟪w, (rowExp u R J - rowExp u R (X ∪ F : Finset ℤ)) ((rowExp u R J - rowExp u R (F ∪ Z : Finset ℤ)) f)⟫_ℂ = ⟪v, f⟫_ℂ := by
    have hsub : ∀ (A B : RowSpace u R →L[ℂ] RowSpace u R) (g : RowSpace u R), (A - B) g = A g - B g := fun _ _ _ => rfl
    simp only [hsub]
    rw [inner_sub_right, ← inner_rowExp_left, ← inner_rowExp_left, ← inner_sub_left, ← hy, inner_sub_right, ← inner_rowExp_left,
      ← inner_rowExp_left, ← inner_sub_left, hJy]
  rw [hflip]
  -- the values on the triples
  let yv : Trip X F Z → ℂ := fun ω => cellVal u R J (glue X F Z ω) y
  let vv : Trip X F Z → ℂ := fun ω => cellVal u R J (glue X F Z ω) v
  let fv : Trip X F Z → ℂ := fun ω => cellVal u R J (glue X F Z ω) f
  let b : (F → Bool) → (Z → Bool) → ℂ := fun f z => cellVal u R (F ∪ Z) (glue X F Z (fun _ => false, f, z)) y
  let pF : (F → Bool) → ℝ := fun f => cellPr u R F (extendOff F f)
  have k1 : ∀ a f, ∑ z, (cellPr u R J (glue X F Z (a, f, z)) : ℂ) * yv (a, f, z) = 0 := fun a f => by
    simp only [yv]
    rw [sum_cellVal_right hu R hXF hXZ hFZ a f (fun _ => false), hy, inner_sub_right, ← inner_rowExp_left, ← inner_rowExp_left,
      rowExp_cellOne hu R hAJ, rowExp_cellOne hu R (Finset.Subset.refl _), sub_self]
  have k2 : ∀ f z, (cellPr u R (F ∪ Z) (glue X F Z (fun _ => false, f, z)) : ℂ) * b f z =
      ∑ a, (cellPr u R J (glue X F Z (a, f, z)) : ℂ) * yv (a, f, z) := fun f z => by
    simp only [yv, b]
    rw [sum_cellVal_left hu R hXF hXZ hFZ (fun _ => false) f z, cellPr_mul_cellVal hu]
  have k3 : ∀ a f z, vv (a, f, z) = yv (a, f, z) - b f z := fun a f z => by
    simp only [vv, yv, b]
    rw [hv, cellVal_sub, cellVal_rowExp hu R hBJ]
    congr 1
    refine cellVal_congr hu R (fun i hi => ?_) y
    rcases Finset.mem_union.1 hi with h | h
    · rw [glue_mid hXF _ h, glue_mid hXF _ h]
    · rw [glue_right hXZ hFZ _ h, glue_right hXZ hFZ _ h]
  have k4 : ∑ ω, cellPr u R J (glue X F Z ω) * ‖yv ω‖ ^ 2 ≤ 1 := by
    simp only [yv]
    rw [norm_sq_eq_sum_trip hu R hXF hXZ hFZ hJy]
    exact pow_le_one₀ (norm_nonneg _) hny
  have k5 : ∑ ω, cellPr u R J (glue X F Z ω) * ‖vv ω‖ ^ 2 ≤ 1 := by
    simp only [vv]
    rw [norm_sq_eq_sum_trip hu R hXF hXZ hFZ hJv]
    exact pow_le_one₀ (norm_nonneg _) hnv
  -- the vector `v` cut off to the good middles, and its quadratic form
  let hh : RowSpace u R := tripVec u R X F Z (cutBad bad pF θ vv)
  have hform : ‖⟪hh, transfer u R (n₁ + n₁) hh⟫_ℂ‖ ≤ 13 * ε + 6 * η ^ 2 + 2 * θ := by
    simp only [hh]
    rw [inner_transfer_tripVec hu]
    exact H.norm_form_le hη hε0 hε hθ0.le hθ k1 k2 k3 k4 k5
  have hhalf : ‖transfer u R n₁ hh‖ ≤ Real.sqrt (13 * ε + 6 * η ^ 2 + 2 * θ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : ((‖transfer u R n₁ hh‖ ^ 2 : ℝ) : ℂ) = ⟪hh, transfer u R (n₁ + n₁) hh⟫_ℂ := by
      rw [transfer_add hu, ContinuousLinearMap.comp_apply, ← inner_transfer_symm hu, inner_self_eq_norm_sq_to_K]
      simp
    have h4 := congrArg norm h3
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h4
    rw [h4]
    exact hform
  -- the part with few bad partners
  have hgood : ‖⟪hh, f⟫_ℂ‖ ≤ Real.sqrt (13 * ε + 6 * η ^ 2 + 2 * θ) * (Real.exp (a * (n₁ / R)) * ‖f‖) := by
    obtain ⟨g, _, hgf, hg⟩ := exists_lift hu R n₁ hf
    rw [← hgf, ← inner_transfer_symm hu]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hgf]
    exact mul_le_mul hhalf hg (norm_nonneg _) (Real.sqrt_nonneg _)
  -- the rest
  have hrest : ‖⟪v, f⟫_ℂ - ⟪hh, f⟫_ℂ‖ ≤ Real.sqrt (3 * ρ / θ) := by
    have h3 : ⟪v, f⟫_ℂ - ⟪hh, f⟫_ℂ = ∑ ω, (cellPr u R J (glue X F Z ω) : ℂ) * (conj (vv ω - cutBad bad pF θ vv ω) * fv ω) := by
      rw [inner_eq_sum_trip hu R hXF hXZ hFZ hJv, inner_tripVec hu, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp only [vv, fv, map_sub]
      ring
    have h4 : ∀ ω, ‖(cellPr u R J (glue X F Z ω) : ℂ) * (conj (vv ω - cutBad bad pF θ vv ω) * fv ω)‖ ≤
        cellPr u R J (glue X F Z ω) * (‖vv ω‖ * if FewBad bad pF θ ω.2.1 then 0 else ‖fv ω‖) := fun ω => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (cellPr_pos hu R _ _).le, RCLike.norm_conj]
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (cellPr_pos hu R _ _).le
      by_cases hω : FewBad bad pF θ ω.2.1 <;> simp [cutBad, hω]
    have h5 := H.sum_not_fewBad_le hη hθ0 fv h1 h2
    rw [h3]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ω _ => h4 ω).trans ?_)
    refine (sum_mul_mul_le_sqrt _ fun ω => (cellPr_pos hu R _ _).le).trans ?_
    have h6 : Real.sqrt (∑ ω, cellPr u R J (glue X F Z ω) * ‖vv ω‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 k5
    have h7 : Real.sqrt (∑ ω, cellPr u R J (glue X F Z ω) * (if FewBad bad pF θ ω.2.1 then 0 else ‖fv ω‖) ^ 2) ≤ Real.sqrt (3 * ρ / θ) := by
      refine Real.sqrt_le_sqrt (le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h5)
      by_cases hω : FewBad bad pF θ ω.2.1 <;> simp [pF, hω]
    calc _ ≤ 1 * Real.sqrt (3 * ρ / θ) := mul_le_mul h6 h7 (Real.sqrt_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc ‖⟪v, f⟫_ℂ‖ = ‖(⟪v, f⟫_ℂ - ⟪hh, f⟫_ℂ) + ⟪hh, f⟫_ℂ‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hrest hgood)

end IsingParticleCounting
