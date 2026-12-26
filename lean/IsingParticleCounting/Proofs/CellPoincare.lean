-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.RiccatiPicone

@[expose] public section

/-!
# Poincaré inequality for vanishing cell averages

If a Lipschitz function on a square has mean zero on each of `n²` cells of side `δ`, then the
integral of its square is at most `δ²` times the integral of the squared gradient.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- Cauchy–Schwarz on an interval. -/
theorem sq_intervalIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set I := ∫ x in a..b, g x with hI
  have hd : 0 < b - a := by linarith
  have h1 : 0 ≤ ∫ x in a..b, ((b - a) * g x - I) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have h2 : ∫ x in a..b, ((b - a) * g x - I) ^ 2 =
      (b - a) ^ 2 * (∫ x in a..b, g x ^ 2) - 2 * (b - a) * I * I + (b - a) * I ^ 2 := by
    have h3 : ∀ x, ((b - a) * g x - I) ^ 2 =
        (b - a) ^ 2 * g x ^ 2 - 2 * (b - a) * I * g x + I ^ 2 := fun x => by ring
    simp only [h3]
    rw [intervalIntegral.integral_add ((hg2.const_mul _).sub (hg.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub (hg2.const_mul _) (hg.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← hI]
  rw [h2] at h1
  have h4 : 0 ≤ (b - a) * ((b - a) * (∫ x in a..b, g x ^ 2) - I ^ 2) := by nlinarith
  have h5 := (mul_nonneg_iff_of_pos_left hd).mp h4
  linarith

/-- The derivative of a Lipschitz function and its square are integrable on every interval. -/
theorem _root_.LipschitzWith.intervalIntegrable_deriv {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (a b : ℝ) : IntervalIntegrable (deriv f) volume a b :=
  (LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    hf.lipschitzOnWith).intervalIntegrable_deriv

theorem _root_.LipschitzWith.integral_deriv_eq_sub {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (a b : ℝ) : ∫ x in a..b, deriv f x = f b - f a :=
  (LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    hf.lipschitzOnWith).integral_deriv_eq_sub

/-- The increments of a Lipschitz function are controlled by the energy. -/
theorem _root_.LipschitzWith.sq_sub_le {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) {a b x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x - f y) ^ 2 ≤ (b - a) * ∫ z in a..b, deriv f z ^ 2 := by
  have hab : a ≤ b := hx.1.trans hx.2
  have key : ∀ x y, x ∈ Icc a b → y ∈ Icc a b → y ≤ x →
      (f x - f y) ^ 2 ≤ (b - a) * ∫ z in a..b, deriv f z ^ 2 := by
    intro x y hx hy hyx
    have h1 := LipschitzOnWith.intervalIntegrable_deriv_sq hab (hf.lipschitzOnWith (s := Icc a b))
    have h2 := LipschitzOnWith.intervalIntegrable_deriv_sq hyx (hf.lipschitzOnWith (s := Icc y x))
    rw [← hf.integral_deriv_eq_sub y x]
    refine (sq_intervalIntegral_le hyx (hf.intervalIntegrable_deriv y x) h2).trans ?_
    refine mul_le_mul (by linarith [hx.2, hy.1]) ?_
      (intervalIntegral.integral_nonneg hyx fun _ _ => sq_nonneg _) (by linarith)
    exact intervalIntegral.integral_mono_interval hy.1 hyx hx.2
      (Eventually.of_forall fun _ => sq_nonneg _) h1
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [← neg_sub, neg_sq]
    exact key y x hy hx h

/-- **Poincaré inequality** for a Lipschitz function with mean zero on an interval. -/
theorem poincare_interval {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) {a b : ℝ}
    (hab : a < b) (h0 : ∫ x in a..b, f x = 0) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 * ∫ x in a..b, deriv f x ^ 2 := by
  -- the function has a zero in the interval
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ Ioo a b, f c = 0 := by
    have hd : ∀ x, HasDerivAt (fun x => ∫ y in a..x, f y) (f x) x := fun x =>
      (hf.continuous.integral_hasStrictDerivAt a x).hasDerivAt
    exact exists_hasDerivAt_eq_zero hab (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (by simp [h0]) fun x _ => hd x
  have h1 : ∀ x ∈ Icc a b, f x ^ 2 ≤ (b - a) * ∫ x in a..b, deriv f x ^ 2 := by
    intro x hx
    have := hf.sq_sub_le hx (Ioo_subset_Icc_self hc)
    rwa [hc0, sub_zero] at this
  calc ∫ x in a..b, f x ^ 2
      ≤ ∫ _x in a..b, (b - a) * ∫ x in a..b, deriv f x ^ 2 :=
        intervalIntegral.integral_mono_on hab.le ((hf.continuous.pow 2).intervalIntegrable _ _)
          intervalIntegrable_const h1
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- The mean square of a Lipschitz function on an interval. -/
theorem integral_sq_le_of_lipschitz {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzWith K f) {a b : ℝ}
    (hab : a < b) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 * (∫ x in a..b, deriv f x ^ 2) +
      (b - a)⁻¹ * (∫ x in a..b, f x) ^ 2 := by
  have hd : b - a ≠ 0 := by linarith
  set I := ∫ x in a..b, f x with hI
  set m := (b - a)⁻¹ * I with hm
  have hfi : IntervalIntegrable f volume a b := hf.continuous.intervalIntegrable _ _
  have hfi2 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf.continuous.pow 2).intervalIntegrable _ _
  have hg : LipschitzWith K (fun x => f x - m) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_right]
    exact hf.dist_le_mul x y
  have h0 : ∫ x in a..b, (f x - m) = 0 := by
    rw [intervalIntegral.integral_sub hfi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hm, ← hI]
    field_simp
    ring
  have h1 := poincare_interval hg hab h0
  have h2 : ∀ x, deriv (fun x => f x - m) x = deriv f x := fun x => by simp
  simp only [h2] at h1
  have h3 : ∫ x in a..b, (f x - m) ^ 2 = (∫ x in a..b, f x ^ 2) - (b - a)⁻¹ * I ^ 2 := by
    have h4 : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    simp only [h4]
    rw [intervalIntegral.integral_add (hfi2.sub (hfi.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub hfi2 (hfi.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← hI, hm]
    field_simp
    ring
  linarith

section Plane

variable {G : ℝ × ℝ → ℝ} {K : NNReal}

theorem _root_.LipschitzWith.slice_fst (hG : LipschitzWith K G) (y : ℝ) :
    LipschitzWith K (fun x => G (x, y)) := LipschitzWith.of_dist_le_mul fun x x' => by
  simpa [Prod.dist_eq] using hG.dist_le_mul (x, y) (x', y)

theorem _root_.LipschitzWith.slice_snd (hG : LipschitzWith K G) (x : ℝ) :
    LipschitzWith K (fun y => G (x, y)) := LipschitzWith.of_dist_le_mul fun y y' => by
  simpa [Prod.dist_eq] using hG.dist_le_mul (x, y) (x, y')

theorem _root_.LipschitzWith.abs_fderiv_le_one_zero (hG : LipschitzWith K G) (p : ℝ × ℝ) :
    |fderiv ℝ G p (1, 0)| ≤ K := by
  have h := (fderiv ℝ G p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hG) (1, 0)
  simpa [Prod.norm_def] using h

theorem _root_.LipschitzWith.abs_fderiv_le_zero_one (hG : LipschitzWith K G) (p : ℝ × ℝ) :
    |fderiv ℝ G p (0, 1)| ≤ K := by
  have h := (fderiv ℝ G p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hG) (0, 1)
  simpa [Prod.norm_def] using h

theorem _root_.LipschitzWith.ae_ae_differentiableAt (hG : LipschitzWith K G) :
    ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, DifferentiableAt ℝ G (x, y) := by
  have h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ G p := hG.ae_differentiableAt
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

/-- A bounded measurable function is integrable on a rectangle. -/
theorem integrableOn_rect {F : ℝ × ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    (a b c d : ℝ) : IntegrableOn F (Ioc a b ×ˢ Ioc c d) := by
  refine Measure.integrableOn_of_bounded (M := M) ?_ hF.aestronglyMeasurable
    (Eventually.of_forall hM)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem setIntegral_rect_eq {F : ℝ × ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ p in Ioc a b ×ˢ Ioc c d, F p = ∫ x in a..b, ∫ y in c..d, F (x, y) := by
  have h := integrableOn_rect hF hM a b c d
  rw [Measure.volume_eq_prod] at h ⊢
  rw [setIntegral_prod F h, intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hcd]

theorem intervalIntegrable_rect {F : ℝ × ℝ → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalIntegrable (fun x => ∫ y in c..d, F (x, y)) volume a b := by
  have h := integrableOn_rect hF hM a b c d
  rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  simp only [intervalIntegral.integral_of_le hcd]
  exact h.integral_prod_left

theorem intervalIntegrable_slice {F : ℝ × ℝ → ℝ} (hF : Measurable F) {M : ℝ}
    (hM : ∀ p, |F p| ≤ M) (x c d : ℝ) :
    IntervalIntegrable (fun y => F (x, y)) volume c d := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := M) (by simp)
    (hF.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun y => hM (x, y))

/-- **Poincaré inequality on a square cell** for a Lipschitz function with mean zero. -/
theorem poincare_cell (hG : LipschitzWith K G) {a b δ : ℝ} (hδ : 0 < δ)
    (h0 : ∫ x in a..(a + δ), ∫ y in b..(b + δ), G (x, y) = 0) :
    ∫ p in Ioc a (a + δ) ×ˢ Ioc b (b + δ), G p ^ 2 ≤
      δ ^ 2 * ∫ p in Ioc a (a + δ) ×ˢ Ioc b (b + δ),
        (fderiv ℝ G p (1, 0) ^ 2 + fderiv ℝ G p (0, 1) ^ 2) := by
  have ha : a ≤ a + δ := by linarith
  have hb : b ≤ b + δ := by linarith
  have ha' : a < a + δ := by linarith
  have hb' : b < b + δ := by linarith
  have hda : a + δ - a = δ := by ring
  have hdb : b + δ - b = δ := by ring
  have hm1 : Measurable fun p => fderiv ℝ G p (1, 0) ^ 2 :=
    (measurable_fderiv_apply_const ℝ G (1, 0)).pow_const 2
  have hm2 : Measurable fun p => fderiv ℝ G p (0, 1) ^ 2 :=
    (measurable_fderiv_apply_const ℝ G (0, 1)).pow_const 2
  have hb1 : ∀ p, |fderiv ℝ G p (1, 0) ^ 2| ≤ (K : ℝ) ^ 2 := fun p => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG.abs_fderiv_le_one_zero p) 2
  have hb2 : ∀ p, |fderiv ℝ G p (0, 1) ^ 2| ≤ (K : ℝ) ^ 2 := fun p => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG.abs_fderiv_le_zero_one p) 2
  have hGc : Continuous G := hG.continuous
  have hGi : IntegrableOn (fun p => G p ^ 2) (Ioc a (a + δ) ×ˢ Ioc b (b + δ)) :=
    ((hGc.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  -- the slices in the second variable
  let A : ℝ → ℝ := fun x => ∫ y in b..(b + δ), G (x, y)
  have hA : LipschitzWith (Real.toNNReal (K * δ)) A := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have h1 : A x - A x' = ∫ y in b..(b + δ), (G (x, y) - G (x', y)) :=
      (intervalIntegral.integral_sub ((hG.slice_snd x).continuous.intervalIntegrable _ _)
        ((hG.slice_snd x').continuous.intervalIntegrable _ _)).symm
    rw [Real.dist_eq, h1, ← Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * dist x x')
      fun y _ => ?_).trans ?_
    · rw [← dist_eq_norm]
      exact (hG.slice_fst y).dist_le_mul x x'
    · rw [hdb, abs_of_pos hδ]
      exact le_of_eq (by ring)
  have hA0 : ∫ x in a..(a + δ), A x = 0 := h0
  have hA' : ∀ᵐ x : ℝ, deriv A x ^ 2 ≤ δ * ∫ y in b..(b + δ), fderiv ℝ G (x, y) (1, 0) ^ 2 := by
    filter_upwards [hG.ae_ae_differentiableAt] with x hx
    have hmx : Measurable fun y : ℝ => fderiv ℝ G (x, y) (1, 0) :=
      (measurable_fderiv_apply_const ℝ G (1, 0)).comp measurable_prodMk_left
    have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
      (μ := volume) (a := b) (b := b + δ) (F := fun x y => G (x, y)) (x₀ := x) (s := univ)
      (F' := fun y => fderiv ℝ G (x, y) (1, 0)) (bound := fun _ => (K : ℝ)) univ_mem
      (Eventually.of_forall fun x' => (hG.slice_snd x').continuous.aestronglyMeasurable)
      ((hG.slice_snd x).continuous.intervalIntegrable _ _) hmx.aestronglyMeasurable
      (Eventually.of_forall fun y _ => ?_) intervalIntegrable_const ?_
    · rw [show deriv A x = ∫ y in b..(b + δ), fderiv ℝ G (x, y) (1, 0) from h.2.deriv]
      have h2 := sq_intervalIntegral_le hb h.1 (intervalIntegrable_slice hm1 hb1 x b (b + δ))
      rwa [hdb] at h2
    · refine LipschitzOnWith.of_dist_le_mul fun x' _ x'' _ => ?_
      simpa using (hG.slice_fst y).dist_le_mul x' x''
    · filter_upwards [hx] with y hy _
      have h1 : HasDerivAt (fun x : ℝ => (x, y)) (1, 0) x :=
        (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
      exact hy.hasFDerivAt.comp_hasDerivAt x h1
  have hslice : ∀ᵐ x : ℝ, ∫ y in b..(b + δ), G (x, y) ^ 2 ≤
      δ ^ 2 * (∫ y in b..(b + δ), fderiv ℝ G (x, y) (0, 1) ^ 2) + δ⁻¹ * A x ^ 2 := by
    filter_upwards [hG.ae_ae_differentiableAt] with x hx
    have h1 := integral_sq_le_of_lipschitz (hG.slice_snd x) hb'
    rw [hdb] at h1
    refine h1.trans (add_le_add_left (le_of_eq ?_) _)
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hx] with y hy _
    have h2 : HasDerivAt (fun y : ℝ => (x, y)) (0, 1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
    rw [show deriv (fun y => G (x, y)) y = fderiv ℝ G (x, y) (0, 1) from
      (hy.hasFDerivAt.comp_hasDerivAt y h2).deriv]
  -- integrate over the first variable
  have hI1 := intervalIntegrable_rect hm1 hb1 ha hb
  have hI2 := intervalIntegrable_rect hm2 hb2 ha hb
  have hAi : IntervalIntegrable (fun x => A x ^ 2) volume a (a + δ) :=
    (hA.continuous.pow 2).intervalIntegrable _ _
  have hGG : ∫ p in Ioc a (a + δ) ×ˢ Ioc b (b + δ), G p ^ 2 =
      ∫ x in a..(a + δ), ∫ y in b..(b + δ), G (x, y) ^ 2 := by
    rw [Measure.volume_eq_prod] at hGi ⊢
    rw [setIntegral_prod _ hGi, intervalIntegral.integral_of_le ha]
    simp only [intervalIntegral.integral_of_le hb]
  have hGi' : IntervalIntegrable (fun x => ∫ y in b..(b + δ), G (x, y) ^ 2) volume a (a + δ) := by
    rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hGi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    simp only [intervalIntegral.integral_of_le hb]
    exact hGi.integral_prod_left
  have h1 : ∫ x in a..(a + δ), ∫ y in b..(b + δ), G (x, y) ^ 2 ≤
      ∫ x in a..(a + δ), (δ ^ 2 * (∫ y in b..(b + δ), fderiv ℝ G (x, y) (0, 1) ^ 2) +
        δ⁻¹ * A x ^ 2) :=
    intervalIntegral.integral_mono_ae ha hGi' ((hI2.const_mul _).add (hAi.const_mul _)) hslice
  rw [intervalIntegral.integral_add (hI2.const_mul _) (hAi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  have h2 := poincare_interval hA ha' hA0
  rw [hda] at h2
  have h3 : ∫ x in a..(a + δ), deriv A x ^ 2 ≤
      ∫ x in a..(a + δ), δ * ∫ y in b..(b + δ), fderiv ℝ G (x, y) (1, 0) ^ 2 :=
    intervalIntegral.integral_mono_ae ha
      (LipschitzOnWith.intervalIntegrable_deriv_sq ha
        (hA.lipschitzOnWith (s := Icc a (a + δ)))) (hI1.const_mul _) hA'
  rw [intervalIntegral.integral_const_mul] at h3
  rw [hGG, integral_add (integrableOn_rect hm1 hb1 _ _ _ _) (integrableOn_rect hm2 hb2 _ _ _ _),
    setIntegral_rect_eq hm1 hb1 ha hb, setIntegral_rect_eq hm2 hb2 ha hb]
  set X := ∫ x in a..(a + δ), ∫ y in b..(b + δ), fderiv ℝ G (x, y) (1, 0) ^ 2
  set Y := ∫ x in a..(a + δ), ∫ y in b..(b + δ), fderiv ℝ G (x, y) (0, 1) ^ 2
  have h4 : δ⁻¹ * ∫ x in a..(a + δ), A x ^ 2 ≤ δ ^ 2 * X := by
    calc δ⁻¹ * ∫ x in a..(a + δ), A x ^ 2
        ≤ δ⁻¹ * (δ ^ 2 * (δ * X)) :=
          mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
            (inv_nonneg.mpr hδ.le)
      _ = δ ^ 2 * X := by field_simp
  linarith

/-- The half-open interval `(a, a + n δ]` is the disjoint union of `n` intervals of length `δ`. -/
theorem iUnion_Ioc_cells (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Ioc a (a + n * δ) = ⋃ i : Fin n, Ioc (a + i * δ) (a + i * δ + δ) := by
  ext x
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : 0 < (x - a) / δ := div_pos (by linarith) hδ
    have hy2 : (x - a) / δ ≤ n := by rw [div_le_iff₀ hδ]; linarith
    have h3 : 0 < ⌈(x - a) / δ⌉₊ := Nat.ceil_pos.mpr hy
    have h4 : ⌈(x - a) / δ⌉₊ ≤ n := Nat.ceil_le.mpr hy2
    refine ⟨⟨⌈(x - a) / δ⌉₊ - 1, by omega⟩, ?_, ?_⟩
    · have h5 := Nat.ceil_lt_add_one hy.le
      have h6 : ((⌈(x - a) / δ⌉₊ - 1 : ℕ) : ℝ) < (x - a) / δ := by
        rw [Nat.cast_sub h3]; push_cast; linarith
      have := (lt_div_iff₀ hδ).mp h6
      simp only
      linarith
    · have h5 := Nat.le_ceil ((x - a) / δ)
      have h6 : (x - a) / δ ≤ ((⌈(x - a) / δ⌉₊ - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub h3]; push_cast; linarith
      have := (div_le_iff₀ hδ).mp h6
      simp only
      linarith
  · rintro ⟨i, h1, h2⟩
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h4 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    constructor
    · nlinarith
    · nlinarith

theorem pairwise_disjoint_Ioc_cells (a : ℝ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Pairwise fun i j : Fin n =>
      Disjoint (Ioc (a + i * δ) (a + i * δ + δ)) (Ioc (a + j * δ) (a + j * δ + δ)) := by
  have key : ∀ i j : Fin n, i < j →
      Disjoint (Ioc (a + i * δ) (a + i * δ + δ)) (Ioc (a + j * δ) (a + j * δ + δ)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h2 := hx.2
    have h3 := hx'.1
    nlinarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- **Poincaré inequality for vanishing cell averages** on a square of side `n δ`. -/
theorem poincare_cells (hG : LipschitzWith K G) {a b δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (h0 : ∀ i j : Fin n, ∫ x in (a + i * δ)..(a + i * δ + δ),
      ∫ y in (b + j * δ)..(b + j * δ + δ), G (x, y) = 0) :
    ∫ p in Ioc a (a + n * δ) ×ˢ Ioc b (b + n * δ), G p ^ 2 ≤
      δ ^ 2 * ∫ p in Ioc a (a + n * δ) ×ˢ Ioc b (b + n * δ),
        (fderiv ℝ G p (1, 0) ^ 2 + fderiv ℝ G p (0, 1) ^ 2) := by
  let S : Fin n × Fin n → Set (ℝ × ℝ) := fun q =>
    Ioc (a + q.1 * δ) (a + q.1 * δ + δ) ×ˢ Ioc (b + q.2 * δ) (b + q.2 * δ + δ)
  have hS : Ioc a (a + n * δ) ×ˢ Ioc b (b + n * δ) = ⋃ q, S q := by
    rw [iUnion_Ioc_cells a hδ n, iUnion_Ioc_cells b hδ n]
    ext p
    simp [S, mem_iUnion, Prod.exists]
  have hSm : ∀ q, MeasurableSet (S q) := fun q => measurableSet_Ioc.prod measurableSet_Ioc
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    rw [Function.onFun, Set.disjoint_prod]
    by_cases hi : i = i'
    · right
      exact pairwise_disjoint_Ioc_cells b hδ n fun hj => hne (Prod.ext hi hj)
    · left
      exact pairwise_disjoint_Ioc_cells a hδ n hi
  have hm : Measurable fun p => fderiv ℝ G p (1, 0) ^ 2 + fderiv ℝ G p (0, 1) ^ 2 :=
    ((measurable_fderiv_apply_const ℝ G (1, 0)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ G (0, 1)).pow_const 2)
  have hb : ∀ p, |fderiv ℝ G p (1, 0) ^ 2 + fderiv ℝ G p (0, 1) ^ 2| ≤ (K : ℝ) ^ 2 + K ^ 2 := by
    intro p
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hG.abs_fderiv_le_one_zero p) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (hG.abs_fderiv_le_zero_one p) 2
    rw [sq_abs] at h1 h2
    rw [abs_of_nonneg (by positivity)]
    exact add_le_add h1 h2
  have hGi : IntegrableOn (fun p => G p ^ 2) (Ioc a (a + n * δ) ×ˢ Ioc b (b + n * δ)) :=
    ((hG.continuous.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hFi := integrableOn_rect hm hb a (a + n * δ) b (b + n * δ)
  rw [hS] at hGi hFi ⊢
  rw [integral_iUnion_fintype hSm hSd fun q => hGi.mono_set (subset_iUnion S q),
    integral_iUnion_fintype hSm hSd fun q => hFi.mono_set (subset_iUnion S q), Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => poincare_cell hG hδ (h0 q.1 q.2)

end Plane

end IsingParticleCounting
