-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.External.Airy.Basic
public import IsingParticleCounting.External.Airy.Properties
public import IsingParticleCounting.External.Airy.Positivity
public import IsingParticleCounting.Proofs.RiccatiPicone
public import IsingParticleCounting.Proofs.AiryZeros
public import IsingParticleCounting.Proofs.AiryDecay
public import IsingParticleCounting.Proofs.SpectralForm
public import IsingParticleCounting.Proofs.HalfLineForm

@[expose] public section

/-!
# The spectral inequality for a linear potential on the half line

The functions `t ↦ Ai(κ t - z)`, where `z` runs through the zeros of `s ↦ Ai(-s)`, are the
eigenfunctions of `-f'' + κ³ t f` on `[0, ∞)` with `f 0 = 0`, with the eigenvalues `κ² z`. We show
that the energy `∫ (f'² + κ³ t f²)` of a function `f` is at least the sum over the first `J`
eigenfunctions plus the next eigenvalue times the rest of the mass.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology IsingParticleCounting.Proofs

/-- `Ai` and `Ai'` are bounded by `C exp(-x)` on `[-z, ∞)`. -/
theorem exists_airyAi_exp_bound_from (z : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, -z ≤ x →
      |airyAi x| ≤ C * Real.exp (-x) ∧ |airyAi' x| ≤ C * Real.exp (-x) := by
  obtain ⟨C, hC0, hC⟩ := exists_airyAi_exp_bound
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -z) (b := 0)).exists_bound_of_continuousOn
    continuous_airyAi.continuousOn
  obtain ⟨M', hM'⟩ := (isCompact_Icc (a := -z) (b := 0)).exists_bound_of_continuousOn
    continuous_airyAi'.continuousOn
  refine ⟨C + |M| + |M'|, by positivity, fun x hx => ?_⟩
  have he := Real.exp_pos (-x)
  rcases le_total 0 x with h0 | h0
  · have h1 := hC x h0
    have h2 : C * Real.exp (-x) ≤ (C + |M| + |M'|) * Real.exp (-x) := by
      gcongr
      linarith [abs_nonneg M, abs_nonneg M']
    exact ⟨h1.1.trans h2, h1.2.trans h2⟩
  · have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    have h2 := hM x ⟨hx, h0⟩
    have h3 := hM' x ⟨hx, h0⟩
    rw [Real.norm_eq_abs] at h2 h3
    have h4 : C + |M| + |M'| ≤ (C + |M| + |M'|) * Real.exp (-x) :=
      le_mul_of_one_le_right (by positivity) h1
    constructor <;> linarith [le_abs_self M, le_abs_self M', abs_nonneg M, abs_nonneg M']

/-- The eigenfunction `t ↦ Ai(κ t - z)` for the zero `z = airyZero (j + 1)`. -/
noncomputable def airyU (κ : ℝ) (j : ℕ) (t : ℝ) : ℝ := airyAi (κ * t - airyZero (j + 1))

/-- The derivative of `airyU`. -/
noncomputable def airyU' (κ : ℝ) (j : ℕ) (t : ℝ) : ℝ := κ * airyAi' (κ * t - airyZero (j + 1))

theorem hasDerivAt_airyU (κ : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (airyU κ j) (airyU' κ j t) t := by
  have h1 : HasDerivAt (fun t => κ * t - airyZero (j + 1)) κ t := by
    simpa using ((hasDerivAt_id' t).const_mul κ).sub_const (airyZero (j + 1))
  exact ((hasDerivAt_airyAi _).comp t h1).congr_deriv (mul_comm _ _)

theorem hasDerivAt_airyU' (κ : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (airyU' κ j) (κ ^ 2 * (κ * t - airyZero (j + 1)) * airyU κ j t) t := by
  have h1 : HasDerivAt (fun t => κ * t - airyZero (j + 1)) κ t := by
    simpa using ((hasDerivAt_id' t).const_mul κ).sub_const (airyZero (j + 1))
  refine (((hasDerivAt_airyAi' _).comp t h1).const_mul κ).congr_deriv ?_
  simp only [airyU]
  ring

theorem continuous_airyU (κ : ℝ) (j : ℕ) : Continuous (airyU κ j) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_airyU κ j t).continuousAt

theorem continuous_airyU' (κ : ℝ) (j : ℕ) : Continuous (airyU' κ j) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_airyU' κ j t).continuousAt

theorem airyU_isHalfLineFun {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∃ C, IsHalfLineFun (airyU κ j) C κ ∧ ∀ t, 0 ≤ t → |airyU' κ j t| ≤ C := by
  set z := airyZero (j + 1) with hz
  obtain ⟨C, hC0, hC⟩ := exists_airyAi_exp_bound_from z
  have hexp : ∀ t, Real.exp (-(κ * t - z)) = Real.exp z * Real.exp (-(κ * t)) := fun t => by
    rw [← Real.exp_add]; ring_nf
  have hge : ∀ t, 0 ≤ t → -z ≤ κ * t - z := fun t ht => by
    have := mul_nonneg hκ.le ht
    linarith
  set D := (C + κ * C) * Real.exp z with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : ∀ t, 0 ≤ t → |airyU κ j t| ≤ D * Real.exp (-(κ * t)) := fun t ht => by
    have h2 := (hC _ (hge t ht)).1
    rw [hexp] at h2
    refine h2.trans ?_
    rw [← mul_assoc, hD]
    have : 0 ≤ κ * C := by positivity
    gcongr
    linarith
  have h1' : ∀ t, 0 ≤ t → |airyU' κ j t| ≤ D * Real.exp (-(κ * t)) := fun t ht => by
    have h2 := (hC _ (hge t ht)).2
    rw [hexp] at h2
    rw [airyU', abs_mul, abs_of_pos hκ]
    calc κ * |airyAi' (κ * t - airyZero (j + 1))|
        ≤ κ * (C * (Real.exp z * Real.exp (-(κ * t)))) := by gcongr
      _ = κ * C * Real.exp z * Real.exp (-(κ * t)) := by ring
      _ ≤ _ := by
        rw [hD]
        gcongr
        linarith
  refine ⟨D, ⟨?_, hD0, hκ, h1, fun x y hx hxy => ?_⟩, fun t ht => ?_⟩
  · simp [airyU, airyAi_neg_airyZero (Nat.succ_pos j)]
  · have h3 := (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := airyU κ j) (f' := airyU' κ j) (C := D * Real.exp (-(κ * x)))
      (fun t _ => (hasDerivAt_airyU κ j t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        refine (h1' t (hx.trans ht.1)).trans (mul_le_mul_of_nonneg_left ?_ hD0)
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.1 hκ.le)))
      (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - x)] at h3
  · refine (h1' t ht).trans (mul_le_of_le_one_right hD0 (Real.exp_le_one_iff.mpr ?_))
    have := mul_nonneg hκ.le ht
    linarith

/-- The eigenfunction as an element of `halfLineFun`. -/
noncomputable def airyH {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : halfLineFun :=
  ⟨airyU κ j, _, κ, (airyU_isHalfLineFun hκ j).choose_spec.1⟩

theorem tendsto_const_mul_exp_neg {r : ℝ} (hr : 0 < r) (K : ℝ) :
    Tendsto (fun b : ℝ => K * Real.exp (-(r * b))) atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℝ => Real.exp (-(r * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
  simpa using h.const_mul K

/-- `airyU κ j` is a weak eigenfunction. -/
theorem halfQ_airyH {κ : ℝ} (hκ : 0 < κ) (j : ℕ) (f : halfLineFun) :
    halfQ κ (airyH hκ j) f = κ ^ 2 * airyZero (j + 1) * halfB (airyH hκ j) f := by
  obtain ⟨C, hU, hU'⟩ := airyU_isHalfLineFun hκ j
  obtain ⟨f, D, s, hf⟩ := f
  set z := airyZero (j + 1) with hz
  rw [halfQ_apply, halfB_apply, ← sub_eq_zero, ← integral_const_mul]
  have hi1 := hU.integrableOn_energy κ hf
  have hi2 : IntegrableOn (fun x => κ ^ 2 * z * (airyU κ j x * f x)) (Ioi 0) :=
    (hU.integrableOn_mul hf).const_mul _
  change (∫ x in Ioi (0 : ℝ), (deriv (airyU κ j) x * deriv f x + κ ^ 3 * (x * (airyU κ j x * f x)))) -
    ∫ x in Ioi (0 : ℝ), κ ^ 2 * z * (airyU κ j x * f x) = 0
  rw [← integral_sub hi1 hi2]
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 (hi1.sub hi2) tendsto_id
  refine tendsto_nhds_unique hlim ?_
  have hval : ∀ᶠ b : ℝ in atTop, airyU' κ j b * f b =
      ∫ x in (0 : ℝ)..id b, ((deriv (airyU κ j) x * deriv f x +
        κ ^ 3 * (x * (airyU κ j x * f x))) - κ ^ 2 * z * (airyU κ j x * f x)) := by
    filter_upwards [eventually_ge_atTop 0] with b hb
    have hu : uIcc 0 b = Icc 0 b := uIcc_of_le hb
    have hfAC : AbsolutelyContinuousOnInterval f 0 b :=
      LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal D)
        (by rw [hu]; exact hf.lipschitzOnWith.mono Icc_subset_Ici_self)
    have hUAC : AbsolutelyContinuousOnInterval (airyU' κ j) 0 b := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
        (f := fun t => κ ^ 2 * (κ * t - airyZero (j + 1)) * airyU κ j t)
        (((by fun_prop : Continuous fun t : ℝ => κ ^ 2 * (κ * t - airyZero (j + 1))).mul
          (continuous_airyU κ j)).continuousOn)
      refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal M) ?_
      rw [hu]
      refine (convex_Icc 0 b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ => (hasDerivAt_airyU' κ j x).hasDerivWithinAt) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hM x hx).trans (Real.le_coe_toNNReal M)
    have h := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hUAC hfAC
    rw [hf.zero, mul_zero, sub_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [(hasDerivAt_airyU' κ j x).deriv, (hasDerivAt_airyU κ j x).deriv, ← hz]
    ring
  refine Tendsto.congr' hval ?_
  refine squeeze_zero_norm' ?_ (tendsto_const_mul_exp_neg hf.r_pos (C * D))
  filter_upwards [eventually_ge_atTop 0] with b hb
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul (hU' b hb) (hf.bound b hb) (abs_nonneg _) hU.C_nonneg

/-- The zeros of `airyU κ J` on the half line. -/
theorem airyU_eq_zero {κ : ℝ} (hκ : 0 < κ) {J : ℕ} {t : ℝ} (ht : 0 ≤ t) (h0 : airyU κ J t = 0) :
    t = 0 ∨ ∃ m : Fin J, t = (airyZero (J + 1) - airyZero (m + 1)) / κ := by
  have h1 : airyAi (-(airyZero (J + 1) - κ * t)) = 0 := by
    rw [← h0, airyU]; ring_nf
  obtain ⟨i, hi1, hi⟩ := (airyAi_neg_eq_zero_iff _).mp h1
  have h2 : 0 ≤ κ * t := mul_nonneg hκ.le ht
  have h3 : i ≤ J + 1 := by
    rw [← airyZero_strictMono.le_iff_le, ← hi]; linarith
  rcases h3.eq_or_lt with h4 | h4
  · left
    rw [h4] at hi
    have : κ * t = 0 := by linarith
    simpa [hκ.ne'] using this
  · right
    refine ⟨⟨i - 1, by omega⟩, ?_⟩
    rw [eq_div_iff hκ.ne']
    have : i - 1 + 1 = i := by omega
    simp only [this]
    linarith

/-- The energy of a function that vanishes at the inner nodes of `airyU κ J` is at least the level
of `airyU κ J`. -/
theorem halfQ_ge_of_nodes {κ : ℝ} (hκ : 0 < κ) (J : ℕ) (f : halfLineFun)
    (hnode : ∀ m : Fin J, f.1 ((airyZero (J + 1) - airyZero (m + 1)) / κ) = 0) :
    κ ^ 2 * airyZero (J + 1) * halfB f f ≤ halfQ κ f f := by
  obtain ⟨f, D, s, hf⟩ := f
  set z := airyZero (J + 1) with hz
  have hz0 : 0 ≤ z := airyZero_nonneg _
  rw [halfQ_apply, halfB_apply, ← sub_nonneg, ← integral_const_mul]
  have hi1 := hf.integrableOn_energy κ hf
  have hi2 : IntegrableOn (fun x => κ ^ 2 * z * (f x * f x)) (Ioi 0) :=
    (hf.integrableOn_mul hf).const_mul _
  change 0 ≤ (∫ x in Ioi (0 : ℝ), (deriv f x * deriv f x + κ ^ 3 * (x * (f x * f x)))) -
    ∫ x in Ioi (0 : ℝ), κ ^ 2 * z * (f x * f x)
  rw [← integral_sub hi1 hi2]
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 (hi1.sub hi2) tendsto_id
  have hs := hf.r_pos
  have hD := hf.C_nonneg
  refine le_of_tendsto_of_tendsto
    (tendsto_const_mul_exp_neg hs (-(D ^ 2 * (κ * (κ / s + 1))))) hlim ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((z + 1) / κ)] with b hb hb'
  have hLip : LipschitzOnWith (Real.toNNReal D) f (Icc 0 b) :=
    hf.lipschitzOnWith.mono Icc_subset_Ici_self
  have hfc : ContinuousOn f (Icc 0 b) := hLip.continuousOn
  have hy : 1 ≤ κ * b - z := by
    rw [div_le_iff₀ hκ] at hb'
    linarith
  have hP := riccati_picone (W := fun x => κ ^ 2 * z - κ ^ 3 * x) (z := airyU κ J)
    (p := airyU' κ J) (z' := airyU' κ J)
    (p' := fun t => κ ^ 2 * (κ * t - airyZero (J + 1)) * airyU κ J t) hb hLip
    (fun x _ => hasDerivAt_airyU κ J x) (fun x _ => hasDerivAt_airyU' κ J x)
    (continuous_airyU' κ J).continuousOn
    (((by fun_prop : Continuous fun t : ℝ => κ ^ 2 * (κ * t - airyZero (J + 1))).mul
          (continuous_airyU κ J)).continuousOn)
    (by fun_prop) (fun x _ => le_of_eq (by rw [← hz]; ring))
    (fun x hx h0 => by
      constructor
      · rcases airyU_eq_zero hκ hx.1 h0 with rfl | ⟨m, rfl⟩
        · exact hf.zero
        · exact hnode m
      · exact mul_ne_zero hκ.ne' (airyAi'_ne_zero_of_airyAi_eq_zero h0))
  rw [hf.zero] at hP
  -- the boundary term at `b`
  have hbd : -(D ^ 2 * (κ * (κ / s + 1))) * Real.exp (-(s * b)) ≤
      f b ^ 2 * (airyU' κ J b / airyU κ J b) := by
    have hA := airyAi_pos_of_nonneg (x := κ * b - z) (by linarith)
    have h1 : |airyU' κ J b / airyU κ J b| ≤ κ * (κ * b + 1) := by
      have h2 := airyAi'_sq_le hy
      have h3 : |airyAi' (κ * b - z)| ≤ (κ * b - z + 1) * airyAi (κ * b - z) := by
        refine abs_le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hA.le)
        rw [mul_pow]
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        nlinarith
      rw [airyU, airyU', ← hz, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos hA, div_le_iff₀ hA,
        mul_assoc]
      gcongr
      refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) hA.le)
    have h4 : f b ^ 2 ≤ D ^ 2 * (Real.exp (-(s * b)) * Real.exp (-(s * b))) := by
      have h5 := hf.bound b hb
      calc f b ^ 2 = |f b| ^ 2 := (sq_abs _).symm
        _ ≤ (D * Real.exp (-(s * b))) ^ 2 := by gcongr
        _ = _ := by ring
    have h6 : (κ * b + 1) * Real.exp (-(s * b)) ≤ κ / s + 1 := by
      have h7 : s * b * Real.exp (-(s * b)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (s * b)]
      have h8 : Real.exp (-(s * b)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have := mul_nonneg hs.le hb
        linarith)
      calc (κ * b + 1) * Real.exp (-(s * b))
          = κ / s * (s * b * Real.exp (-(s * b))) + Real.exp (-(s * b)) := by field_simp
        _ ≤ κ / s * 1 + 1 := by gcongr
        _ = _ := by ring
    have h9 : |f b ^ 2 * (airyU' κ J b / airyU κ J b)| ≤
        D ^ 2 * (κ * (κ / s + 1)) * Real.exp (-(s * b)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc f b ^ 2 * |airyU' κ J b / airyU κ J b|
          ≤ D ^ 2 * (Real.exp (-(s * b)) * Real.exp (-(s * b))) * (κ * (κ * b + 1)) := by gcongr
        _ = D ^ 2 * (κ * ((κ * b + 1) * Real.exp (-(s * b)))) * Real.exp (-(s * b)) := by ring
        _ ≤ _ := by gcongr
    have := neg_abs_le (f b ^ 2 * (airyU' κ J b / airyU κ J b))
    linarith
  have hsplit : ∫ x in (0 : ℝ)..id b, ((deriv f x * deriv f x + κ ^ 3 * (x * (f x * f x))) -
      κ ^ 2 * z * (f x * f x)) =
      (∫ x in (0 : ℝ)..b, deriv f x ^ 2) - ∫ x in (0 : ℝ)..b, (κ ^ 2 * z - κ ^ 3 * x) * f x ^ 2 := by
    rw [← intervalIntegral.integral_sub (LipschitzOnWith.intervalIntegrable_deriv_sq hb hLip)]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    · exact ContinuousOn.intervalIntegrable_of_Icc hb (by fun_prop)
  change _ ≤ ∫ x in (0 : ℝ)..id b, ((deriv f x * deriv f x + κ ^ 3 * (x * (f x * f x))) -
      κ ^ 2 * z * (f x * f x))
  rw [hsplit]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero] at hP
  linarith

theorem halfB_airyH_pos {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : 0 < halfB (airyH hκ j) (airyH hκ j) := by
  obtain ⟨C, hU, -⟩ := airyU_isHalfLineFun hκ j
  rw [halfB_apply]
  change 0 < ∫ x in Ioi (0 : ℝ), airyU κ j x * airyU κ j x
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => mul_self_nonneg _) (hU.integrableOn_mul hU)]
  set z := airyZero (j + 1) with hz
  have hz0 : 0 ≤ z / κ := div_nonneg (airyZero_nonneg _) hκ.le
  have hsub : Ioo (z / κ) (z / κ + 1) ⊆
      Function.support (fun x => airyU κ j x * airyU κ j x) ∩ Ioi 0 := by
    intro x hx
    have h1 : 0 ≤ κ * x - z := by
      have := (div_lt_iff₀ hκ).mp hx.1
      linarith
    have h2 := airyAi_pos_of_nonneg h1
    exact ⟨mul_ne_zero h2.ne' h2.ne', hz0.trans_lt hx.1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

theorem halfB_airyH_of_ne {κ : ℝ} (hκ : 0 < κ) {i j : ℕ} (hij : i ≠ j) :
    halfB (airyH hκ i) (airyH hκ j) = 0 := by
  have h1 := halfQ_airyH hκ i (airyH hκ j)
  have h2 := halfQ_airyH hκ j (airyH hκ i)
  rw [halfQ_comm, h1, halfB_comm (airyH hκ j)] at h2
  have h3 : airyZero (i + 1) ≠ airyZero (j + 1) := fun h =>
    hij (by simpa using airyZero_strictMono.injective h)
  have h4 : κ ^ 2 * (airyZero (i + 1) - airyZero (j + 1)) * halfB (airyH hκ i) (airyH hκ j) = 0 := by
    linear_combination h2
  have h5 : κ ^ 2 * (airyZero (i + 1) - airyZero (j + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hκ.ne') (sub_ne_zero.mpr h3)
  exact (mul_eq_zero.mp h4).resolve_left h5

/-- The normalized eigenfunctions. -/
noncomputable def airyPhi (κ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (∫ x in Ioi (0 : ℝ), airyU κ j x * airyU κ j x))⁻¹ * airyU κ j t

theorem continuous_airyPhi (κ : ℝ) (j : ℕ) : Continuous (airyPhi κ j) :=
  continuous_const.mul (continuous_airyU κ j)

/-- The normalized eigenfunction as an element of `halfLineFun`. -/
noncomputable def airyPhiH {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : halfLineFun :=
  (Real.sqrt (halfB (airyH hκ j) (airyH hκ j)))⁻¹ • airyH hκ j

theorem airyPhiH_val {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : (airyPhiH hκ j).1 = airyPhi κ j := rfl

theorem airyPhi_isHalfLineFun {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    ∃ C r, IsHalfLineFun (airyPhi κ j) C r := (airyPhiH hκ j).2

theorem halfB_airyPhiH {κ : ℝ} (hκ : 0 < κ) (i j : ℕ) :
    halfB (airyPhiH hκ i) (airyPhiH hκ j) = if i = j then 1 else 0 := by
  simp only [airyPhiH, map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have h := halfB_airyH_pos hκ i
    have h2 : Real.sqrt (halfB (airyH hκ i) (airyH hκ i)) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
    have h3 := Real.mul_self_sqrt h.le
    field_simp
    nlinarith
  · rw [halfB_airyH_of_ne hκ hij]
    simp

/-- The normalized eigenfunctions are orthonormal on the half line. -/
theorem airyPhi_orthonormal {κ : ℝ} (hκ : 0 < κ) (i j : ℕ) :
    ∫ t in Ioi (0 : ℝ), airyPhi κ i t * airyPhi κ j t = if i = j then 1 else 0 :=
  halfB_airyPhiH hκ i j

/-- **Spectral inequality on the half line.** The energy `∫ (f'² + κ³ t f²)` is at least the sum of
the first `J` eigenvalues times the squared coefficients plus the next eigenvalue times the rest of
the mass. -/
theorem airy_spectral {κ : ℝ} (hκ : 0 < κ) (J : ℕ) {f : ℝ → ℝ} {C r : ℝ}
    (hf : IsHalfLineFun f C r) :
    ∑ i : Fin J, κ ^ 2 * airyZero (i + 1) * (∫ t in Ioi (0 : ℝ), airyPhi κ i t * f t) ^ 2 +
      κ ^ 2 * airyZero (J + 1) * ((∫ t in Ioi (0 : ℝ), f t * f t) -
        ∑ i : Fin J, (∫ t in Ioi (0 : ℝ), airyPhi κ i t * f t) ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), (deriv f t * deriv f t + κ ^ 3 * (t * (f t * f t))) := by
  let node : Fin J → ℝ := fun m => (airyZero (J + 1) - airyZero (m + 1)) / κ
  exact spectral_lower_bound (halfQ κ) halfB (halfQ_comm κ) halfB_comm
    (fun i : Fin J => airyPhiH hκ i) (fun i => κ ^ 2 * airyZero (i + 1))
    (κ ^ 2 * airyZero (J + 1))
    (fun i => mul_lt_mul_of_pos_left (airyZero_strictMono (by omega)) (by positivity))
    (fun i j => by rw [halfB_airyPhiH]; simp [Fin.ext_iff])
    (fun i g => by
      simp only [airyPhiH, map_smul, LinearMap.smul_apply, smul_eq_mul, halfQ_airyH hκ]
      ring)
    (fun m => (LinearMap.proj (node m)).comp halfLineFun.subtype)
    (fun g hg => halfQ_ge_of_nodes hκ J g hg) ⟨f, C, r, hf⟩

end IsingParticleCounting
