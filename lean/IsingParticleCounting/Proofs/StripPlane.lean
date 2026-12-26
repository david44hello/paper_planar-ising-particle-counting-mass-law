-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.MiddleBound
public import IsingParticleCounting.Proofs.Cutoffs

@[expose] public section

/-!
# The strip in the coordinates of the two particles

The map `(s, t) ↦ (s - t/2, s + t/2)` preserves the measure. With it the energy bound on the strip
is turned into a bound on the square `[0, L]²` for antisymmetric functions that vanish far from the
diagonal and near its ends.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The linear map `(s, t) ↦ (s - t/2, s + t/2)`. -/
noncomputable def stripMap : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (q.1 - q.2 / 2, q.1 + q.2 / 2)
      invFun := fun p => ((p.1 + p.2) / 2, p.2 - p.1)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun c p => by ext <;> simp [mul_sub, mul_add, mul_div_assoc]
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp <;> ring }

theorem stripMap_apply (q : ℝ × ℝ) : stripMap q = (q.1 - q.2 / 2, q.1 + q.2 / 2) := rfl

/-- The change of coordinates preserves the measure. -/
theorem measurePreserving_stripMap :
    MeasurePreserving stripMap (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]
  have h1 : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.1 + q.2))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
    measurePreserving_prod_add volume volume
  have h2 : MeasurePreserving (fun q : ℝ × ℝ => (id q.1, q.2 - q.1 / 2))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (g := fun t s : ℝ => s - t / 2) (MeasurePreserving.id _)
      (by fun_prop) (Eventually.of_forall fun t => (measurePreserving_sub_right volume (t / 2)).map_eq)
  have h3 := h1.comp ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).comp (h2.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))))
  convert h3 using 1
  funext q
  simp only [stripMap_apply, Function.comp_apply, Prod.swap, id]
  ext
  · rfl
  · simp
    ring

theorem integral_comp_stripMap (F : ℝ × ℝ → ℝ) : ∫ q, F (stripMap q) = ∫ p, F p :=
  measurePreserving_stripMap.integral_comp stripMap.toHomeomorph.measurableEmbedding F

/-- An integrable function that is even in the second variable: the integral is twice the integral
over the half plane. -/
theorem integral_eq_two_mul_of_even {H : ℝ × ℝ → ℝ} (hH : Integrable H)
    (heven : ∀ s t, H (s, -t) = H (s, t)) :
    ∫ q, H q = 2 * ∫ q in {q : ℝ × ℝ | 0 < q.2}, H q := by
  have hA : MeasurableSet {q : ℝ × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hA' : MeasurableSet {q : ℝ × ℝ | q.2 < 0} := measurableSet_lt measurable_snd measurable_const
  have hR : MeasurePreserving (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)
  have hRe : MeasurableEmbedding (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) :=
    MeasurableEmbedding.id.prodMap (MeasurableEquiv.neg ℝ).measurableEmbedding
  have h1 := hR.setIntegral_preimage_emb hRe H {q : ℝ × ℝ | 0 < q.2}
  have h2 : (Prod.map id Neg.neg : ℝ × ℝ → ℝ × ℝ) ⁻¹' {q : ℝ × ℝ | 0 < q.2} =
      {q : ℝ × ℝ | q.2 < 0} := by
    ext q; simp
  rw [h2] at h1
  have h3 : ∀ q : ℝ × ℝ, H (Prod.map id Neg.neg q) = H q := fun q => heven q.1 q.2
  simp only [h3] at h1
  have h4 : ({q : ℝ × ℝ | 0 < q.2}ᶜ : Set (ℝ × ℝ)) =ᵐ[volume] {q : ℝ × ℝ | q.2 < 0} := by
    have h5 : ∀ᵐ q : ℝ × ℝ, q.2 ≠ 0 := by
      rw [ae_iff]
      have h6 : {q : ℝ × ℝ | ¬q.2 ≠ 0} = univ ×ˢ {0} := by ext q; simp
      rw [h6, Measure.volume_eq_prod, Measure.prod_prod]
      simp
    filter_upwards [h5] with q hq
    change ¬0 < q.2 ↔ q.2 < 0
    rw [not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hq, le_of_lt⟩
  rw [← integral_add_compl hA hH, setIntegral_congr_set h4, h1]
  ring

theorem cutDist_stripMap (L ℓ s t : ℝ) :
    cutDist L ℓ (stripMap (s, t)) = max (s * (L - s) / L) ℓ := by
  have h : (s - t / 2 + (s + t / 2)) / 2 = s := by ring
  simp only [cutDist, stripMap_apply, h]

theorem stripMap_diff (s t : ℝ) : (stripMap (s, t)).2 - (stripMap (s, t)).1 = t := by
  simp only [stripMap_apply]; ring

/-- Where the smoothed distance is not cut off, it is the reciprocal of `invDist`. -/
theorem invDist_eq_inv {L ℓ s : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ)
    (h : max (s * (L - s) / L) ℓ ≠ ℓ) :
    s ∈ Ioo 0 L ∧ invDist L s = (max (s * (L - s) / L) ℓ)⁻¹ := by
  have h1 : ℓ < s * (L - s) / L := by
    by_contra hn
    exact h (max_eq_right (not_lt.mp hn))
  have h2 : 0 < s * (L - s) := by
    have := hℓ.trans h1
    rwa [lt_div_iff₀ hL, zero_mul] at this
  have hs0 : 0 < s := by
    by_contra hn
    push Not at hn
    nlinarith
  have hsL : s < L := by
    by_contra hn
    push Not at hn
    nlinarith
  refine ⟨⟨hs0, hsL⟩, ?_⟩
  rw [max_eq_left h1.le, invDist]
  have h3 : L - s ≠ 0 := by linarith
  field_simp
  ring

section Square

variable {κ ε C₂ ℓ L : ℝ} {J : ℕ} {N : Fin J → Finset ℝ} {u : ℝ × ℝ → ℝ} {K : NNReal}

/-- The function in the coordinates `(s, t)` belongs to the class on the strip. -/
theorem isStripFun_comp_stripMap (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L) (hu : LipschitzWith K u)
    (hanti : ∀ p : ℝ × ℝ, u p.swap = -u p) (h1 : ∀ p, cutDist L ℓ p = ℓ → u p = 0)
    (h2 : ∀ p : ℝ × ℝ, 2 * cutDist L ℓ p ≤ |p.2 - p.1| → u p = 0) :
    ∃ K', IsStripFun (fun q => u (stripMap q)) K' (2 * L) ℓ L := by
  have hL0 : 0 < L := by linarith
  refine ⟨_, hu.comp (stripMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).lipschitzWith, by linarith, fun s => ?_, fun s t ht => ?_, fun t => ?_,
    fun t => ?_⟩
  · have h := hanti (s, s)
    have h' : stripMap (s, 0) = (s, s) := by simp [stripMap_apply]
    rw [h']
    simp only [Prod.swap_prod_mk] at h
    linarith
  · refine h2 _ ?_
    rw [stripMap_diff, cutDist_stripMap, abs_of_nonneg (by linarith)]
    have h3 : max (s * (L - s) / L) ℓ ≤ L := by
      refine max_le ?_ (by linarith)
      rw [div_le_iff₀ hL0]
      nlinarith [sq_nonneg (s - L), sq_nonneg s]
    linarith
  · refine h1 _ ?_
    rw [cutDist_stripMap]
    refine max_eq_right ?_
    rw [div_le_iff₀ hL0]
    nlinarith
  · refine h1 _ ?_
    rw [cutDist_stripMap]
    refine max_eq_right ?_
    rw [div_le_iff₀ hL0]
    nlinarith

/-- The function vanishes outside the square. -/
theorem eq_zero_of_notMem_square (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L)
    (h1 : ∀ p, cutDist L ℓ p = ℓ → u p = 0)
    (h2 : ∀ p : ℝ × ℝ, 2 * cutDist L ℓ p ≤ |p.2 - p.1| → u p = 0) {p : ℝ × ℝ}
    (hp : p ∉ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) : u p = 0 := by
  have hL0 : 0 < L := by linarith
  by_contra hne
  have h3 : cutDist L ℓ p ≠ ℓ := fun h => hne (h1 p h)
  have h4 : |p.2 - p.1| < 2 * cutDist L ℓ p := by
    by_contra h; exact hne (h2 p (not_lt.mp h))
  obtain ⟨⟨h5, h6⟩, -⟩ := invDist_eq_inv (s := (p.1 + p.2) / 2) hL0 hℓ h3
  set s := (p.1 + p.2) / 2 with hs
  have h7 : cutDist L ℓ p = s * (L - s) / L := by
    unfold cutDist at h3 ⊢
    rw [← hs] at h3 ⊢
    rcases max_choice (s * (L - s) / L) ℓ with h | h
    · exact h
    · exact absurd h h3
  have h8 : s * (L - s) / L ≤ s := by rw [div_le_iff₀ hL0]; nlinarith
  have h9 : s * (L - s) / L ≤ L - s := by rw [div_le_iff₀ hL0]; nlinarith
  rw [h7, abs_lt] at h4
  refine hp ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h4.1, h4.2]

/-- **The energy bound on the strip in the original coordinates.** The hypothesis `hM` is the
conclusion of `middle_bound`. -/
theorem middle_square (hκ : 0 < κ) (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L)
    (hM : ∀ (v : ℝ × ℝ → ℝ) (K : NNReal) (B : ℝ), IsStripFun v K B ℓ L →
      (∀ i : Fin J, ∀ s ∈ N i, channelCoef κ i v s = 0) →
      ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), stripWeight ε C₂ L p * v p ^ 2 ≤
        ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ),
          (1 / 4 * fderiv ℝ v p (1, 0) ^ 2 +
            (fderiv ℝ v p (0, 1) ^ 2 + κ ^ 3 * (p.2 * v p ^ 2))))
    (hu : LipschitzWith K u) (hanti : ∀ p : ℝ × ℝ, u p.swap = -u p)
    (h1 : ∀ p, cutDist L ℓ p = ℓ → u p = 0)
    (h2 : ∀ p : ℝ × ℝ, 2 * cutDist L ℓ p ≤ |p.2 - p.1| → u p = 0)
    (hvan : ∀ i : Fin J, ∀ s ∈ N i, channelCoef κ i (fun q => u (stripMap q)) s = 0) :
    ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, (ε + (cutDist L ℓ p)⁻¹ ^ 2 / 32 +
        if cutDist L ℓ p ≤ |p.2 - p.1| then C₂ * (cutDist L ℓ p)⁻¹ ^ 2 else 0) * u p ^ 2 ≤
      ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * u p ^ 2)) := by
  have hL0 : 0 < L := by linarith
  have hQc : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hQm : MeasurableSet (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := hQc.measurableSet
  have hu0 : ∀ p ∉ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, u p = 0 := fun p hp =>
    eq_zero_of_notMem_square hℓ hL h1 h2 hp
  have hf0 : ∀ p ∉ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, fderiv ℝ u p = 0 := fun p hp => by
    have h : u =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hQc.isClosed.isOpen_compl.mem_nhds hp] with q hq using hu0 q hq
    rw [h.fderiv_eq]; simp
  let W : ℝ × ℝ → ℝ := fun p => (ε + (cutDist L ℓ p)⁻¹ ^ 2 / 32 +
    if cutDist L ℓ p ≤ |p.2 - p.1| then C₂ * (cutDist L ℓ p)⁻¹ ^ 2 else 0) * u p ^ 2
  let E : ℝ × ℝ → ℝ := fun p => 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) +
    κ ^ 3 * (|p.2 - p.1| * u p ^ 2)
  have hW0 : ∀ p ∉ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, W p = 0 := fun p hp => by
    simp [W, hu0 p hp]
  have hE0 : ∀ p ∉ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, E p = 0 := fun p hp => by
    simp [E, hu0 p hp, hf0 p hp]
  change ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, W p ≤ ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, E p
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hW0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hE0]
  -- integrability
  have hcm : Measurable (cutDist L ℓ) := (continuous_cutDist L ℓ).measurable
  have hum : Measurable u := hu.continuous.measurable
  have htm : Measurable fun p : ℝ × ℝ => |p.2 - p.1| :=
    (measurable_snd.sub measurable_fst).abs
  have hWm : Measurable W :=
    ((measurable_const.add ((hcm.inv.pow_const 2).div_const 32)).add
      (Measurable.ite (measurableSet_le hcm htm) ((hcm.inv.pow_const 2).const_mul C₂)
        measurable_const)).mul (hum.pow_const 2)
  have hEm : Measurable E :=
    ((((measurable_fderiv_apply_const ℝ u (1, 0)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ u (0, 1)).pow_const 2)).const_mul _).add
      ((htm.mul (hum.pow_const 2)).const_mul _)
  have hvolQ : volume (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) ≠ ⊤ := hQc.measure_ne_top
  obtain ⟨M, hMu⟩ := hQc.exists_bound_of_continuousOn hu.continuous.continuousOn
  have husq : ∀ p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, u p ^ 2 ≤ M ^ 2 := fun p hp => by
    have := hMu p hp
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hWi : Integrable W := by
    rw [← integrableOn_univ]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) ?_
      MeasurableSet.univ fun p hp => hW0 p hp.2
    refine Measure.integrableOn_of_bounded
      (M := (|ε| + ℓ⁻¹ ^ 2 / 32 + |C₂| * ℓ⁻¹ ^ 2) * M ^ 2) hvolQ hWm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQm] with p hp
    have hr : 0 < cutDist L ℓ p := hℓ.trans_le (le_cutDist L ℓ p)
    have h3 : (cutDist L ℓ p)⁻¹ ^ 2 ≤ ℓ⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hr.le) (inv_anti₀ hℓ (le_cutDist L ℓ p)) 2
    have h4 : |if cutDist L ℓ p ≤ |p.2 - p.1| then C₂ * (cutDist L ℓ p)⁻¹ ^ 2 else 0| ≤
        |C₂| * ℓ⁻¹ ^ 2 := by
      split_ifs
      · rw [abs_mul, abs_of_nonneg (sq_nonneg (cutDist L ℓ p)⁻¹)]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      · rw [abs_zero]; positivity
    simp only [W]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u p))]
    refine mul_le_mul ?_ (husq p hp) (sq_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) h4)
    rw [abs_of_nonneg (by positivity : 0 ≤ (cutDist L ℓ p)⁻¹ ^ 2 / 32)]
    gcongr
  have hEi : Integrable E := by
    rw [← integrableOn_univ]
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) ?_
      MeasurableSet.univ fun p hp => hE0 p hp.2
    refine Measure.integrableOn_of_bounded
      (M := 1 / 2 * ((K : ℝ) ^ 2 + K ^ 2) + κ ^ 3 * (L * M ^ 2)) hvolQ
      hEm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hQm] with p hp
    have h3 : fderiv ℝ u p (1, 0) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have h := (fderiv ℝ u p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu) (1, 0)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Prod.norm_def] using h) 2
    have h4 : fderiv ℝ u p (0, 1) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have h := (fderiv ℝ u p).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hu) (0, 1)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Prod.norm_def] using h) 2
    have h5 : |p.2 - p.1| ≤ L := by
      rw [abs_le]
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
    have h6 := husq p hp
    simp only [E]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  -- change of coordinates
  obtain ⟨K', hstrip⟩ := isStripFun_comp_stripMap hℓ hL hu hanti h1 h2
  set v : ℝ × ℝ → ℝ := fun q => u (stripMap q) with hv
  have hvd : ∀ q, fderiv ℝ v q = (fderiv ℝ u (stripMap q)).comp (stripMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    fun q => stripMap.comp_right_fderiv
  have hd1 : ∀ q, fderiv ℝ v q (1, 0) =
      fderiv ℝ u (stripMap q) (1, 0) + fderiv ℝ u (stripMap q) (0, 1) := fun q => by
    rw [hvd, ← map_add]
    simp [stripMap_apply]
  have hd2 : ∀ q, fderiv ℝ v q (0, 1) =
      1 / 2 * (fderiv ℝ u (stripMap q) (0, 1) - fderiv ℝ u (stripMap q) (1, 0)) := fun q => by
    rw [hvd, ← map_sub, ← smul_eq_mul, ← map_smul]
    simp [stripMap_apply]
  have hEv : ∀ q : ℝ × ℝ, E (stripMap q) = 1 / 4 * fderiv ℝ v q (1, 0) ^ 2 +
      (fderiv ℝ v q (0, 1) ^ 2 + κ ^ 3 * (|q.2| * v q ^ 2)) := fun q => by
    have h3 : (stripMap q).2 - (stripMap q).1 = q.2 := stripMap_diff q.1 q.2
    have hvq : v q = u (stripMap q) := rfl
    rw [hd1, hd2, hvq]
    simp only [E, h3]
    ring
  -- evenness in `t`
  have hrefl : ∀ s t, stripMap (s, -t) = (stripMap (s, t)).swap := fun s t => by
    simp only [stripMap_apply, Prod.swap_prod_mk]
    ext <;> simp <;> ring
  have hudswap : ∀ p : ℝ × ℝ, fderiv ℝ u p.swap (1, 0) = -fderiv ℝ u p (0, 1) ∧
      fderiv ℝ u p.swap (0, 1) = -fderiv ℝ u p (1, 0) := by
    intro p
    have h3 : (u ∘ (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)) = fun p => -u p := by
      funext p; exact hanti p
    have h4 := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).comp_right_fderiv (f := u) (x := p)
    rw [h3, fderiv_fun_neg] at h4
    have h5 : (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) p = p.swap := rfl
    rw [h5] at h4
    constructor
    · have := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (0, 1)) h4
      simpa using this.symm
    · have := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℝ => T (1, 0)) h4
      simpa using this.symm
  have hcswap : ∀ p : ℝ × ℝ, cutDist L ℓ p.swap = cutDist L ℓ p := fun p => by
    simp only [cutDist, Prod.fst_swap, Prod.snd_swap, add_comm p.2]
  have hEswap : ∀ p : ℝ × ℝ, E p.swap = E p := fun p => by
    simp only [E, (hudswap p).1, (hudswap p).2, hanti p, Prod.fst_swap, Prod.snd_swap,
      abs_sub_comm p.1]
    ring
  have hWswap : ∀ p : ℝ × ℝ, W p.swap = W p := fun p => by
    simp only [W, hcswap, hanti p, Prod.fst_swap, Prod.snd_swap, abs_sub_comm p.1, neg_sq]
  have hWi' : Integrable fun q => W (stripMap q) :=
    (measurePreserving_stripMap.integrable_comp_emb
      stripMap.toHomeomorph.measurableEmbedding).mpr hWi
  have hEi' : Integrable fun q => E (stripMap q) :=
    (measurePreserving_stripMap.integrable_comp_emb
      stripMap.toHomeomorph.measurableEmbedding).mpr hEi
  rw [← integral_comp_stripMap W, ← integral_comp_stripMap E,
    integral_eq_two_mul_of_even hWi' (fun s t => by rw [hrefl, hWswap]),
    integral_eq_two_mul_of_even hEi' (fun s t => by rw [hrefl, hEswap])]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  -- restrict to `ℓ < s ≤ L - ℓ`
  have hsub : Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ) ⊆ {q : ℝ × ℝ | 0 < q.2} := fun q hq => hq.2
  have hA : MeasurableSet {q : ℝ × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hcut : ∀ q ∈ {q : ℝ × ℝ | 0 < q.2} \ Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ),
      ∀ᶠ q' in 𝓝 q, v q' = 0 := by
    rintro ⟨s, t⟩ ⟨ht, hn⟩
    have hs : s ≤ ℓ ∨ L - ℓ < s := by
      by_contra h
      push Not at h
      exact hn ⟨⟨h.1, h.2⟩, ht⟩
    have h3 : s * (L - s) / L < ℓ := by
      rw [div_lt_iff₀ hL0]
      rcases hs with hs | hs <;> nlinarith [mul_pos hℓ hℓ]
    have h4 : ∀ᶠ q' : ℝ × ℝ in 𝓝 (s, t), q'.1 * (L - q'.1) / L < ℓ :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h3
    filter_upwards [h4] with q' hq'
    refine h1 _ ?_
    rw [show q' = (q'.1, q'.2) from rfl, cutDist_stripMap]
    exact max_eq_right hq'.le
  have hS : MeasurableSet (Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioc.prod measurableSet_Ioi
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hsub (f := fun q => W (stripMap q))
      (fun q hq => by
        have h3 : u (stripMap q) = 0 := (hcut q hq).self_of_nhds
        simp [W, h3]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hsub (f := fun q => E (stripMap q))
      (fun q hq => by
        have h3 : v q = 0 := (hcut q hq).self_of_nhds
        have h4 : fderiv ℝ v q = 0 := by
          have h5 : v =ᶠ[𝓝 q] fun _ => 0 := hcut q hq
          rw [h5.fderiv_eq]; simp
        rw [hEv, h3, h4]
        simp)]
  have hfin := hM v K' (2 * L) hstrip hvan
  have hWeq : ∫ q in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), W (stripMap q) =
      ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), stripWeight ε C₂ L p * v p ^ 2 := by
    refine setIntegral_congr_fun hS ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : 0 < t := ht
    by_cases h0 : v (s, t) = 0
    · have h0' : u (stripMap (s, t)) = 0 := h0
      simp [W, h0, h0']
    · have h3 : cutDist L ℓ (stripMap (s, t)) ≠ ℓ := fun h => h0 (h1 _ h)
      have h4 := h3
      rw [cutDist_stripMap] at h4
      have h5 := (invDist_eq_inv hL0 hℓ h4).2
      rw [← cutDist_stripMap L ℓ s t] at h5
      have hr : 0 < cutDist L ℓ (stripMap (s, t)) := hℓ.trans_le (le_cutDist L ℓ _)
      have h6 : (1 ≤ invDist L s * t) ↔ cutDist L ℓ (stripMap (s, t)) ≤ |t| := by
        rw [h5, abs_of_pos ht0, inv_mul_eq_div, one_le_div hr]
      simp only [W, stripWeight, stripMap_diff, h6, ← h5]
      rfl
  have hEeq : ∫ q in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), E (stripMap q) =
      ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), (1 / 4 * fderiv ℝ v p (1, 0) ^ 2 +
            (fderiv ℝ v p (0, 1) ^ 2 + κ ^ 3 * (p.2 * v p ^ 2))) := by
    refine setIntegral_congr_fun hS ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : 0 < t := ht
    simp only [hEv, abs_of_pos ht0]
  rw [hWeq, hEeq]
  exact hfin

end Square

end IsingParticleCounting
