-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.ChannelBound
public import IsingParticleCounting.Proofs.StripFun

@[expose] public section

/-!
# The energy on the strip away from the corners

For a Lipschitz function `u (s, t)` on `[ℓ, L - ℓ] × [0, ∞)` that vanishes on the boundary and for
large `t`, and for which about `∑ 2 √(ε - level i) L / π` linear functionals vanish, the energy
`∫ (∂_s u)² / 4 + (∂_t u)² + κ³ t u²` is at least `∫ w u²` with the weight
`w = ε + ρ² / 32 + C₂ ρ² 1_{ρ t ≥ 1}`, `ρ(s) = 1/s + 1/(L-s)`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The inverse distance to the ends, `1/s + 1/(L-s)`. -/
noncomputable def invDist (L s : ℝ) : ℝ := s⁻¹ + (L - s)⁻¹

theorem measurable_invDist (L : ℝ) : Measurable (invDist L) := by
  unfold invDist; fun_prop

theorem invDist_bounds {ℓ L s : ℝ} (hℓ : 0 < ℓ) (hs : s ∈ Icc ℓ (L - ℓ)) :
    0 < invDist L s ∧ invDist L s ≤ 2 / ℓ := by
  have h1 : 0 < s := hℓ.trans_le hs.1
  have h2 : ℓ ≤ L - s := by linarith [hs.2]
  have h3 : 0 < L - s := hℓ.trans_le h2
  constructor
  · unfold invDist; positivity
  · have h4 : s⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ hs.1
    have h5 : (L - s)⁻¹ ≤ ℓ⁻¹ := inv_anti₀ hℓ h2
    unfold invDist
    rw [div_eq_mul_inv]
    linarith

/-- The weight `ε + ρ² / 32 + C₂ ρ² 1_{ρ t ≥ 1}`. -/
noncomputable def stripWeight (ε C₂ L : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε + invDist L p.1 ^ 2 / 32 + if 1 ≤ invDist L p.1 * p.2 then C₂ * invDist L p.1 ^ 2 else 0

theorem measurable_stripWeight (ε C₂ L : ℝ) : Measurable (stripWeight ε C₂ L) := by
  have h : Measurable fun p : ℝ × ℝ => invDist L p.1 := (measurable_invDist L).comp measurable_fst
  unfold stripWeight
  exact (measurable_const.add ((h.pow_const 2).div_const 32)).add
    (Measurable.ite (measurableSet_le measurable_const (h.mul measurable_snd))
      ((h.pow_const 2).const_mul C₂) measurable_const)

/-- The weighted mass of a slice. -/
theorem integral_stripWeight_mul {ε C₂ L s : ℝ} (hρ : 0 < invDist L s) {f : ℝ → ℝ} {C r : ℝ}
    (hf : IsHalfLineFun f C r) :
    ∫ t in Ioi (0 : ℝ), stripWeight ε C₂ L (s, t) * f t ^ 2 =
      (ε + invDist L s ^ 2 / 32) * (∫ t in Ioi (0 : ℝ), f t ^ 2) +
        C₂ * invDist L s ^ 2 * ∫ t in Ici (invDist L s)⁻¹, f t ^ 2 := by
  set ρ := invDist L s with hρ'
  have hI : IntegrableOn (fun t => f t ^ 2) (Ioi 0) := hf.memLp.integrable_sq
  have h1 : ∀ t, stripWeight ε C₂ L (s, t) * f t ^ 2 = (ε + ρ ^ 2 / 32) * f t ^ 2 +
      (Ici ρ⁻¹).indicator (fun t => C₂ * ρ ^ 2 * f t ^ 2) t := by
    intro t
    have h2 : t ∈ Ici ρ⁻¹ ↔ 1 ≤ ρ * t := by
      rw [mem_Ici, inv_le_iff_one_le_mul₀' hρ]
    by_cases h : 1 ≤ ρ * t
    · rw [indicator_of_mem (h2.mpr h)]
      simp only [stripWeight, ← hρ', h, ite_true]
      ring
    · rw [indicator_of_notMem (fun h' => h (h2.mp h'))]
      simp only [stripWeight, ← hρ', h, ite_false]
      ring
  simp only [h1]
  have hI2 : IntegrableOn (fun t => C₂ * ρ ^ 2 * f t ^ 2) (Ioi 0) := hI.const_mul _
  have hI3 : IntegrableOn (fun t => (ε + ρ ^ 2 / 32) * f t ^ 2) (Ioi 0) := hI.const_mul _
  have hI4 : IntegrableOn ((Ici ρ⁻¹).indicator (fun t => C₂ * ρ ^ 2 * f t ^ 2)) (Ioi 0) :=
    Integrable.indicator hI2 measurableSet_Ici
  rw [integral_add hI3 hI4, integral_const_mul, setIntegral_indicator measurableSet_Ici,
    integral_const_mul]
  have h3 : Ioi (0 : ℝ) ∩ Ici ρ⁻¹ = Ici ρ⁻¹ :=
    inter_eq_right.mpr fun t ht => (inv_pos.mpr hρ).trans_le ht
  rw [h3]

/-- **The strip away from the corners.** Let `ε` lie below the level `J` and not below the levels
`i < J`. For large `ℓ` there is a constant `C` such that for all `L ≥ 2 ℓ` the vanishing of at most
`∑ 2 √(ε - level i) L / π + C` channel coefficients at given points implies the energy bound with
the weight `stripWeight`. -/
theorem middle_bound {κ : ℝ} (hκ : 0 < κ) (J : ℕ) {ε C₂ : ℝ}
    (hJ : ε < κ ^ 2 * airyZero (J + 1)) (hlow : ∀ i : Fin J, κ ^ 2 * airyZero (i + 1) ≤ ε)
    (hC₂ : 0 ≤ C₂) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ, ℓ₀ ≤ ℓ → ∃ C : ℝ, 0 ≤ C ∧ ∀ L, 2 * ℓ ≤ L →
      ∃ N : Fin J → Finset ℝ,
        (∑ i, ((N i).card : ℝ)) ≤
          ∑ i : Fin J, 2 * Real.sqrt (ε - κ ^ 2 * airyZero (i + 1)) * L / Real.pi + C ∧
        ∀ (u : ℝ × ℝ → ℝ) (K : NNReal) (B : ℝ), IsStripFun u K B ℓ L →
          (∀ i : Fin J, ∀ s ∈ N i, channelCoef κ i u s = 0) →
          ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), stripWeight ε C₂ L p * u p ^ 2 ≤
            ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ),
              (1 / 4 * fderiv ℝ u p (1, 0) ^ 2 +
                (fderiv ℝ u p (0, 1) ^ 2 + κ ^ 3 * (p.2 * u p ^ 2))) := by
  obtain ⟨σ₀, hσ₀, hslice⟩ := slice_bound hκ J hJ hC₂
  refine ⟨2 * σ₀, by positivity, fun ℓ hℓ => ?_⟩
  have hℓ0 : 0 < ℓ := by linarith
  let ω : Fin J → ℝ := fun i => 2 * Real.sqrt (ε - κ ^ 2 * airyZero (i + 1))
  have hω : ∀ i, 0 ≤ ω i := fun i => by positivity
  have hωsq : ∀ i, ω i ^ 2 = 4 * (ε - κ ^ 2 * airyZero (i + 1)) := fun i => by
    have h1 : 0 ≤ ε - κ ^ 2 * airyZero (i + 1) := by linarith [hlow i]
    simp only [ω, mul_pow, Real.sq_sqrt h1]
    norm_num
  choose C hC0 hC using fun i => channel_bound (hω i) hℓ0
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun L hL => ?_⟩
  choose N hN hN' using fun i => hC i L hL
  refine ⟨N, ?_, fun u K B hu hvan => ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hN i
  have hle : ℓ ≤ L - ℓ := by linarith
  have hK : (0 : ℝ) ≤ K := K.2
  have hB := hu.B_nonneg
  have hum : Measurable u := hu.lip.continuous.measurable
  have hm1 : Measurable fun p => fderiv ℝ u p (1, 0) := measurable_fderiv_apply_const ℝ u (1, 0)
  have hm2 : Measurable fun p => fderiv ℝ u p (0, 1) := measurable_fderiv_apply_const ℝ u (0, 1)
  have husq : ∀ s t, 0 ≤ t → u (s, t) ^ 2 ≤ (K * B) ^ 2 := fun s t ht => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu.abs_le s ht) 2
  -- integrability on the strip
  have hIW : IntegrableOn (fun p => stripWeight ε C₂ L p * u p ^ 2) (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) := by
    refine IsStripFun.integrableOn_strip (B := B)
      (M := (|ε| + (2 / ℓ) ^ 2 / 32 + C₂ * (2 / ℓ) ^ 2) * (K * B) ^ 2)
      ((measurable_stripWeight ε C₂ L).mul (hum.pow_const 2)) (fun s hs t ht => ?_)
      (fun s t ht => by simp [hu.far s t ht.le])
    have hρ := invDist_bounds hℓ0 (Ioc_subset_Icc_self hs)
    have hρ2 : invDist L s ^ 2 ≤ (2 / ℓ) ^ 2 := pow_le_pow_left₀ hρ.1.le hρ.2 2
    have hρ3 : C₂ * invDist L s ^ 2 ≤ C₂ * (2 / ℓ) ^ 2 := mul_le_mul_of_nonneg_left hρ2 hC₂
    have hρ4 : 0 ≤ C₂ * invDist L s ^ 2 := mul_nonneg hC₂ (sq_nonneg _)
    change |stripWeight ε C₂ L (s, t) * u (s, t) ^ 2| ≤ _
    rw [abs_mul, abs_of_nonneg (sq_nonneg (u _))]
    refine mul_le_mul ?_ (husq s t ht.1.le) (sq_nonneg _) (by positivity)
    simp only [stripWeight]
    have h1 : |if 1 ≤ invDist L s * t then C₂ * invDist L s ^ 2 else 0| ≤ C₂ * (2 / ℓ) ^ 2 := by
      split_ifs
      · rwa [abs_of_nonneg hρ4]
      · rw [abs_zero]; positivity
    calc |ε + invDist L s ^ 2 / 32 + if 1 ≤ invDist L s * t then C₂ * invDist L s ^ 2 else 0|
        ≤ |ε + invDist L s ^ 2 / 32| +
          |if 1 ≤ invDist L s * t then C₂ * invDist L s ^ 2 else 0| := abs_add_le _ _
      _ ≤ (|ε| + |invDist L s ^ 2 / 32|) + C₂ * (2 / ℓ) ^ 2 :=
          add_le_add (abs_add_le _ _) h1
      _ ≤ _ := by
          rw [abs_of_nonneg (by positivity : 0 ≤ invDist L s ^ 2 / 32)]
          gcongr
  have hIX : IntegrableOn (fun p => fderiv ℝ u p (1, 0) ^ 2) (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) := by
    refine IsStripFun.integrableOn_strip (B := B) (M := (K : ℝ) ^ 2) (hm1.pow_const 2)
      (fun s _ t _ => ?_) (fun s t ht => by simp [hu.fderiv_eq_zero ht])
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu.abs_fderiv_fst_le _) 2
  have hIT : IntegrableOn (fun p => fderiv ℝ u p (0, 1) ^ 2 + κ ^ 3 * (p.2 * u p ^ 2))
      (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) := by
    refine IsStripFun.integrableOn_strip (B := B) (M := (K : ℝ) ^ 2 + κ ^ 3 * (B * (K * B) ^ 2))
      ((hm2.pow_const 2).add ((measurable_snd.mul (hum.pow_const 2)).const_mul _))
      (fun s _ t ht => ?_) (fun s t ht => by simp [hu.fderiv_eq_zero ht, hu.far s t ht.le])
    have h1 : fderiv ℝ u (s, t) (0, 1) ^ 2 ≤ (K : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu.abs_fderiv_snd_le _) 2
    have h2 := husq s t ht.1.le
    have h3 : 0 ≤ t := ht.1.le
    have h4 : t ≤ B := ht.2
    change |fderiv ℝ u (s, t) (0, 1) ^ 2 + κ ^ 3 * (t * u (s, t) ^ 2)| ≤ _
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume :=
    Measure.volume_eq_prod _ _
  -- pass to iterated integrals
  have hprod : ∀ G : ℝ × ℝ → ℝ, IntegrableOn G (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) →
      ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), G p =
        ∫ s in Ioc ℓ (L - ℓ), ∫ t in Ioi (0 : ℝ), G (s, t) := by
    intro G hG
    rw [hvol] at hG ⊢
    exact setIntegral_prod G hG
  have hprodI : ∀ G : ℝ × ℝ → ℝ, IntegrableOn G (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) →
      IntegrableOn (fun s => ∫ t in Ioi (0 : ℝ), G (s, t)) (Ioc ℓ (L - ℓ)) := by
    intro G hG
    rw [hvol, IntegrableOn, ← Measure.prod_restrict] at hG
    exact hG.integral_prod_left
  have hIX4 : IntegrableOn (fun p => 1 / 4 * fderiv ℝ u p (1, 0) ^ 2) (Ioc ℓ (L - ℓ) ×ˢ Ioi 0) :=
    hIX.const_mul _
  rw [integral_add hIX4 hIT, integral_const_mul, hprod _ hIW, hprod _ hIX, hprod _ hIT]
  -- the channels
  choose K' hK' using fun i : Fin J => hu.channelCoef_lipschitz hκ i
  have hchan : ∀ i : Fin J, ∫ s in Ioc ℓ (L - ℓ),
      (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) * channelCoef κ i u s ^ 2 ≤
      1 / 4 * ∫ s in Ioc ℓ (L - ℓ), deriv (channelCoef κ i u) s ^ 2 := by
    intro i
    have h1 := hN' i (channelCoef κ i u) (K' i) (hK' i) (hu.channelCoef_left κ i)
      (hu.channelCoef_right κ i) (hvan i)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle, hωsq i] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← integral_const_mul] at h2
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun s => ?_))) h2
    simp only [invDist]
    ring
  have hIc : ∀ i : Fin J, IntegrableOn (fun s =>
      (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) * channelCoef κ i u s ^ 2)
      (Ioc ℓ (L - ℓ)) := by
    intro i
    have h1 : ContinuousOn (invDist L) (Icc ℓ (L - ℓ)) := by
      unfold invDist
      refine (continuousOn_id.inv₀ fun s hs => ?_).add
        ((continuousOn_const.sub continuousOn_id).inv₀ fun s hs => ?_)
      · exact (hℓ0.trans_le hs.1).ne'
      · have := hs.2
        change L - s ≠ 0
        linarith
    have h2 : ContinuousOn (fun s =>
        (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) * channelCoef κ i u s ^ 2)
        (Icc ℓ (L - ℓ)) :=
      (continuousOn_const.add ((h1.pow 2).div_const 16)).mul
        ((hK' i).continuous.continuousOn.pow 2)
    exact (h2.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hId : ∀ i : Fin J, IntegrableOn (fun s => deriv (channelCoef κ i u) s ^ 2)
      (Ioc ℓ (L - ℓ)) := fun i => by
    have := LipschitzOnWith.intervalIntegrable_deriv_sq hle
      ((hK' i).lipschitzOnWith (s := Icc ℓ (L - ℓ)))
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at this
  -- the estimate for almost every slice
  have hae : ∀ᵐ s ∂volume.restrict (Ioc ℓ (L - ℓ)),
      ∫ t in Ioi (0 : ℝ), stripWeight ε C₂ L (s, t) * u (s, t) ^ 2 ≤
        (∫ t in Ioi (0 : ℝ), (fderiv ℝ u (s, t) (0, 1) ^ 2 + κ ^ 3 * (t * u (s, t) ^ 2))) +
          ∑ i : Fin J, (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) *
            channelCoef κ i u s ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hu.ae_ae_differentiableAt] with s hs hd
    have hρ := invDist_bounds hℓ0 (Ioc_subset_Icc_self hs)
    have hσ : σ₀ ≤ (invDist L s)⁻¹ := by
      rw [le_inv_comm₀ hσ₀ hρ.1]
      refine hρ.2.trans ?_
      rw [inv_eq_one_div, div_le_div_iff₀ hℓ0 hσ₀]
      linarith
    have h1 := hslice _ hσ _ _ _ (hu.isHalfLineFun s)
    rw [inv_inv] at h1
    rw [integral_stripWeight_mul hρ.1 (hu.isHalfLineFun s)]
    refine h1.trans (add_le_add_left (le_of_eq ?_) _)
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hd] with t ht
    have h2 : HasDerivAt (fun x : ℝ => (s, x)) (0, 1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
    have h3 := (ht.hasFDerivAt.comp_hasDerivAt t h2).deriv
    simp only [Function.comp_def] at h3
    rw [h3]
  have hsumI : IntegrableOn (fun s => ∑ i : Fin J,
      (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) * channelCoef κ i u s ^ 2)
      (Ioc ℓ (L - ℓ)) := integrable_finsetSum _ fun i _ => hIc i
  have h1 := integral_mono_ae (hprodI _ hIW) ((hprodI _ hIT).add hsumI) hae
  have h2 : ∑ i : Fin J, ∫ s in Ioc ℓ (L - ℓ), deriv (channelCoef κ i u) s ^ 2 ≤
      ∫ s in Ioc ℓ (L - ℓ), ∫ t in Ioi (0 : ℝ), fderiv ℝ u (s, t) (1, 0) ^ 2 := by
    rw [← integral_finsetSum _ fun i _ => hId i]
    exact integral_mono_ae (integrable_finsetSum _ fun i _ => hId i) (hprodI _ hIX)
      (ae_restrict_of_ae (hu.ae_sum_deriv_channelCoef_sq_le hκ J))
  have h3 : ∫ s in Ioc ℓ (L - ℓ), ∑ i : Fin J,
      (ε - κ ^ 2 * airyZero (i + 1) + invDist L s ^ 2 / 16) * channelCoef κ i u s ^ 2 ≤
      1 / 4 * ∑ i : Fin J, ∫ s in Ioc ℓ (L - ℓ), deriv (channelCoef κ i u) s ^ 2 := by
    rw [integral_finsetSum _ fun i _ => hIc i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hchan i
  have h4 := integral_add (hprodI _ hIT) hsumI
  simp only [Pi.add_apply] at h1
  rw [h4] at h1
  linarith

end IsingParticleCounting
