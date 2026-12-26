-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.RealPair

@[expose] public section

/-!
# Few functionals that force a large energy

For a real antisymmetric bounded Lipschitz function on the square `[0, L]²` the vanishing of at most
`∑ 2 √(ε - level i) L / π + C` linear functionals implies that the energy is at least `ε' ∫ g²`
with some `ε' > ε`. The constant `C` does not depend on `L`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The number of levels that are at most `ε`. -/
theorem exists_level_index {κ : ℝ} (hκ : 0 < κ) (ε : ℝ) :
    ∃ J : ℕ, (∀ i : Fin J, κ ^ 2 * airyZero (i + 1) ≤ ε) ∧ ε < κ ^ 2 * airyZero (J + 1) := by
  classical
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hex : ∃ J : ℕ, ε < κ ^ 2 * airyZero (J + 1) := by
    obtain ⟨n, hn⟩ := (tendsto_airyZero_atTop.eventually_gt_atTop (ε / κ ^ 2)).exists
    refine ⟨n, ?_⟩
    have h1 : ε / κ ^ 2 < airyZero (n + 1) := hn.trans (airyZero_lt_succ n)
    rwa [div_lt_iff₀' hκ2] at h1
  exact ⟨Nat.find hex, fun i => not_lt.mp (Nat.find_min hex i.2), Nat.find_spec hex⟩

/-- Cells that are small enough for all squares of side at most `L₀`. -/
theorem exists_cell_number {A L₀ : ℝ} (hA : 0 ≤ A) :
    ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → D ≤ L₀ → A * (D / n) ^ 2 ≤ 1 / 2 := by
  refine ⟨⌈2 * A * L₀ ^ 2⌉₊ + 1, by omega, fun D hD hDL => ?_⟩
  set n : ℕ := ⌈2 * A * L₀ ^ 2⌉₊ + 1 with hn
  have h1 : 2 * A * L₀ ^ 2 ≤ n := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (2 * A * L₀ ^ 2)]
  have h2 : (1 : ℝ) ≤ n := by rw [hn]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 * A * L₀ ^ 2⌉₊]
  have h3 : (0 : ℝ) < n := by linarith
  have h4 : D ^ 2 ≤ L₀ ^ 2 := pow_le_pow_left₀ hD.le hDL 2
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h5 : A * D ^ 2 ≤ A * L₀ ^ 2 := mul_le_mul_of_nonneg_left h4 hA
  nlinarith

theorem middleCut_swap (L ℓ : ℝ) (p : ℝ × ℝ) : middleCut L ℓ p.swap = middleCut L ℓ p := by
  have h : cutDist L ℓ p.swap = cutDist L ℓ p := by
    simp only [cutDist, Prod.fst_swap, Prod.snd_swap, add_comm p.2]
  simp only [middleCut, cornerAngle, farAngle, h, Prod.fst_swap, Prod.snd_swap, abs_sub_comm p.1]

/-- **Large squares.** The energy bound for a function whose corner averages and channel
coefficients vanish. -/
theorem large_square_bound {κ ε ε' A ℓ L R : ℝ} {n J : ℕ} {N : Fin J → Finset ℝ} (hκ : 0 < κ)
    (hℓ : 1 ≤ ℓ) (hR : R = ℓ * Real.exp (8 * Real.pi)) (hRL : 8 * R ≤ L)
    (hε' : ε' ≤ ε + 1 / (4 * L ^ 2)) (hA0 : 0 ≤ A) (hA1 : ε' + 1 / 64 + 4 * Real.pi ^ 2 ≤ A)
    (hA2 : A ≤ κ ^ 3 * ℓ) (hn : 0 < n) (hAn : A * (4 * R / n) ^ 2 ≤ 1 / 2)
    (hM : ∀ (v : ℝ × ℝ → ℝ) (K : NNReal) (B : ℝ), IsStripFun v K B ℓ L →
      (∀ i : Fin J, ∀ s ∈ N i, channelCoef κ i v s = 0) →
      ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ), stripWeight ε (4 * Real.pi ^ 2) L p * v p ^ 2 ≤
        ∫ p in Ioc ℓ (L - ℓ) ×ˢ Ioi (0 : ℝ),
          (1 / 4 * fderiv ℝ v p (1, 0) ^ 2 +
            (fderiv ℝ v p (0, 1) ^ 2 + κ ^ 3 * (p.2 * v p ^ 2))))
    {g : ℝ × ℝ → ℝ} (hg : g ∈ boundedLip) (hanti : ∀ p : ℝ × ℝ, g p.swap = -g p)
    (hc1 : ∀ i j : Fin n, ∫ x in (0 + i * (4 * R / n))..(0 + i * (4 * R / n) + 4 * R / n),
      ∫ y in (0 + j * (4 * R / n))..(0 + j * (4 * R / n) + 4 * R / n),
        cornerCut L ℓ (x, y) * g (x, y) = 0)
    (hc2 : ∀ i j : Fin n,
      ∫ x in (L - 4 * R + i * (4 * R / n))..(L - 4 * R + i * (4 * R / n) + 4 * R / n),
      ∫ y in (L - 4 * R + j * (4 * R / n))..(L - 4 * R + j * (4 * R / n) + 4 * R / n),
        cornerCut L ℓ (x, y) * g (x, y) = 0)
    (hvan : ∀ i : Fin J, ∀ s ∈ N i,
      channelCoef κ i (fun q => middleCut L ℓ (stripMap q) * g (stripMap q)) s = 0) :
    ε' * ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, g p ^ 2 ≤
      ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * g p ^ 2)) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hπ := Real.pi_pos
  have hℓR : ℓ ≤ R := by
    rw [hR]; exact le_mul_of_one_le_right hℓ0.le (Real.one_le_exp (by positivity))
  have hR0 : 0 < R := hℓ0.trans_le hℓR
  have hL0 : 0 < L := by linarith
  have hQm : MeasurableSet (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hcm : (fun p => cornerCut L ℓ p * g p) ∈ boundedLip :=
    boundedLip_mul (cornerCut_mem hL0 hℓ0) hg
  have hmm : (fun p => middleCut L ℓ p * g p) ∈ boundedLip :=
    boundedLip_mul (middleCut_mem hL0 hℓ0) hg
  -- the corners
  have hcorner : 0 ≤ ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
      (1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2) := by
    obtain ⟨K, M, hK, -⟩ := hcm
    refine corner_energy_nonneg hK hn (D := 4 * R) (by linarith) (by linarith) hA0 hAn
      (fun p hp hne => ?_) hc1 hc2
    exact cornerCut_support hℓ0 hR hRL hp (left_ne_zero_of_mul hne)
  -- the strip
  let W : ℝ × ℝ → ℝ := fun p => ε + (cutDist L ℓ p)⁻¹ ^ 2 / 32 +
    if cutDist L ℓ p ≤ |p.2 - p.1| then 4 * Real.pi ^ 2 * (cutDist L ℓ p)⁻¹ ^ 2 else 0
  have hstrip : ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, W p * (middleCut L ℓ p * g p) ^ 2 ≤
      ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ (fun p => middleCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => middleCut L ℓ p * g p) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * (middleCut L ℓ p * g p) ^ 2)) := by
    obtain ⟨K, M, hK, -⟩ := hmm
    exact middle_square (u := fun p => middleCut L ℓ p * g p) hκ hℓ0 (by linarith) hM hK
      (fun p => by simp only [middleCut_swap, hanti]; ring)
      (fun p hp => by simp only [middleCut_eq_zero_of_cutDist hℓ0 hp, zero_mul])
      (fun p hp => by simp only [middleCut_eq_zero_of_far hℓ0 hp, zero_mul]) hvan
  -- integrability
  have hcdm : Measurable (cutDist L ℓ) := (continuous_cutDist L ℓ).measurable
  have hWm : Measurable W :=
    (measurable_const.add ((hcdm.inv.pow_const 2).div_const 32)).add
      (Measurable.ite (measurableSet_le hcdm (measurable_snd.sub measurable_fst).abs)
        ((hcdm.inv.pow_const 2).const_mul _) measurable_const)
  have hWb : ∀ p, |W p| ≤ |ε| + 1 + 4 * Real.pi ^ 2 := by
    intro p
    have hr : 1 ≤ cutDist L ℓ p := hℓ.trans (le_cutDist L ℓ p)
    have h1 : (cutDist L ℓ p)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hr)
    have h2 : 0 ≤ (cutDist L ℓ p)⁻¹ ^ 2 := sq_nonneg _
    have h3 : |if cutDist L ℓ p ≤ |p.2 - p.1| then 4 * Real.pi ^ 2 * (cutDist L ℓ p)⁻¹ ^ 2
        else 0| ≤ 4 * Real.pi ^ 2 := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) h1
      · rw [abs_zero]; positivity
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) h3)
    rw [abs_of_nonneg (by positivity : 0 ≤ (cutDist L ℓ p)⁻¹ ^ 2 / 32)]
    linarith
  have hI1 : IntegrableOn (fun p =>
      1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
    have h1 := integrableOn_mul_sq hcm (w := fun _ => A) measurable_const (L := L) (Mw := |A|)
      fun p _ => le_rfl
    obtain ⟨K, M, hK, -⟩ := hcm
    exact (integrableOn_grad_sq hK L).sub h1
  have hI2 := integrableOn_energy_density hmm κ L
  have hI3 : IntegrableOn (fun p => W p * (middleCut L ℓ p * g p) ^ 2)
      (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := integrableOn_mul_sq hmm hWm fun p _ => hWb p
  have hI4 := integrableOn_energy_density hg κ L
  have hI5 : IntegrableOn (fun p => ε' * g p ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :=
    integrableOn_mul_sq hg (w := fun _ => ε') measurable_const (Mw := |ε'|) fun p _ => le_rfl
  -- the pointwise estimate
  have hae : ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L)),
      (1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2) +
      ((1 / 2 * (fderiv ℝ (fun p => middleCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => middleCut L ℓ p * g p) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * (middleCut L ℓ p * g p) ^ 2)) -
        W p * (middleCut L ℓ p * g p) ^ 2) ≤
      (1 / 2 * (fderiv ℝ g p (1, 0) ^ 2 + fderiv ℝ g p (0, 1) ^ 2) +
        κ ^ 3 * (|p.2 - p.1| * g p ^ 2)) - ε' * g p ^ 2 := by
    obtain ⟨K, M, hK, -⟩ := hg
    have h1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ g p := hK.ae_differentiableAt
    have h2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ (cornerAngle L ℓ) p :=
      (cornerAngle_lipschitz hL0 hℓ0).ae_differentiableAt
    have h3 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ (farAngle L ℓ) p :=
      (farAngle_lipschitz hL0 hℓ0).ae_differentiableAt
    refine ae_restrict_of_ae ?_
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    exact localization_pointwise hκ hℓ (by linarith) hε' hA1 hA2 hp1 hp2 hp3
  have hint := integral_mono_ae (hI1.add (hI2.sub hI3)) (hI4.sub hI5) hae
  have h1 : ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, ((1 / 2 * (fderiv ℝ g p (1, 0) ^ 2 +
      fderiv ℝ g p (0, 1) ^ 2) + κ ^ 3 * (|p.2 - p.1| * g p ^ 2)) - ε' * g p ^ 2) =
      (∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, (1 / 2 * (fderiv ℝ g p (1, 0) ^ 2 +
        fderiv ℝ g p (0, 1) ^ 2) + κ ^ 3 * (|p.2 - p.1| * g p ^ 2))) -
      ε' * ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, g p ^ 2 := by
    rw [← integral_const_mul]
    exact integral_sub hI4 hI5
  have h2 : ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
      ((1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2) +
      ((1 / 2 * (fderiv ℝ (fun p => middleCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => middleCut L ℓ p * g p) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * (middleCut L ℓ p * g p) ^ 2)) -
        W p * (middleCut L ℓ p * g p) ^ 2)) =
      (∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => cornerCut L ℓ p * g p) p (0, 1) ^ 2) -
        A * (cornerCut L ℓ p * g p) ^ 2)) +
      ((∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ (fun p => middleCut L ℓ p * g p) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => middleCut L ℓ p * g p) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * (middleCut L ℓ p * g p) ^ 2))) -
        ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, W p * (middleCut L ℓ p * g p) ^ 2) := by
    rw [← integral_sub hI2 hI3]
    exact integral_add hI1 (hI2.sub hI3)
  have h3 := h2.symm.le.trans (hint.trans h1.le)
  linarith

/-- **Few functionals force a large energy.** For real antisymmetric bounded Lipschitz functions on
`[0, L]²` there are at most `∑ 2 √(ε - level i) L / π + C` linear functionals whose vanishing implies
that the energy is at least `ε' ∫ g²` with some `ε' > ε`. -/
theorem real_pair_bound {κ : ℝ} (hκ : 0 < κ) (J : ℕ) {ε : ℝ}
    (hJ : ε < κ ^ 2 * airyZero (J + 1)) (hlow : ∀ i : Fin J, κ ^ 2 * airyZero (i + 1) ≤ ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ∃ (ι : Type) (_ : Fintype ι) (Λ : boundedLip →ₗ[ℝ] (ι → ℝ)) (ε' : ℝ), ε < ε' ∧
        (Fintype.card ι : ℝ) ≤
          ∑ i : Fin J, 2 * Real.sqrt (ε - κ ^ 2 * airyZero (i + 1)) * L / Real.pi + C ∧
        ∀ g : boundedLip, (∀ p : ℝ × ℝ, g.1 p.swap = -g.1 p) → Λ g = 0 →
          ε' * ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, g.1 p ^ 2 ≤
            ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
              (1 / 2 * (fderiv ℝ g.1 p (1, 0) ^ 2 + fderiv ℝ g.1 p (0, 1) ^ 2) +
                κ ^ 3 * (|p.2 - p.1| * g.1 p ^ 2)) := by
  have hπ := Real.pi_pos
  have hκ3 : 0 < κ ^ 3 := by positivity
  obtain ⟨ℓ₀, hℓ₀, hmid⟩ := middle_bound hκ J (C₂ := 4 * Real.pi ^ 2) hJ hlow (by positivity)
  set A : ℝ := |ε| + 2 + 4 * Real.pi ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set ℓ : ℝ := max ℓ₀ (max 1 (A / κ ^ 3)) with hℓ
  have hℓ1 : 1 ≤ ℓ := (le_max_left _ _).trans (le_max_right _ _)
  have hℓA : A ≤ κ ^ 3 * ℓ := by
    have : A / κ ^ 3 ≤ ℓ := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀' hκ3] at this
  obtain ⟨Cm, hCm0, hCm⟩ := hmid ℓ (le_max_left _ _)
  set R : ℝ := ℓ * Real.exp (8 * Real.pi) with hR
  have hR0 : 0 < R := by positivity
  have hℓR : ℓ ≤ R := le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
  obtain ⟨n, hn, hcell⟩ := exists_cell_number (A := A) (L₀ := 8 * R) hA0.le
  refine ⟨2 * n ^ 2 + Cm, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hsum0 : 0 ≤ ∑ i : Fin J, 2 * Real.sqrt (ε - κ ^ 2 * airyZero (i + 1)) * L / Real.pi :=
    Finset.sum_nonneg fun i _ => by positivity
  rcases lt_or_ge L (8 * R) with hsmall | hlarge
  · -- small squares
    have hone : (fun _ : ℝ × ℝ => (1 : ℝ)) ∈ boundedLip :=
      ⟨0, 1, LipschitzWith.const 1, fun _ => by simp⟩
    have hδ : 0 < L / n := by positivity
    refine ⟨Fin n × Fin n, inferInstance, LinearMap.pi fun q : Fin n × Fin n =>
      cellMap (fun _ => 1) hone (0 + q.1 * (L / n)) (0 + q.2 * (L / n)) (L / n) hδ, ε + 1,
      by linarith, ?_, fun g _ hΛ => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      nlinarith [sq_nonneg (n : ℝ)]
    · obtain ⟨g, K, M, hK, hMb⟩ := g
      have hc : ∀ i j : Fin n, ∫ x in (0 + i * (L / n))..(0 + i * (L / n) + L / n),
          ∫ y in (0 + j * (L / n))..(0 + j * (L / n) + L / n), g (x, y) = 0 := by
        intro i j
        have h := congrFun hΛ (i, j)
        simpa only [LinearMap.pi_apply, cellMap, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
          Pi.zero_apply] using h
      have h1 := cells_energy hK hn hL0 hA0.le (hcell L hL0 hsmall.le) hc
      rw [zero_add, setIntegral_congr_set (square_ae_eq L),
        setIntegral_congr_set (square_ae_eq L)] at h1
      have h2 : 0 ≤ ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, g p ^ 2 :=
        integral_nonneg fun p => sq_nonneg _
      have h3 : ε + 1 ≤ A := by rw [hA]; nlinarith [le_abs_self ε, sq_nonneg Real.pi]
      refine (mul_le_mul_of_nonneg_right h3 h2).trans (h1.trans ?_)
      refine integral_mono (integrableOn_grad_sq hK L)
        (integrableOn_energy_density ⟨K, M, hK, hMb⟩ κ L) fun p => ?_
      have : 0 ≤ κ ^ 3 * (|p.2 - p.1| * g p ^ 2) := by positivity
      simp only
      linarith
  · -- large squares
    obtain ⟨N, hN, hNM⟩ := hCm L (by linarith)
    have hℓ0 : 0 < ℓ := by linarith
    have hδ : 0 < 4 * R / n := by positivity
    let Λ : (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Σ i : Fin J, {s // s ∈ N i}) →
        (boundedLip →ₗ[ℝ] ℝ) := fun x => match x with
      | .inl q => cellMap (cornerCut L ℓ) (cornerCut_mem hL0 hℓ0) (0 + q.1 * (4 * R / n))
          (0 + q.2 * (4 * R / n)) (4 * R / n) hδ
      | .inr (.inl q) => cellMap (cornerCut L ℓ) (cornerCut_mem hL0 hℓ0)
          (L - 4 * R + q.1 * (4 * R / n)) (L - 4 * R + q.2 * (4 * R / n)) (4 * R / n) hδ
      | .inr (.inr s) => channelMap hκ s.1 (middleCut L ℓ) (middleCut_mem hL0 hℓ0) s.2.1
    refine ⟨_, inferInstance, LinearMap.pi Λ, ε + 1 / (4 * L ^ 2),
      by have : 0 < 1 / (4 * L ^ 2) := by positivity
         linarith, ?_, fun g hanti hΛ => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma,
        Fintype.card_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      nlinarith
    · have hz : ∀ x, Λ x g = 0 := fun x => congrFun hΛ x
      have hε1 : 1 / (4 * L ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      exact large_square_bound hκ hℓ1 hR hlarge le_rfl hA0.le
        (by rw [hA]; linarith [le_abs_self ε]) hℓA hn (hcell (4 * R) (by linarith) (by linarith))
        hNM g.2 hanti (fun i j => hz (.inl (i, j))) (fun i j => hz (.inr (.inl (i, j))))
        (fun i s hs => hz (.inr (.inr ⟨i, s, hs⟩)))

end IsingParticleCounting
