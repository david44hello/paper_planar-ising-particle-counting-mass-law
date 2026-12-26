-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.AirySpectral

@[expose] public section

/-!
# The half-line energy with an error term far out

For a finite orthonormal family we prove Bessel's identity. Then we show that an additional term
`C₂ σ⁻² ∫_{t ≥ σ} f²` is absorbed for large `σ`: it costs only `O(σ⁻²)` with a small constant in
the first `J` channels, because the eigenfunctions are small far out.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

section Bessel

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {J : ℕ} {φ : Fin J → X → ℝ} {F : X → ℝ}

/-- Bessel's identity for a finite orthonormal family. -/
theorem bessel_identity (hφ : ∀ i j, ∫ x, φ i x * φ j x ∂ν = if i = j then 1 else 0)
    (hφL : ∀ i, MemLp (φ i) 2 ν) (hF : MemLp F 2 ν) :
    ∫ x, (F x - ∑ i, (∫ y, φ i y * F y ∂ν) * φ i x) ^ 2 ∂ν =
      ∫ x, F x ^ 2 ∂ν - ∑ i, (∫ x, φ i x * F x ∂ν) ^ 2 := by
  set c : Fin J → ℝ := fun i => ∫ y, φ i y * F y ∂ν with hc
  have hi1 : ∀ i, Integrable (fun x => φ i x * F x) ν := fun i => (hφL i).integrable_mul hF
  have hi2 : ∀ i j, Integrable (fun x => φ i x * φ j x) ν := fun i j =>
    (hφL i).integrable_mul (hφL j)
  have hi3 : Integrable (fun x => F x ^ 2) ν := hF.integrable_sq
  have hexp : ∀ x, (F x - ∑ i, c i * φ i x) ^ 2 =
      F x ^ 2 - 2 * ∑ i, c i * (φ i x * F x) + ∑ i, ∑ j, c i * c j * (φ i x * φ j x) := by
    intro x
    have h1 : (∑ i, c i * φ i x) ^ 2 = ∑ i, ∑ j, c i * c j * (φ i x * φ j x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : (∑ i, c i * φ i x) * F x = ∑ i, c i * (φ i x * F x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← h1, ← h2]
    ring
  have hs1 : Integrable (fun x => ∑ i, c i * (φ i x * F x)) ν :=
    integrable_finsetSum _ fun i _ => (hi1 i).const_mul _
  have hs2 : Integrable (fun x => ∑ i, ∑ j, c i * c j * (φ i x * φ j x)) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi2 i j).const_mul _
  change ∫ x, (F x - ∑ i, c i * φ i x) ^ 2 ∂ν = ∫ x, F x ^ 2 ∂ν - ∑ i, c i ^ 2
  simp only [hexp]
  have hs3 : Integrable (fun x => 2 * ∑ i, c i * (φ i x * F x)) ν := hs1.const_mul 2
  have hs4 : Integrable (fun x => F x ^ 2 - 2 * ∑ i, c i * (φ i x * F x)) ν := hi3.sub hs3
  rw [integral_add hs4 hs2, integral_sub hi3 hs3,
    integral_const_mul, integral_finsetSum _ fun i _ => (hi1 i).const_mul _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi2 i j).const_mul _]
  have h3 : ∀ i, ∫ x, ∑ j, c i * c j * (φ i x * φ j x) ∂ν = c i ^ 2 := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hi2 i j).const_mul _]
    simp only [integral_const_mul, hφ]
    simp [sq]
  have h4 : ∀ i, ∫ x, c i * (φ i x * F x) ∂ν = c i ^ 2 := by
    intro i
    rw [integral_const_mul, sq]
  simp only [h3, h4]
  ring

/-- Bessel's inequality for a finite orthonormal family. -/
theorem bessel_inequality (hφ : ∀ i j, ∫ x, φ i x * φ j x ∂ν = if i = j then 1 else 0)
    (hφL : ∀ i, MemLp (φ i) 2 ν) (hF : MemLp F 2 ν) :
    ∑ i, (∫ x, φ i x * F x ∂ν) ^ 2 ≤ ∫ x, F x ^ 2 ∂ν := by
  have h := bessel_identity hφ hφL hF
  have h1 : 0 ≤ ∫ x, (F x - ∑ i, (∫ y, φ i y * F y ∂ν) * φ i x) ^ 2 ∂ν :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

end Bessel

theorem IsHalfLineFun.memLp {f : ℝ → ℝ} {C r : ℝ} (hf : IsHalfLineFun f C r) :
    MemLp f 2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  have := hf.integrableOn_mul hf
  simp only [← sq] at this
  exact this

theorem airyPhi_memLp {κ : ℝ} (hκ : 0 < κ) (j : ℕ) :
    MemLp (airyPhi κ j) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨C, r, h⟩ := airyPhi_isHalfLineFun hκ j
  exact h.memLp

/-- The mass of the first eigenfunctions beyond `σ` tends to zero. -/
theorem exists_airyPhi_tail_le {κ : ℝ} (hκ : 0 < κ) (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ i : Fin J, ∫ t in Ici σ, airyPhi κ i t ^ 2 ≤ η := by
  have h1 : ∀ i : Fin J, ∀ᶠ σ : ℝ in atTop, ∫ t in Ici σ, airyPhi κ i t ^ 2 ≤ η := by
    intro i
    have hint : IntegrableOn (fun t => airyPhi κ i t ^ 2) (Ioi 0) :=
      (airyPhi_memLp hκ i).integrable_sq
    have h2 := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_sub
      (∫ t in Ioi (0 : ℝ), airyPhi κ i t ^ 2)
    rw [sub_self] at h2
    filter_upwards [h2.eventually_le_const hη, eventually_ge_atTop 0] with σ h3 h4
    have h5 : IntegrableOn (fun t => airyPhi κ i t ^ 2) (Ioi σ) :=
      hint.mono_set (Ioi_subset_Ioi h4)
    have h6 : (∫ t in Ioi (0 : ℝ), airyPhi κ i t ^ 2) =
        (∫ t in (0 : ℝ)..σ, airyPhi κ i t ^ 2) + ∫ t in Ioi σ, airyPhi κ i t ^ 2 := by
      rw [intervalIntegral.integral_of_le h4, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) h5, Ioc_union_Ioi_eq_Ioi h4]
    rw [integral_Ici_eq_integral_Ioi]
    simp only [id] at h3
    linarith
  obtain ⟨σ₀, h2⟩ := eventually_atTop.mp (eventually_all.mpr h1)
  exact ⟨max σ₀ 1, lt_max_of_lt_right one_pos, fun σ hσ => h2 σ ((le_max_left _ _).trans hσ)⟩

/-- **Half-line energy with an error term far out.** Let `ε` be below the level `J`. For `σ` large
enough and every `f`, the mass times `ε + σ⁻² / 32` plus `C₂ σ⁻²` times the mass beyond `σ` is at
most the energy plus the contributions `(ε - level i + σ⁻² / 16) ⟨φ_i, f⟩²` of the channels. -/
theorem slice_bound {κ : ℝ} (hκ : 0 < κ) (J : ℕ) {ε C₂ : ℝ}
    (hJ : ε < κ ^ 2 * airyZero (J + 1)) (hC₂ : 0 ≤ C₂) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, σ₀ ≤ σ → ∀ (f : ℝ → ℝ) (C r : ℝ), IsHalfLineFun f C r →
      (ε + σ⁻¹ ^ 2 / 32) * (∫ t in Ioi (0 : ℝ), f t ^ 2) +
          C₂ * σ⁻¹ ^ 2 * (∫ t in Ici σ, f t ^ 2) ≤
        (∫ t in Ioi (0 : ℝ), (deriv f t ^ 2 + κ ^ 3 * (t * f t ^ 2))) +
          ∑ i : Fin J, (ε - κ ^ 2 * airyZero (i + 1) + σ⁻¹ ^ 2 / 16) *
            (∫ t in Ioi (0 : ℝ), airyPhi κ i t * f t) ^ 2 := by
  set gap := κ ^ 2 * airyZero (J + 1) - ε with hgap
  have hgap0 : 0 < gap := by linarith
  set η : ℝ := 1 / (64 * (J + 1) * (C₂ + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨σ₁, hσ₁, htail⟩ := exists_airyPhi_tail_le hκ J hη0
  refine ⟨max σ₁ (max 1 ((1 / 32 + 2 * C₂) / gap)), lt_max_of_lt_left hσ₁,
    fun σ hσ f C r hf => ?_⟩
  have hσ1 : σ₁ ≤ σ := (le_max_left _ _).trans hσ
  have hσ2 : 1 ≤ σ := (le_max_left _ _).trans ((le_max_right _ _).trans hσ)
  have hσ3 : (1 / 32 + 2 * C₂) / gap ≤ σ := (le_max_right _ _).trans ((le_max_right _ _).trans hσ)
  have hσ0 : 0 < σ := by linarith
  have hφ : ∀ i j : Fin J, ∫ t in Ioi (0 : ℝ), airyPhi κ i t * airyPhi κ j t =
      if i = j then 1 else 0 := fun i j => by
    rw [airyPhi_orthonormal hκ]; simp [Fin.ext_iff]
  have hB := bessel_identity (φ := fun i : Fin J => airyPhi κ i) hφ
    (fun i => airyPhi_memLp hκ i) hf.memLp
  set h : Fin J → ℝ := fun i => ∫ t in Ioi (0 : ℝ), airyPhi κ i t * f t with hh
  have hS := airy_spectral hκ J hf
  have hS' : ∑ i : Fin J, κ ^ 2 * airyZero (i + 1) * h i ^ 2 +
      κ ^ 2 * airyZero (J + 1) * ((∫ t in Ioi (0 : ℝ), f t ^ 2) - ∑ i, h i ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), (deriv f t ^ 2 + κ ^ 3 * (t * f t ^ 2)) := by
    simp only [sq (f _), sq (deriv f _)]
    exact hS
  -- the remainder after subtraction of the channels
  set R := (∫ t in Ioi (0 : ℝ), f t ^ 2) - ∑ i, h i ^ 2 with hR
  let rem : ℝ → ℝ := fun t => f t - ∑ i, h i * airyPhi κ i t
  have hB' : ∫ t in Ioi (0 : ℝ), rem t ^ 2 = R := hB
  have hR0 : 0 ≤ R := by rw [← hB']; exact integral_nonneg fun _ => sq_nonneg _
  have hremL : MemLp rem 2 (volume.restrict (Ioi 0)) :=
    hf.memLp.sub (memLp_finsetSum _ fun i _ => (airyPhi_memLp hκ i).const_mul (h i))
  have hsub : Ici σ ⊆ Ioi (0 : ℝ) := fun t ht => hσ0.trans_le ht
  have hremI : IntegrableOn (fun t => rem t ^ 2) (Ici σ) := by
    have h0 : IntegrableOn (fun t => rem t ^ 2) (Ioi 0) := hremL.integrable_sq
    exact h0.mono_set hsub
  have hφI : ∀ i : Fin J, IntegrableOn (fun t => airyPhi κ i t ^ 2) (Ici σ) := fun i => by
    have h0 : IntegrableOn (fun t => airyPhi κ i t ^ 2) (Ioi 0) :=
      (airyPhi_memLp hκ i).integrable_sq
    exact h0.mono_set hsub
  have hfI : IntegrableOn (fun t => f t ^ 2) (Ici σ) := by
    have h0 : IntegrableOn (fun t => f t ^ 2) (Ioi 0) := hf.memLp.integrable_sq
    exact h0.mono_set hsub
  -- the mass beyond `σ`
  have hfar : ∫ t in Ici σ, f t ^ 2 ≤ 2 * R + 2 * J * η * ∑ i, h i ^ 2 := by
    have h1 : ∀ t, f t ^ 2 ≤ 2 * rem t ^ 2 + 2 * J * ∑ i, h i ^ 2 * airyPhi κ i t ^ 2 := by
      intro t
      have h2 : (∑ i, h i * airyPhi κ i t) ^ 2 ≤ J * ∑ i, h i ^ 2 * airyPhi κ i t ^ 2 := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin J)))
          (f := fun i => h i * airyPhi κ i t)
        simpa [mul_pow] using h3
      have h4 : f t = rem t + ∑ i, h i * airyPhi κ i t := by simp [rem]
      rw [h4]
      nlinarith [sq_nonneg (rem t - ∑ i, h i * airyPhi κ i t)]
    have hsI : IntegrableOn (fun t => ∑ i, h i ^ 2 * airyPhi κ i t ^ 2) (Ici σ) :=
      integrable_finsetSum _ fun i _ => (hφI i).const_mul _
    calc ∫ t in Ici σ, f t ^ 2
        ≤ ∫ t in Ici σ, (2 * rem t ^ 2 + 2 * J * ∑ i, h i ^ 2 * airyPhi κ i t ^ 2) :=
          integral_mono hfI ((hremI.const_mul 2).add (hsI.const_mul _)) h1
      _ = 2 * (∫ t in Ici σ, rem t ^ 2) +
          2 * J * ∑ i, h i ^ 2 * ∫ t in Ici σ, airyPhi κ i t ^ 2 := by
          rw [integral_add (hremI.const_mul 2) (hsI.const_mul _), integral_const_mul,
            integral_const_mul, integral_finsetSum _ fun i _ => (hφI i).const_mul _]
          simp only [integral_const_mul]
      _ ≤ 2 * R + 2 * J * ∑ i, h i ^ 2 * η := by
          gcongr with i
          · rw [← hB']
            exact setIntegral_mono_set hremL.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
          · exact htail σ hσ1 i
      _ = _ := by rw [← Finset.sum_mul]; ring
  set H := ∑ i, h i ^ 2 with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun i _ => sq_nonneg _
  set q := σ⁻¹ ^ 2 with hq
  have hq0 : 0 ≤ q := sq_nonneg _
  have hJη : C₂ * (2 * J * η) ≤ 1 / 32 := by
    rw [hη]
    have h1 : C₂ * (2 * J * (1 / (64 * (J + 1) * (C₂ + 1)))) =
        1 / 32 * ((J / (J + 1)) * (C₂ / (C₂ + 1))) := by
      field_simp
      ring
    rw [h1]
    have h2 : (J : ℝ) / (J + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h3 : C₂ / (C₂ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h4 : (J : ℝ) / (J + 1) * (C₂ / (C₂ + 1)) ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) h2).trans h3
    linarith
  have hqgap : (1 / 32 + 2 * C₂) * q ≤ gap := by
    have h1 : σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hσ2
    have h2 : q ≤ σ⁻¹ := by
      rw [hq, sq]; exact mul_le_of_le_one_left (inv_nonneg.mpr hσ0.le) h1
    have h3 : 1 / 32 + 2 * C₂ ≤ σ * gap := (div_le_iff₀ hgap0).mp hσ3
    calc (1 / 32 + 2 * C₂) * q ≤ (σ * gap) * σ⁻¹ := by gcongr
      _ = gap := by field_simp
  have hmass : ∫ t in Ioi (0 : ℝ), f t ^ 2 = H + R := by rw [hR]; ring
  have hsum : ∑ i : Fin J, (ε - κ ^ 2 * airyZero (i + 1) + q / 16) * h i ^ 2 =
      (ε + q / 16) * H - ∑ i : Fin J, κ ^ 2 * airyZero (i + 1) * h i ^ 2 := by
    rw [hH, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hmass, hsum]
  have h5 : C₂ * q * (∫ t in Ici σ, f t ^ 2) ≤ C₂ * q * (2 * R + 2 * J * η * H) :=
    mul_le_mul_of_nonneg_left hfar (mul_nonneg hC₂ hq0)
  have h6 : C₂ * (2 * J * η) * (q * H) ≤ 1 / 32 * (q * H) :=
    mul_le_mul_of_nonneg_right hJη (mul_nonneg hq0 hH0)
  have h7 : (1 / 32 + 2 * C₂) * q * R ≤ gap * R := mul_le_mul_of_nonneg_right hqgap hR0
  have h8 : gap * R = κ ^ 2 * airyZero (J + 1) * R - ε * R := by rw [hgap]; ring
  nlinarith

end IsingParticleCounting
