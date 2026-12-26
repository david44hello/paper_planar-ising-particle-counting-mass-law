-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.TwoSectorStep
public import IsingParticleCounting.Proofs.StripFree
public import IsingParticleCounting.Proofs.StripTransfer

@[expose] public section

/-!
# The reduction to two fermions for one vector

The inequality `TwoSectorReduction` for ONE vector, before an infimum over vectors is taken, with explicit errors. It follows from
Lemma 2.3 (ii) and (iv) of the cited paper, the spontaneous magnetization and the proved inequality (iii), for every admissible pair of cutoffs
and all sequences of half-widths `W_R → W`.
-/

namespace IsingParticleCounting

open Matrix Finset PartP IMS Filter Topology

/-- The inequality in the proof of Lemma 2.4 of the cited paper for one normalized vector `ψ ⟂ Ω₀`, before the infimum over vectors is taken: with
`u₁ = X ψ` and `u₂ = Y ψ`,
`⟨ψ, T̂_u ψ⟩ ≤ 1 - R⁻¹ (1.05 μ ‖u₂‖² + ⟨u₁, (H₀ - u V_bulk) u₁⟩ - (u² / 0.05) ⟨η_R(H₀) u₁, V_bulk P_ultra R̃_R(H₀) P_ultra V_bulk η_R(H₀) u₁⟩)
  + (u / (2R)) ‖C_IMS‖ + C u log (1/u) / R`,
for small `u`, for `W` in the range of the section, and for large `R` depending on `u` and the half-widths. -/
def TwoSectorReduction (χ₁ χ₂ : ℝ → ℝ) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, WidthRange u W →
    ∀ (WR : ℕ → ℝ) (N : ℕ → ℕ), StripWidths W WR N → ∀ᶠ R : ℕ in atTop,
      ∀ ψ : (Fin (N R) → Bool) → ℂ, star (vacuum R (N R)) ⬝ᵥ ψ = 0 → normSq ψ = 1 →
        form (That u R (N R)) ψ ≤ 1 - 1 / R * (1.05 * mu * normSq (opY χ₂ R (N R) *ᵥ ψ) +
            form (H0 R (N R) - (u : ℂ) • Vbulk u R (N R)) (opX χ₁ R (N R) *ᵥ ψ) -
            u ^ 2 / 0.05 * form (Vbulk u R (N R) * Pultra R (N R) * PartP.resolvent R (N R) * Pultra R (N R) * Vbulk u R (N R))
              (opEta χ₁ χ₂ R (N R) *ᵥ (opX χ₁ R (N R) *ᵥ ψ))) +
          u / (2 * R) * opNorm (doubleComm χ₁ χ₂ u R (N R)) + C * u * Real.log (1 / u) / R

theorem collar_eq (u : ℝ) : collar u = 8000 * Real.log (1 / u) := by
  unfold collar kappa
  ring

/-- The boundary collar has at most `2 D₁ R` sites. -/
theorem card_bulk_compl {u : ℝ} {R N : ℕ} (hu : 0 ≤ collar u) : (((bulk u R N)ᶜ).card : ℝ) ≤ 2 * (collar u * R) := by
  have hx : 0 ≤ collar u * R := by positivity
  set t := ⌊collar u * R⌋₊ with ht
  have h1 : (bulk u R N)ᶜ ⊆ (univ.filter fun j : Fin N => j.val < t) ∪ (univ.filter fun j : Fin N => N - t ≤ j.val) := by
    intro j hj
    simp only [bulk, mem_compl, mem_filter, mem_univ, true_and, not_lt, min_le_iff] at hj
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases hj with h | h
    · left
      have : j.val + 1 ≤ t := Nat.le_floor (by push_cast; exact h)
      omega
    · right
      have : N - j.val ≤ t := Nat.le_floor (by rw [Nat.cast_sub j.isLt.le]; exact h)
      omega
  have h2 : (univ.filter fun j : Fin N => j.val < t).card ≤ t := by
    calc _ ≤ (Finset.range t).card := card_le_card_of_injOn (fun j => j.val) (fun j hj => by simpa using hj) (Fin.val_injective.injOn)
      _ = t := card_range t
  have h3 : (univ.filter fun j : Fin N => N - t ≤ j.val).card ≤ t := by
    calc _ ≤ (Finset.Ico (N - t) N).card :=
          card_le_card_of_injOn (fun j => j.val) (fun j hj => by simpa using hj) (Fin.val_injective.injOn)
      _ ≤ t := by rw [Nat.card_Ico]; omega
  have h4 : ((bulk u R N)ᶜ).card ≤ 2 * t := (card_le_card h1).trans ((card_union_le _ _).trans (by omega))
  have h5 : (((bulk u R N)ᶜ).card : ℝ) ≤ 2 * t := by exact_mod_cast h4
  have h6 : (t : ℝ) ≤ collar u * R := Nat.floor_le hx
  linarith

/-- The field on a row is bounded. -/
theorem abs_fieldSum_le {R N : ℕ} (hR : 1 ≤ R) {a W : ℝ} (hm : |magnetization R| ≤ a) (hN : (N : ℝ) / R ≤ 5 * W) (I : Finset (Fin N))
    (η : Fin N → Bool) : |fieldSum R I η| ≤ 5 * W * (1 + a) * (R : ℝ) ^ (1 / 8 : ℝ) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have ha : 0 ≤ a := (abs_nonneg _).trans hm
  have h1 : |∑ j ∈ I, (LatticeGibbs.spin (η j) - magnetization R)| ≤ N * (1 + a) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j ∈ I, (1 + a) := sum_le_sum fun j _ => by
          refine (abs_sub _ _).trans (add_le_add ?_ hm)
          cases η j <;> simp [LatticeGibbs.spin]
      _ = I.card * (1 + a) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          have := card_le_univ I
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  have h2 : (N : ℝ) ≤ 5 * W * R := (div_le_iff₀ hR0).1 hN
  have h3 : (0 : ℝ) < (R : ℝ) ^ (-(7 / 8 : ℝ)) := Real.rpow_pos_of_pos hR0 _
  rw [fieldSum, abs_mul, abs_of_pos h3]
  calc _ ≤ (R : ℝ) ^ (-(7 / 8 : ℝ)) * (5 * W * R * (1 + a)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))) h3.le
    _ = 5 * W * (1 + a) * ((R : ℝ) ^ (-(7 / 8 : ℝ)) * (R : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hR0]; norm_num

/-- The error terms that vanish for `R → ∞`. -/
theorem vanishing_errors (V : ℝ) {u : ℝ} (hu : 0 < u) : ∀ᶠ R : ℕ in atTop, u * (V * (R : ℝ) ^ (1 / 8 : ℝ)) ≤ R ∧
    u ^ 2 * (V * (R : ℝ) ^ (1 / 8 : ℝ)) ^ 2 / R + (1.4 * mu) ^ 2 / R + u * (V * (R : ℝ) ^ (1 / 8 : ℝ)) * (3 * (0.7 * mu)) / R ≤ u := by
  have h1 : ∀ a : ℝ, 0 < a → Tendsto (fun R : ℕ => (R : ℝ) ^ (-a)) atTop (𝓝 0) := fun a ha =>
    (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun R : ℕ => u * V * (R : ℝ) ^ (-(7 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using (h1 (7 / 8) (by norm_num)).const_mul (u * V)
  have t2 : Tendsto (fun R : ℕ => u ^ 2 * V ^ 2 * (R : ℝ) ^ (-(3 / 4 : ℝ)) + (1.4 * mu) ^ 2 * (R : ℝ) ^ (-(1 : ℝ)) +
      u * V * (3 * (0.7 * mu)) * (R : ℝ) ^ (-(7 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using (((h1 (3 / 4) (by norm_num)).const_mul (u ^ 2 * V ^ 2)).add ((h1 1 one_pos).const_mul ((1.4 * mu) ^ 2))).add
      ((h1 (7 / 8) (by norm_num)).const_mul (u * V * (3 * (0.7 * mu))))
  filter_upwards [t1.eventually (eventually_le_nhds one_pos), t2.eventually (eventually_le_nhds hu), eventually_ge_atTop 1] with R e1 e2 hR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have p1 : (R : ℝ) ^ (1 / 8 : ℝ) = (R : ℝ) ^ (-(7 / 8 : ℝ)) * R := by
    conv_rhs => rw [← Real.rpow_one (R : ℝ), ← Real.rpow_mul hR0.le, ← Real.rpow_add (by simpa using hR0)]
    norm_num
  have p2 : ((R : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (R : ℝ) ^ (-(3 / 4 : ℝ)) * R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    conv_rhs => rw [← Real.rpow_one (R : ℝ), ← Real.rpow_mul hR0.le, ← Real.rpow_add (by simpa using hR0)]
    norm_num
  constructor
  · rw [p1]
    calc u * (V * ((R : ℝ) ^ (-(7 / 8 : ℝ)) * R)) = u * V * (R : ℝ) ^ (-(7 / 8 : ℝ)) * R := by ring
      _ ≤ 1 * R := mul_le_mul_of_nonneg_right e1 hR0.le
      _ = R := one_mul _
  · refine le_trans (le_of_eq ?_) e2
    rw [mul_pow, p2, p1, Real.rpow_neg_one]
    field_simp

/-- The size of the error. -/
theorem err_le {R u l A c v : ℝ} (hu : 0 < u) (hl1 : 1 ≤ l) (hul : u * l ≤ 1) (hA0 : 0 < A) (hc0 : 0 < c) (hcA : c ≤ A * l)
    (he : u ^ 2 * v ^ 2 / R + (1.4 * mu) ^ 2 / R + u * v * (3 * (0.7 * mu)) / R ≤ u) :
    err mu R u v c ≤ (1 + 4 * (1.9 * mu + A) + 40 * ((1 + A) * (1.4 * mu + A))) * u * l := by
  have hmu : mu = 8 := by unfold mu kappa; norm_num
  have e2 : u ≤ u * l := le_mul_of_one_le_right hu.le hl1
  have e3 : u * (4 * (1.9 * mu + c)) ≤ 4 * (1.9 * mu + A) * (u * l) := by
    have h1 : 1.9 * mu + c ≤ (1.9 * mu + A) * l := by rw [hmu, add_mul]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * u)
    linarith
  have e4 : u ^ 2 / 0.05 * (2 * (1 + c) * (1.4 * mu + c)) ≤ 40 * ((1 + A) * (1.4 * mu + A)) * (u * l) := by
    have f1 : 1 + c ≤ (1 + A) * l := by rw [add_mul]; linarith
    have f2 : 1.4 * mu + c ≤ (1.4 * mu + A) * l := by rw [hmu, add_mul]; linarith
    have f3 : (1 + c) * (1.4 * mu + c) ≤ ((1 + A) * l) * ((1.4 * mu + A) * l) :=
      mul_le_mul f1 f2 (by rw [hmu]; positivity) (by positivity)
    have f4 : 0 ≤ (1 + A) * (1.4 * mu + A) := by rw [hmu]; positivity
    have f5 : 0 ≤ 40 * ((1 + A) * (1.4 * mu + A)) * (u * l) := by positivity
    calc u ^ 2 / 0.05 * (2 * (1 + c) * (1.4 * mu + c)) = 40 * u ^ 2 * ((1 + c) * (1.4 * mu + c)) := by ring
      _ ≤ 40 * u ^ 2 * (((1 + A) * l) * ((1.4 * mu + A) * l)) := mul_le_mul_of_nonneg_left f3 (by positivity)
      _ = 40 * ((1 + A) * (1.4 * mu + A)) * (u * l) * (u * l) := by ring
      _ ≤ 40 * ((1 + A) * (1.4 * mu + A)) * (u * l) * 1 := mul_le_mul_of_nonneg_left hul f5
      _ = _ := mul_one _
  unfold err
  linarith

/-- **The inequality in the proof of Lemma 2.4 for one vector**, from Lemma 2.3 (ii) and (iv) and the spontaneous magnetization. -/
theorem twoSectorReduction_of (hvac : VacuumBound) (htwo : TwoSidedBound) (hmag : MagnetizationLimit)
    {χ₁ χ₂ : ℝ → ℝ} (hχ : IsCutoffPair χ₁ χ₂) : TwoSectorReduction χ₁ χ₂ := by
  obtain ⟨a₁, x₁, ha₁, hx₁, hvac⟩ := hvac
  obtain ⟨a₂, x₂, ha₂, hx₂, htwo⟩ := htwo
  have hM0 : 0 < M0 := by unfold M0; positivity
  set A : ℝ := a₂ + 8000 * (8 * M0 + x₂) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨u₁, hu₁, hu₁1, hpow⟩ := exists_small_rpow_le (a := 3 / 4) (ε := 0.02 / (100 * x₁)) (by norm_num) (by positivity)
  refine ⟨1 + 4 * (1.9 * mu + A) + 40 * ((1 + A) * (1.4 * mu + A)), min (min u₁ (Real.exp (-1))) (min (1 / 4) (0.02 / a₁)),
    by unfold mu kappa; positivity, by positivity, ?_⟩
  intro u hu hu0 W hW WR N hN
  have b1 : u ≤ u₁ := hu0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have b2 : u ≤ Real.exp (-1) := hu0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have b3 : u ≤ 1 / 4 := hu0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have b4 : u ≤ 0.02 / a₁ := hu0.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the logarithm
  set l := Real.log (1 / u) with hl
  have hl1 : 1 ≤ l := by
    rw [hl, one_div, Real.log_inv]
    have := Real.log_le_log hu b2
    rw [Real.log_exp] at this
    linarith
  have hul : u * l ≤ 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / u by positivity)
    have h2 : u * l ≤ u * (1 / u - 1) := mul_le_mul_of_nonneg_left h1 hu.le
    have h3 : u * (1 / u - 1) = 1 - u := by field_simp
    linarith
  have hD : 0 ≤ collar u := by rw [collar_eq, ← hl]; positivity
  -- the width
  have hW2 : 2 ≤ W := by
    have := four_le_width hu b3 (x := 2 * W) (by linarith [hW.1])
    linarith
  have hW5 : 10 * x₁ * (5 * W) * u ^ 2 ≤ 0.02 := by
    have h1 : u ^ 2 * u ^ (-(5 / 4 : ℝ)) = u ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; norm_num
    have h2 := hpow u hu b1
    have h3 := mul_le_mul_of_nonneg_left hW.2 (by positivity : 0 ≤ 50 * x₁ * u ^ 2)
    have h4 : 50 * x₁ * u ^ 2 * (2 * u ^ (-(5 / 4 : ℝ))) = 100 * x₁ * u ^ (3 / 4 : ℝ) := by rw [← h1]; ring
    have h5 : 100 * x₁ * u ^ (3 / 4 : ℝ) ≤ 0.02 := by
      calc _ ≤ 100 * x₁ * (0.02 / (100 * x₁)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 0.02 := by field_simp
    linarith
  set V : ℝ := 5 * W * (1 + 2 * M0) with hV
  filter_upwards [widths_eventually hW2 hN, vanishing_errors V hu, hmag.eventually (eventually_ge_nhds hM0),
    hmag.eventually (eventually_le_nhds (show M0 < 2 * M0 by linarith)), tendsto_kappaR.eventually (eventually_ge_nhds (show (3.9 : ℝ) < 4 by norm_num)),
    eventually_ge_atTop 1600] with R hw he hm0 hm1 hκ hR1600
  obtain ⟨hR, hWR1, -, hNW, hN1, -, hNR⟩ := hw
  intro φ h0 hφ
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨f⟩ := exists_stripFrame hR hN1
  -- the magnetization
  have hpow1 : 1 ≤ (R : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow (by exact_mod_cast hR) (by norm_num)
  have hmpos : 0 ≤ magnetization R := by
    by_contra h
    have := mul_neg_of_pos_of_neg (by linarith : 0 < (R : ℝ) ^ (1 / 8 : ℝ)) (not_le.1 h)
    linarith
  have hmabs : |magnetization R| ≤ 2 * M0 := by
    rw [abs_of_nonneg hmpos]
    nlinarith
  -- the collar constant
  set ℓ : ℝ := (((bulk u R (N R))ᶜ).card : ℝ) / R with hℓ
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hℓ1 : ℓ ≤ 2 * collar u := by
    rw [hℓ, div_le_iff₀ hR0]
    have := card_bulk_compl (R := R) (N := N R) hD
    linarith
  set c : ℝ := a₂ + 2 * ℓ * ((R : ℝ) ^ (1 / 8 : ℝ) * magnetization R) + 1 / 2 * ℓ * x₂ * 1 with hc
  have hc0 : 0 < c := by positivity
  have hcA : c ≤ A * l := by
    have e1 : 2 * ℓ * ((R : ℝ) ^ (1 / 8 : ℝ) * magnetization R) ≤ 2 * (2 * collar u) * (2 * M0) :=
      mul_le_mul (by linarith) hm1 (by linarith) (by positivity)
    have e2 : 1 / 2 * ℓ * x₂ * 1 ≤ collar u * x₂ := by nlinarith
    have e3 : a₂ ≤ a₂ * l := le_mul_of_one_le_right ha₂.le hl1
    rw [collar_eq, ← hl] at e1 e2
    rw [hc, hA]
    nlinarith
  have hweight : collarWeight a₂ x₂ 1 R (N R) (bulk u R (N R))ᶜ = H0 R (N R) + (c : ℂ) • 1 := by
    unfold collarWeight
    rw [inv_one, Complex.ofReal_one, one_smul]
  -- the vacuum
  set k : ℝ := -vacuumShift (20 * u) R (N R) univ / 20 with hk
  obtain ⟨hk0, hk1⟩ := hvac R hR (WR R) hWR1 (N R) hNW univ (20 * u) (by positivity)
  have hk2 : k ≤ 0.005 * mu := by
    rw [card_univ, Fintype.card_fin] at hk1
    have e1 : 1 / 2 * x₁ * ((N R : ℝ) / R) * (20 * u) ^ 2 ≤ 1 / 2 * x₁ * (5 * W) * (20 * u) ^ 2 := by gcongr
    have e2 : a₁ * u ≤ 0.02 := by
      have := mul_le_mul_of_nonneg_left b4 ha₁.le
      rwa [mul_div_cancel₀ _ ha₁.ne'] at this
    have e3 : 1 / 2 * x₁ * (5 * W) * (20 * u) ^ 2 = 20 * (10 * x₁ * (5 * W) * u ^ 2) := by ring
    rw [hk]
    unfold mu kappa
    linarith
  have hstep := f.twoSector_step hR hχ (vmax := V * (R : ℝ) ^ (1 / 8 : ℝ)) (c := c) (k := k) hu
    (by have : (1600 : ℝ) ≤ R := by exact_mod_cast hR1600
        unfold mu kappa; linarith) hκ
    (fun η => abs_fieldSum_le hR hmabs hNR _ η) (fun η => abs_fieldSum_le hR hmabs hNR _ η) he.1
    (by rw [hk]; linarith) hk2 hc0
    (fun v => by
      have h1 := form_That_le hR hN1 (α := 20) (by norm_num) u v
      have h2 : Real.exp (-vacuumShift (20 * u) R (N R) univ / R) ^ (1 / 20 : ℝ) = Real.exp (k / R) := by
        rw [← Real.exp_mul, hk]
        congr 1
        ring
      rwa [h2] at h1)
    (fun v => by
      have h1 := (htwo R hR (WR R) hWR1 (N R) hNW (bulk u R (N R))ᶜ 1 one_pos v).1
      rwa [hweight] at h1)
    (fun v => by
      have h1 := (htwo R hR (WR R) hWR1 (N R) hNW (bulk u R (N R))ᶜ 1 one_pos v).2
      rwa [hweight] at h1) h0 hφ
  refine hstep.trans (add_le_add_right ?_ _)
  have herr := err_le hu hl1 hul hA0 hc0 hcA he.2
  calc 1 / (R : ℝ) * err mu R u (V * (R : ℝ) ^ (1 / 8 : ℝ)) c ≤ 1 / R * ((1 + 4 * (1.9 * mu + A) + 40 * ((1 + A) * (1.4 * mu + A))) * u * l) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
    _ = _ := by ring

end IsingParticleCounting
