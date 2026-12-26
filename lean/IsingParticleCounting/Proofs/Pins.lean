-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PinsEvent
public import IsingParticleCounting.Proofs.PinsScalar

@[expose] public section

/-!
# Pins on one or two rows

Let the pins `N` lie on two rows, let `U` be covered by `p` unit squares, and let `D ≥ C a_u(p)`. There is an event `B` of the pins with a
probability at most `C e^{-cD}`, so that for all other values of the pins the cross ratio of `U` and every set `V` at distance at least `D`
is at most `C e^{-cD}`. The event has a small mean also against the square of every conditional mean of a function of spins that have a
distance of at least `3δD` from the pins (`exists_pin_event`). Here `δ` is small compared with the rate `c`.
-/

open MeasureTheory

namespace IsingParticleCounting

/-- **Pins on one or two rows.** The constants depend on the constants in the bounds of the law only, not on `u`, `R` and the sets. -/
theorem exists_pin_event (C₀ C₁ c₁ A : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hA : 0 < A) :
    ∃ (C c δ : ℝ) (R₁ : ℕ), 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 / 64 ∧ 100 * δ ≤ c ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ R : ℕ, R₁ ≤ R → ∀ μ : Measure Config,
      FKGLaw μ → MarkovLaw μ → LocalBound C₀ R μ →
      (∀ s : ℝ, A * u ^ (-(21 / 20 : ℝ)) ≤ s → PatchRatio R μ s (C₁ * Real.exp (-c₁ * s))) →
      ∀ (p : ℕ) (U N : Finset Site) (t₁ t₂ : ℤ) (D : ℝ), CoveredBy R p (U : Set Site) → (∀ x ∈ N, x.2 = t₁ ∨ x.2 = t₂) →
        C * aU u p ≤ D →
        ∃ B : Set Config, DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site) ∧
          (∀ V : Finset Site, FarApart R D (U : Set Site) V → ∀ n : Config, n ∉ B → Gam μ N n U V ≤ C * Real.exp (-c * D)) ∧
          ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → FarApart R (3 * δ * D) (A₀ : Set Site) N →
            ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex μ A₂ σ w ^ 2 ∂μ ≤ C * Real.exp (-c * D) * ∫ σ, w σ ^ 2 ∂μ := by
  obtain ⟨C₂, a, l₀, hC₂, ha, hl₀, hrate⟩ := exists_box_rate C₀ C₁ c₁ hC₀ hC₁ hc₁
  set E := Real.exp C₀ with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hC₀.le
  -- the number `2k` of separators, and `δ = 1 / (32 k)`
  obtain ⟨k, hk⟩ := exists_nat_ge (max 2 (800 / a))
  have hk2 : (2 : ℝ) ≤ k := (le_max_left _ _).trans hk
  have hka : 800 / a ≤ k := (le_max_right _ _).trans hk
  rw [div_le_iff₀ ha] at hka
  have hk0 : (0 : ℝ) < k := by linarith
  set δ : ℝ := 1 / (32 * k) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδk : δ * k = 1 / 32 := by rw [hδ]; field_simp
  have hδ64 : δ ≤ 1 / 64 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set C₃ := C₂ * Real.exp a with hC₃
  have hC₃0 : 0 < C₃ := by positivity
  obtain ⟨C, hGC, hC⟩ := exists_threshold (a := a) (δ := δ) (G := 48 * E + 32 * C₃) (A := A) (l₀ := l₀) ha hδ0 (by linarith) hA
    (by linarith)
  refine ⟨C, a / 256, δ, 2, by linarith, by positivity, hδ0, hδ64, ?_, ?_⟩
  · rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  intro u hu hu1 R hR μ h hM hL hY p U N t₁ t₂ D hU hN hD
  obtain ⟨hD8, hD1, hD2, hD3, hD4, hD5, hD6⟩ := hC u D p hu hu1 hD
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hD0 : 0 < D := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  -- the radius of the boxes and the first separator, in lattice steps
  set L : ℕ := ⌊δ * D * R⌋₊ with hLdef
  have hL1 : (L : ℝ) ≤ δ * D * R := Nat.floor_le (by positivity)
  have hL2 : δ * D * R < L + 1 := Nat.lt_floor_add_one _
  set K₀ : ℕ := ⌊D * R / 4⌋₊ with hKdef
  have hK1 : (K₀ : ℝ) ≤ D * R / 4 := Nat.floor_le (by positivity)
  have hK2 : D * R / 4 < K₀ + 1 := Nat.lt_floor_add_one _
  have hDR : 0 < D * R := by positivity
  have hLR : 8 * R ≤ L := by
    have h1 : (9 : ℝ) * R ≤ δ * D * R := mul_le_mul_of_nonneg_right (by linarith) hR0.le
    have h2 : (8 * R : ℝ) < L + 1 := by linarith
    have h3 : 8 * R < L + 1 := by exact_mod_cast h2
    omega
  have hK₀ : 16 * L ≤ K₀ := by
    have h1 : δ * (D * R) ≤ 1 / 64 * (D * R) := mul_le_mul_of_nonneg_right hδ64 hDR.le
    have h2 : (16 * L : ℝ) < K₀ + 1 := by linarith
    have h3 : 16 * L < K₀ + 1 := by exact_mod_cast h2
    omega
  -- all separators have a distance at most `D / 2`
  have hKk : ((K₀ + 4 * L * (2 * k) : ℕ) : ℝ) ≤ D / 2 * R := by
    push_cast
    have h1 : 8 * k * (L : ℝ) ≤ 8 * k * (δ * D * R) := mul_le_mul_of_nonneg_left hL1 (by positivity)
    have h2 : 8 * k * (δ * D * R) = 8 * (δ * k) * (D * R) := by ring
    rw [h2, hδk] at h1
    linarith
  -- the size of the boxes in units
  set l : ℝ := (L : ℝ) / R with hl
  have hl1 : δ * D - 1 ≤ l := by
    rw [hl, le_div_iff₀ hR0]
    linarith
  obtain ⟨M, hM1, hMs, hMsize⟩ := hrate l (by linarith)
  have hPR := hY (l - 5) (by linarith)
  choose Φ Ψ hdef hbox using fun x : Site => h.exists_box_defect hM hC₀.le hL hM1 hR hLR hPR hMs x N hN
  -- the numbers `s ≤ ε`, `Z`, `q`
  set t : ℝ := a * (δ * D) with ht
  have hsize : C₂ * Real.exp (-a * l) ≤ C₃ * Real.exp (-t) := by
    rw [hC₃, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le
    have := mul_le_mul_of_nonneg_left hl1 ha.le
    linarith
  have htk : t * k = a * D / 32 := by
    have h1 : t * k = a * D * (δ * k) := by rw [ht]; ring
    rw [h1, hδk]; ring
  obtain ⟨hsε, hEε, hZq, hq1, hqk, hfin₁, hfin₂⟩ := pin_scalars hE1 hC₃0 ha hD0 (show 0 < t by positivity) p k htk hGC hD3 hD4 hD5 hD6
  have hZ : ∀ i < 2 * k, ((p * (4 * (2 * (K₀ + 4 * L * i + 1) / R + 1)) : ℕ) : ℝ) ≤ 8 * (p * D) := fun i hi => by
    have h1 : ((K₀ + 4 * L * i : ℕ) : ℝ) ≤ D / 2 * R := by
      refine le_trans ?_ hKk
      exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
    have h2 := sidePatches_le (by omega : 1 ≤ R) h1
    rw [Nat.cast_mul, Nat.cast_mul]
    have h3 : ((4 : ℕ) : ℝ) * ((2 * (K₀ + 4 * L * i + 1) / R + 1 : ℕ) : ℝ) ≤ 8 * D := by
      push_cast at h2 ⊢
      linarith
    calc _ ≤ (p : ℝ) * (8 * D) := mul_le_mul_of_nonneg_left h3 hp0
      _ = 8 * (p * D) := by ring
  obtain ⟨B, hB1, hB2, hB3⟩ := h.exists_event hM (k := k) hL (by omega) hLR hK₀ N hU (by positivity) hsε (Real.exp_pos _)
    (fun x => (hdef x).mono_size (hMsize.trans hsize)) (fun x n hx B hB => hbox x n _ hx hEε B hB) (by positivity) hZ hZq hq1 hqk
  refine ⟨B, hB1, fun V hV n hn => (hB2 V (fun u' hu' v hv => ?_) n hn).trans hfin₁, fun A₂ A₀ w hw hA₀ =>
    (hB3 A₂ A₀ w hw fun y hy z hz => ?_).trans (mul_le_mul_of_nonneg_right hfin₂ (integral_nonneg fun σ => sq_nonneg _))⟩
  · have h1 := hV u' hu' v hv
    rw [siteDist_eq, le_div_iff₀ hR0] at h1
    have h2 : ((K₀ + 4 * L * (2 * k) : ℕ) : ℝ) < latDist u' v := by linarith
    exact_mod_cast h2
  · have h1 := hA₀ y hy z hz
    rw [siteDist_eq, le_div_iff₀ hR0] at h1
    have h2 : 0 < δ * D * R := by positivity
    have h3 : (2 * L : ℝ) < latDist y z := by linarith
    exact_mod_cast h3

end IsingParticleCounting
