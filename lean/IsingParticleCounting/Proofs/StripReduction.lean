-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripFree
public import IsingParticleCounting.Proofs.StripLowStep
public import IsingParticleCounting.Proofs.StripTransfer
public import IsingParticleCounting.Proofs.TwoSector

@[expose] public section

/-!
# The strip in a weak field: from the cited estimates to the two intermediate statements

`stripDom_of`: the energies in a weak field are at least `19/20` of the energies without a field, up to a small error.
`stripLow_of`: a form in the positions of two walls bounds the low energies from below, and the dimension is kept.
-/

namespace IsingParticleCounting

open Matrix Finset Filter Topology PartP

/-- The largest eigenvalue of `T̂_u` is at least `1`. -/
theorem one_le_top (hvac : VacuumBound) {u W : ℝ} (hu : 0 ≤ u) {R N : ℕ} (hR : 1 ≤ R) (hW : 1 ≤ W) (hN : |(N : ℝ) - 2 * W * R| ≤ 1)
    {φ : Fin (Fintype.card (Fin N → Bool)) → (Fin N → Bool) → ℂ} (hφ : IsONB φ) {t : Fin (Fintype.card (Fin N → Bool)) → ℝ}
    (ht : Antitone t) (htpos : ∀ i, 0 < t i) (hT : That u R N = diagOp φ t) : 1 ≤ t ⟨0, Fintype.card_pos⟩ := by
  obtain ⟨C₁, χ₀, -, -, hvac⟩ := hvac
  have hR0 : (0 : ℝ) < R := by positivity
  have h2 := (hvac R hR W hW N hN univ u hu).1
  rw [vacuumShift_univ, hT, topEig_eq hφ ht] at h2
  have h3 : 0 ≤ (R : ℝ) * Real.log (t ⟨0, Fintype.card_pos⟩) := by linarith
  have h4 := nonneg_of_mul_nonneg_right h3 hR0
  by_contra hcon
  exact absurd h4 (not_le.2 (Real.log_neg (htpos _) (not_le.1 hcon)))

/-- **Domination by the energies without a field.** -/
theorem stripDom_of (hvac : VacuumBound) : StripDom := by
  have hvac' := hvac
  obtain ⟨C₁, χ₀, hC₁, hχ₀, hvac⟩ := hvac
  refine ⟨C₁ + 25 * χ₀, 1 / 4, by positivity, by norm_num, fun u hu hu' W hW1 hW2 WR N hWN => ?_⟩
  have hW : 4 ≤ 2 * W := four_le_width hu hu' hW1
  filter_upwards [widths_eventually (by linarith) hWN] with R hw i
  obtain ⟨hR1, hWR1, -, hN, hN1, -, hNR⟩ := hw
  have hR0 : (0 : ℝ) < R := by positivity
  obtain ⟨φ, t, hφ, hT, ht, htpos, hE⟩ := exists_That_basis hR1 hN1 u
  obtain ⟨φ₀, b, hφ₀, hB, hb, hbpos, hE₀⟩ := exists_B_basis hR1 hN1
  -- the vacuum
  have h1 : 0 ≤ Real.log (t ⟨0, Fintype.card_pos⟩) :=
    Real.log_nonneg (one_le_top hvac' hu.le hR1 hWR1 hN hφ ht htpos hT)
  -- the comparison of the eigenvalues
  set c : ℝ := Real.exp (-vacuumShift (20 * u) R (N R) univ / R) ^ (1 / 20 : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have h2 : t i ≤ c * b i ^ (1 - 1 / 20 : ℝ) := by
    refine hφ.le_of_form_le hφ₀ (t := fun j => c * b j ^ (1 - 1 / 20 : ℝ)) ht (fun j k hjk => ?_) (fun v => ?_) i
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hbpos k).le (hb hjk) (by norm_num)) hc0.le
    · have h3 := form_That_le hR1 hN1 (α := 20) (by norm_num) u v
      unfold form at h3
      rw [hT, hB, hφ₀.cfc_diagOp, ← hc] at h3
      refine h3.trans (le_of_eq ?_)
      rw [hφ₀.form_eq, hφ₀.form_eq, mul_sum]
      exact sum_congr rfl fun j _ => by ring
  have h3 : Real.log (t i) ≤ 1 / 20 * (-vacuumShift (20 * u) R (N R) univ / R) + (1 - 1 / 20) * Real.log (b i) := by
    refine (Real.log_le_log (htpos i) h2).trans (le_of_eq ?_)
    rw [Real.log_mul hc0.ne' (Real.rpow_pos_of_pos (hbpos i) _).ne', Real.log_rpow (hbpos i), hc, Real.log_rpow (Real.exp_pos _),
      Real.log_exp]
  have h4 := (hvac R hR1 (WR R) hWR1 (N R) hN univ (20 * u) (by linarith)).2
  rw [card_univ, Fintype.card_fin] at h4
  rw [hE, hE₀, Real.log_div (htpos i).ne' (htpos _).ne']
  have h5 : (R : ℝ) * Real.log (t i) ≤ 1 / 20 * -vacuumShift (20 * u) R (N R) univ + (1 - 1 / 20) * (R * Real.log (b i)) := by
    have h6 := mul_le_mul_of_nonneg_left h3 hR0.le
    refine h6.trans (le_of_eq ?_)
    field_simp
  have h7 : 1 / 20 * -vacuumShift (20 * u) R (N R) univ ≤ (C₁ + 25 * χ₀) * (u + u ^ 2 * (2 * W)) := by
    have h8 : 1 / 2 * χ₀ * ((N R : ℝ) / R) * (20 * u) ^ 2 ≤ 1 / 2 * χ₀ * (5 * W) * (20 * u) ^ 2 := by gcongr
    have h9 : 0 ≤ C₁ * (u ^ 2 * (2 * W)) := by positivity
    have h10 : 0 ≤ χ₀ * u := by positivity
    nlinarith
  have h8 : 0 ≤ (R : ℝ) * Real.log (t ⟨0, Fintype.card_pos⟩) := mul_nonneg hR0.le h1
  nlinarith

/-- **The space of the low energies**, orthogonal to a vector `w`: its dimension is at least the number of the energies up to `a`
above the vacuum, and `R (‖v‖² - ⟨v, T̂_u v⟩) ≤ a ‖v‖²` on it. -/
theorem exists_low_space {u : ℝ} {R N : ℕ} (hR : 1 ≤ R) {φ : Fin (Fintype.card (Fin N → Bool)) → (Fin N → Bool) → ℂ} (hφ : IsONB φ)
    {t : Fin (Fintype.card (Fin N → Bool)) → ℝ} (ht : Antitone t) (htpos : ∀ i, 0 < t i) (h1 : 1 ≤ t ⟨0, Fintype.card_pos⟩)
    (hE : ∀ i, stripEnergy u R N i = -R * Real.log (t i / t ⟨0, Fintype.card_pos⟩)) (w : (Fin N → Bool) → ℂ) (a : ℝ) :
    ∃ F : Submodule ℂ ((Fin N → Bool) → ℂ), stripCount u R N a ≤ Module.finrank ℂ F ∧
      ∀ v ∈ F, star w ⬝ᵥ v = 0 ∧ R * (normSq v - form (diagOp φ t) v) ≤ a * normSq v := by
  classical
  have hR0 : (0 : ℝ) < R := by positivity
  by_cases ha : a < 0
  · -- no energy is negative
    refine ⟨⊥, ?_, fun v hv => ?_⟩
    · have h2 : stripCount u R N a = 0 := by
        unfold stripCount
        rw [card_eq_zero, filter_eq_empty_iff]
        rintro i - ⟨-, h3⟩
        rw [hE] at h3
        have h4 : t i / t ⟨0, Fintype.card_pos⟩ ≤ 1 := by
          rw [div_le_one (htpos _)]; exact ht (Fin.mk_le_of_le_val (Nat.zero_le _))
        have h5 := Real.log_nonpos (div_pos (htpos i) (htpos _)).le h4
        nlinarith
      rw [h2]
      exact Nat.zero_le _
    · rw [Submodule.mem_bot] at hv
      subst hv
      simp [form, normSq]
  · push Not at ha
    set o : Fin (Fintype.card (Fin N → Bool)) := ⟨0, Fintype.card_pos⟩ with ho
    set J := insert o (univ.filter fun i : Fin (Fintype.card (Fin N → Bool)) => 0 < i.val ∧ stripEnergy u R N i ≤ a) with hJ
    obtain ⟨F, hF, hFv⟩ := IsONB.card_le_finrank (ψ := φ) (Fintype.card_fin _) J w
    refine ⟨F, ?_, fun v hv => ⟨(hFv v hv).1, ?_⟩⟩
    · have h2 : J.card = stripCount u R N a + 1 := by
        rw [hJ, card_insert_of_notMem (by simp [ho])]
        rfl
      omega
    · have h2 : ∀ i ∈ J, 1 - a / R ≤ t i := by
        intro i hi
        rcases mem_insert.1 hi with rfl | hi
        · have : 0 ≤ a / R := by positivity
          linarith
        · have h3 := (mem_filter.1 hi).2.2
          rw [hE] at h3
          have h4 : 0 < t i / t o := div_pos (htpos i) (htpos o)
          have h5 : -(a / R) ≤ Real.log (t i / t o) := by
            rw [neg_le, le_div_iff₀ hR0]
            linarith
          have h6 := (Real.add_one_le_exp (-(a / R))).trans ((Real.exp_le_exp.2 h5).trans (Real.exp_log h4).le)
          have h7 : t i / t o ≤ t i := div_le_self (htpos i).le h1
          linarith
      have h3 : (1 - a / R) * normSq v ≤ form (diagOp φ t) v := by
        unfold form normSq
        rw [hφ.form_eq, hφ.normSq_eq, mul_sum]
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ J
        · exact mul_le_mul_of_nonneg_right (h2 i hi) (by positivity)
        · rw [(hFv v hv).2 i hi]; simp
      have h4 := mul_le_mul_of_nonneg_left h3 hR0.le
      have h5 : (R : ℝ) * ((1 - a / R) * normSq v) = R * normSq v - a * normSq v := by field_simp
      linarith

/-- **The low energies are bounded from below by a form in the positions of two walls.** -/
theorem stripLow_of {𝒲 : Set (ℕ → ℝ)} (hP : PartPInputs 𝒲) : StripLow 𝒲 := by
  obtain ⟨χ₁, χ₂, hχ, ⟨C₁, a₁, hC₁, ha₁, hcomm⟩⟩ := hP.commutator
  obtain ⟨C₀, a₀, hC₀, ha₀, hred⟩ := twoSectorReduction_of hP.vacuum hP.twoSided hP.magnetization hχ
  obtain ⟨C₂, a₂, hC₂, ha₂, hpot⟩ := hP.potential
  obtain ⟨C₃, a₃, hC₃, ha₃, hult⟩ := hP.ultra
  obtain ⟨C₄, a₄, hC₄, ha₄, hfour⟩ := hP.four
  refine ⟨C₀ + 4000 * C₁ + 8001 * C₂ + 20 * (C₃ + C₄), min (1 / 4) (min (min a₀ a₁) (min a₂ (min a₃ a₄))), by positivity, by positivity,
    fun u hu hu' W hW1 hW2 WR hWc N hWN δ hδ => ?_⟩
  have hu4 : u ≤ 1 / 4 := hu'.trans (min_le_left _ _)
  have hu'' := hu'.trans (min_le_right _ _)
  have hr : WidthRange u W := ⟨by linarith, by linarith⟩
  have hW : 4 ≤ 2 * W := four_le_width hu hu4 hW1
  obtain ⟨o, ho, hpot⟩ := hpot u hu (hu''.trans ((min_le_right _ _).trans (min_le_left _ _))) W hr WR hWc N hWN
  set ℓ := Real.log (1 / u) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    refine Real.exp_one_lt_d9.le.trans ?_
    rw [le_div_iff₀ hu]
    linarith
  -- the error that vanishes at fixed `u` and `W`
  have ho' : ∀ᶠ R : ℕ in atTop, |o R| ≤ δ / (u * C₂ * (2 * W)) := by
    have h1 : Tendsto (fun R => |o R|) atTop (𝓝 0) := by simpa using ho.abs
    exact h1.eventually (eventually_le_nhds (by positivity))
  filter_upwards [widths_eventually (by linarith) hWN, ho', hpot,
    tendsto_kappaR.eventually (eventually_ge_nhds (show (3 : ℝ) < 4 by norm_num)),
    hred u hu (hu''.trans ((min_le_left _ _).trans (min_le_left _ _))) W hr WR N hWN,
    hcomm u hu (hu''.trans ((min_le_left _ _).trans (min_le_right _ _))) W hr WR hWc N hWN,
    hult u hu (hu''.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) W hr WR hWc N hWN,
    hfour u hu (hu''.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) W hr WR hWc N hWN]
    with R hw hoR hpotR hκ hredR hcommR hultR hfourR a _
  obtain ⟨hR1, hWR1, hWR2, hN, hN1, -, -⟩ := hw
  obtain ⟨f⟩ := exists_stripFrame hR1 hN1
  obtain ⟨φ, t, hφ, hT, ht, htpos, hE⟩ := exists_That_basis hR1 hN1 u
  have h1 := one_le_top hP.vacuum hu.le hR1 hWR1 hN hφ ht htpos hT
  obtain ⟨F, hF, hFv⟩ := exists_low_space hR1 hφ ht htpos h1 hE (vacuum R (N R)) a
  refine ⟨F, lowMap χ₁ R (N R), hF, fun ψ i j => f.twoWall_antisymm _ i j, fun ψ hψ => ?_⟩
  obtain ⟨hψ0, hψ1⟩ := hFv ψ hψ
  have hG : lowMap χ₁ R (N R) ψ = twoWall R (N R) (opX χ₁ R (N R) *ᵥ ψ) := rfl
  have hsplit := f.normSq_split hR1 hχ hψ0
  rw [hG, f.pairNormSq_opX hR1, f.pairForm_opX hR1]
  have hle : normSq (opX χ₁ R (N R) *ᵥ ψ) ≤ normSq ψ := by linarith [normSq_nonneg (opY χ₂ R (N R) *ᵥ ψ)]
  refine ⟨hle, ?_⟩
  -- the bound for the field, with its error
  set P : ℝ := C₂ * (8000 * ℓ + 2 * W * u + 2 * W * |o R|) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hpot' : ∀ ψ : (Fin (N R) → Bool) → ℂ, |form (Qmid R (N R) * Vbulk u R (N R) * Qmid R (N R)) ψ +
      2 * M0 * pairDist R (twoWall R (N R) (Qmid R (N R) *ᵥ ψ))| ≤ P * normSq ψ := by
    intro ψ
    refine (hpotR ψ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₂.le) (normSq_nonneg ψ))
    rw [collar_eq, ← hℓ]
    have h2 : Real.exp (-kappaR R * (8000 * ℓ) / 4) ≤ u := by
      calc Real.exp (-kappaR R * (8000 * ℓ) / 4) ≤ Real.exp (-ℓ) := Real.exp_le_exp.2 (by nlinarith)
        _ = u := by rw [hℓ, one_div, Real.log_inv, neg_neg, Real.exp_log hu]
    have h3 : WR R * Real.exp (-kappaR R * (8000 * ℓ) / 4) ≤ 2 * W * u :=
      mul_le_mul hWR2 h2 (Real.exp_pos _).le (by linarith)
    have h4 : WR R * o R ≤ 2 * W * |o R| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul_of_nonneg_right hWR2 (abs_nonneg _))
    linarith
  have hU : 0 ≤ C₃ * WR R := by positivity
  have hU' : 0 ≤ C₄ * WR R * ℓ := by positivity
  have hmain := f.low_form hR1 hχ hu hU hU' hP0 hredR hpot' hultR hfourR hψ0
  rw [hT] at hmain
  -- the sum of the errors
  have herr : u * P + 20 * u ^ 2 * (C₃ * WR R + C₄ * WR R * ℓ) + u / 2 * opNorm (doubleComm χ₁ χ₂ u R (N R)) + C₀ * u * ℓ ≤
      (C₀ + 4000 * C₁ + 8001 * C₂ + 20 * (C₃ + C₄)) * (u + u ^ 2 * (2 * W)) * ℓ + δ := by
    have h2 : u / 2 * opNorm (doubleComm χ₁ χ₂ u R (N R)) ≤ 4000 * C₁ * u * ℓ := by
      rw [collar_eq, ← hℓ] at hcommR
      have := mul_le_mul_of_nonneg_left hcommR (show 0 ≤ u / 2 by positivity)
      linarith
    have h3 : u * (C₂ * (2 * W * |o R|)) ≤ δ := by
      rw [le_div_iff₀ (by positivity)] at hoR
      linarith
    have hx : 0 ≤ u ^ 2 * (2 * W) := by positivity
    have h4 : u ^ 2 * (2 * W) ≤ u ^ 2 * (2 * W) * ℓ := le_mul_of_one_le_right hx hℓ1
    have h5 : u ^ 2 * WR R ≤ u ^ 2 * (2 * W) := mul_le_mul_of_nonneg_left hWR2 (by positivity)
    have h6 : 20 * u ^ 2 * (C₃ * WR R + C₄ * WR R * ℓ) ≤ 20 * (C₃ + C₄) * (u ^ 2 * (2 * W) * ℓ) := by
      have h7 : C₃ * (u ^ 2 * WR R) ≤ C₃ * (u ^ 2 * (2 * W) * ℓ) := mul_le_mul_of_nonneg_left (h5.trans h4) hC₃.le
      have h8 : C₄ * (u ^ 2 * WR R * ℓ) ≤ C₄ * (u ^ 2 * (2 * W) * ℓ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (by linarith)) hC₄.le
      linarith
    have h9 : u * (C₂ * (2 * W * u)) ≤ C₂ * (u ^ 2 * (2 * W) * ℓ) := by
      have := mul_le_mul_of_nonneg_left h4 hC₂.le
      linarith
    have h10 : 0 ≤ u * ℓ := by positivity
    have h11 : 0 ≤ u ^ 2 * (2 * W) * ℓ := by positivity
    have e1 : u * P = 8000 * C₂ * (u * ℓ) + u * (C₂ * (2 * W * u)) + u * (C₂ * (2 * W * |o R|)) := by rw [hPdef]; ring
    have e2 : (C₀ + 4000 * C₁ + 8001 * C₂ + 20 * (C₃ + C₄)) * (u + u ^ 2 * (2 * W)) * ℓ =
        (C₀ * (u * ℓ) + 4000 * C₁ * (u * ℓ) + 8001 * (C₂ * (u * ℓ)) + 20 * (C₃ + C₄) * (u * ℓ)) +
        (C₀ * (u ^ 2 * (2 * W) * ℓ) + 4000 * C₁ * (u ^ 2 * (2 * W) * ℓ) + 8001 * (C₂ * (u ^ 2 * (2 * W) * ℓ)) +
          20 * (C₃ + C₄) * (u ^ 2 * (2 * W) * ℓ)) := by ring
    have p1 := mul_nonneg hC₂.le h10
    have p2 := mul_nonneg (show 0 ≤ 20 * (C₃ + C₄) by positivity) h10
    have p3 := mul_nonneg hC₀.le h11
    have p4 := mul_nonneg (show 0 ≤ 4000 * C₁ by positivity) h11
    have p5 := mul_nonneg hC₂.le h11
    rw [e1, e2]
    linarith
  have hlog : Real.log u⁻¹ = ℓ := by rw [hℓ, one_div]
  rw [hlog]
  have hfin := mul_le_mul_of_nonneg_right herr (normSq_nonneg ψ)
  change _ ≤ _ * normSq ψ
  change 1.05 * mu * (normSq ψ - _) + _ + _ ≤ _
  linarith

end IsingParticleCounting
