-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Start
public import IsingParticleCounting.Proofs.DistantStart
public import IsingParticleCounting.Proofs.DistantDecay

@[expose] public section

/-!
# The starting bounds for the mixing estimates

`patchStart_of`: bounded cross ratios at all scales uniformly in the field, and the relative error `C e^{-c u s}` for a unit patch and any
set at distance `s ≥ 1`. The constants do not depend on the field `u ∈ (0, 1]`.
-/

open LatticeGibbs MeasureTheory Filter

namespace IsingParticleCounting

theorem CrossBound.mono {C C' : ℝ} {R : ℕ} (h : CrossBound C R) (hC : C ≤ C') : CrossBound C' R := by
  intro r x g Λ B V τ hr hr1 hB hV hBx hd ξ ξ' η η'
  have h0 : ∀ ζ : Config, 0 ≤ finPr (betaR R) g Λ τ (B ∪ V) ζ := fun ζ => (finPr_pos _ _ _ _ (Finset.union_subset hB hV) ζ).le
  exact (h r x g Λ B V τ hr hr1 hB hV hBx hd ξ ξ' η η').trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hC) (mul_nonneg (h0 _) (h0 _)))

/-- The cited recursion for the cells at all large scales, with constants that do not depend on the scale. -/
theorem exists_cellTest (hF : PartFourInputs) :
    ∃ (C₀ K₁ H C₁ κ : ℝ) (N R₀ : ℕ), 0 < C₀ ∧ 4 ≤ H ∧ ∀ R : ℕ, R₀ ≤ R → 1 ≤ R ∧ PlusMeanBound C₁ R ∧
      ∃ (l : ℕ) (A : Site → Finset Site), (R : ℝ) ≤ κ * l ∧ CellTest C₀ K₁ H N R l A := by
  obtain ⟨C₀, Ra, hCr⟩ := hF.cross
  obtain ⟨C₁, Rb, hPl⟩ := hF.plusMean
  obtain ⟨H, N, hH, l₁, hl₁, hTest⟩ := hF.localTest
  set l₀ := min l₁ 1 with hl₀
  have hl₀0 : 0 < l₀ := lt_min hl₁ one_pos
  obtain ⟨K₁, Rc, hRc⟩ := hTest l₀ hl₀0 (min_le_left _ _)
  obtain ⟨Rd, hRd⟩ := exists_nat_ge (2 / l₀)
  refine ⟨max C₀ 1, max K₁ 0, H, C₁, 2 / l₀, N, Ra + Rb + Rc + Rd + 1, lt_max_of_lt_right one_pos, hH, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR1
  have hRd' : 2 / l₀ ≤ R := hRd.trans (by exact_mod_cast (by omega : Rd ≤ R))
  have hlR : 2 ≤ l₀ * R := by rwa [div_le_iff₀ hl₀0, mul_comm] at hRd'
  set l := ⌊l₀ * R⌋₊ with hl
  have hl2 : l₀ * R < l + 1 := Nat.lt_floor_add_one _
  have hl3 : (l : ℝ) ≤ l₀ * R := Nat.floor_le (by positivity)
  obtain ⟨A, _, hA1, hA2, hA3, hA4⟩ := hRc R (by omega) l hl
  have hl1' : (1 : ℝ) ≤ l := by
    have : (0 : ℝ) < l := by linarith
    exact_mod_cast this
  refine ⟨hR1, hPl R (by omega), l, A, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hl₀0]; linarith
  · refine ⟨hR1, by exact_mod_cast hl1', ?_, hH, le_max_of_le_right zero_le_one, le_max_right _ _, (hCr R (by omega)).mono (le_max_left _ _),
      hA2, hA1, hA3, fun n a w ha ha1 hw => ?_⟩
    · have : (l : ℝ) ≤ R := hl3.trans (by nlinarith [min_le_right l₁ 1])
      exact_mod_cast this
    · have hsub : sqr (cellPt l w) ⌊(H + 2) * l⌋₊ ⊆ sqr 0 n := by
        refine sqr_subset ?_
        have h1 : ((⌊(H + 2) * (l : ℝ)⌋₊ : ℕ) : ℝ) ≤ (H + 2) * l := Nat.floor_le (by nlinarith)
        have h2 : (latDist 0 (cellPt l w) : ℝ) = l * latDist 0 w := by rw [latDist_cellPt]; push_cast; ring
        have h3 : (latDist 0 (cellPt l w) : ℝ) + (⌊(H + 2) * (l : ℝ)⌋₊ : ℕ) ≤ n := by rw [h2]; linarith
        exact_mod_cast h3
      refine (hA4 (sqr 0 n) (fun _ => a) w hsub fun _ _ => ⟨ha, ha1⟩).trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_) le_rfl)
      have hcell : cell l w ⊆ sqr 0 n := (sqr_mono _ (Nat.le_floor (by nlinarith))).trans hsub
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => siteInfl_nonneg (betaR_nonneg R) _ (hcell hx))

/-- **The starting bounds**: bounded cross ratios uniformly in the field, and a rate proportional to the field for a unit patch and any
distant set. -/
theorem patchStart_of (hF : PartFourInputs) (C₁ : ℝ) (hgap : GapStart C₁) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ UniformLocalBound C₀) ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PatchStart C c := by
  obtain ⟨C₀, K₁, H, Cm, κ, N, R₀, hC₀, hH, hall⟩ := exists_cellTest hF
  have hlocal : ∀ u : ℝ, 0 < u → ∀ R : ℕ, R₀ ≤ R → LocalBound C₀ R (law u R) := fun u hu R hR => by
    obtain ⟨hR1, _, _, _, _, hT⟩ := hall R hR
    exact localBound_of_cross hT.cross hR1 hu.le
  refine ⟨⟨C₀, hC₀, fun u hu _ => (eventually_ge_atTop R₀).mono fun R hR => hlocal u hu R hR⟩, ?_⟩
  set E := Real.exp C₀ * ((9 * κ) ^ 2 * (12 * K₁ *
    (384 * (34 * K₁ * (28 * (1 + 2 * |Cm|) + 20 * C₀) + C₀ * (48 * (H + 1)) ^ 2)) + C₀ * (8 * (H + 1)) ^ 2)) with hE
  have hE0 : 0 ≤ E := by
    obtain ⟨_, _, _, _, _, hT⟩ := hall R₀ le_rfl
    have := hT.hK₁
    positivity
  obtain ⟨C, c, hC, hc, hdecay⟩ := patchRatio_decay C₀ C₁ (64 * E) (128 * (H + 2)) (by positivity) (by linarith)
  refine ⟨C, c, hC, hc, fun u hu hu1 => ?_⟩
  filter_upwards [hgap u hu hu1, eventually_ge_atTop R₀] with R hgapR hR
  obtain ⟨hR1, hP, l, A, hκ, hT⟩ := hall R hR
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  refine hdecay u hu hu1 R hR1 (law u R) (law_fkg hu.le R) (law_markov hu.le R) (hlocal u hu R hR) hgapR.2 fun s hs => ?_
  have hsR : 128 * (H + 2) * R ≤ s * R := mul_le_mul_of_nonneg_right hs (by linarith)
  have hsR8 : 8 ≤ s * R := by nlinarith
  set n := ⌊s * R / 4⌋₊ with hn
  have hn1 : (n : ℝ) ≤ s * R / 4 := Nat.floor_le (by positivity)
  have hn2 : s * R / 4 < n + 1 := Nat.lt_floor_add_one _
  have hn3 : s * R / 8 ≤ n := by linarith
  refine (hT.patchRatio_start hP hκ (n := n) (by linarith) hu hu1 (by linarith)).mono ?_
  rw [← hE, mul_comm 64 E, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hE0
  have hs0 : 0 < s := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (R : ℝ) / (u * n) ≤ 8 / (u * s) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ((R : ℝ) / (u * n)) ^ 2 ≤ (8 / (u * s)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = _ := by rw [div_pow]; norm_num

end IsingParticleCounting
