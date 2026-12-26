-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SquareCount
public import IsingParticleCounting.Proofs.FiniteInputs
public import IsingParticleCounting.Proofs.SeparatorMany
public import IsingParticleCounting.Proofs.DistantStep

@[expose] public section

/-!
# The total influence of the boundary of a square

In the homogeneous field `a ∈ (0, 1]` the total influence of the boundary of a square of radius `s = n / R` is at most `C s / a`
(`total_influence`). The boundary layer of width one costs at most `C a s` in the logarithm of the quotient of the partition functions, and
the ring at its inner side at most `C s`.
-/

open LatticeGibbs

namespace IsingParticleCounting

theorem abs_finMean_spin_le (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) (x : Site) :
    |finMean β h Λ τ fun σ => spin (σ x)| ≤ 1 :=
  abs_gibbsMean_le _ _ _ _ fun _ => abs_le.2 ⟨neg_one_le_spin _, spin_le_one _⟩

/-- The mean of a spin at distance `j` from the inner side of the boundary, with plus spins outside and without a field. -/
theorem finMean_layer_le {C₀ : ℝ} {R : ℕ} (hC : PlusMeanBound C₀ R) (hR : 1 ≤ R) {n j : ℕ} (hj : j < R) {x : Site}
    (hx : latDist 0 x + j = n) :
    finMean (betaR R) (fun _ => 0) (sqr 0 n) (fun _ => true) (fun σ => spin (σ x)) ≤
      (1 + 2 * |C₀|) * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine ((le_abs_self _).trans (abs_finMean_spin_le _ _ _ _ _)).trans ?_
    simp
  · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have e1 : (j : ℝ) / R * R = j := div_mul_cancel₀ _ hR0.ne'
    have hQ : Qr R (j / R) x = sqr x j := by rw [Qr, e1, Nat.floor_natCast]
    have h1 := hC (j / R) x (by rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hj1 hR0.le)
      ((div_le_one hR0).2 (by exact_mod_cast hj.le))
    rw [hQ, e1] at h1
    have h2 := finMean_true_anti (betaR_nonneg R) (fun _ => 0) (sqr_subset hx.le : sqr x j ⊆ sqr 0 n) (fun _ => true)
      (mem_sqr_iff.2 (by rw [latDist_self]; exact Int.natCast_nonneg j))
    refine h2.trans (h1.trans ?_)
    have h3 : (j : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by
      have h4 : ((2 : ℝ) * j) ^ (-(1 / 8 : ℝ)) ≤ ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity)] at h4
      have h5 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by
        have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rwa [Real.rpow_neg_one, ← one_div] at this
      have h6 : 0 ≤ (j : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
      nlinarith
    have h4 : 0 ≤ ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by positivity
    have h5 : 0 ≤ (j : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
    calc C₀ * (j : ℝ) ^ (-(1 / 8 : ℝ)) ≤ |C₀| * (j : ℝ) ^ (-(1 / 8 : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self _) h5
      _ ≤ |C₀| * (2 * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ))) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ _ := by nlinarith

/-- The influence on the boundary layer without a field. -/
theorem sum_layer_le {C₀ : ℝ} {R : ℕ} (hC : PlusMeanBound C₀ R) (hR : 1 ≤ R) {n : ℕ} (hn : R ≤ n) :
    (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ sqr 0 n \ sqr 0 (n - R), siteInfl (betaR R) (fun _ => 0) (sqr 0 n) x ≤
      28 * (1 + 2 * |C₀|) * (n / R) := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hR.trans hn
  set K := 1 + 2 * |C₀| with hK
  have hK0 : 0 ≤ K := by positivity
  have hcover : sqr 0 n \ sqr 0 (n - R) ⊆ (Finset.range R).biUnion fun j => sphere (n - j) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    rw [mem_sqr_iff] at h1 h2
    have h0 := latDist_nonneg 0 x
    refine Finset.mem_biUnion.2 ⟨n - (latDist 0 x).toNat, Finset.mem_range.2 (by omega), mem_sphere.2 (by omega)⟩
  have hterm : ∀ x ∈ sqr 0 n, 0 ≤ siteInfl (betaR R) (fun _ => 0) (sqr 0 n) x := fun x hx => siteInfl_nonneg (betaR_nonneg R) _ hx
  have hsph : ∀ j ∈ Finset.range R, ∑ x ∈ sphere (n - j), siteInfl (betaR R) (fun _ => 0) (sqr 0 n) x ≤
      24 * n * K * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 : ∀ x ∈ sphere (n - j), siteInfl (betaR R) (fun _ => 0) (sqr 0 n) x ≤ 2 * (K * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ))) := by
      intro x hx
      have hx' := mem_sphere.1 hx
      rw [siteInfl_zero _ (mem_sqr_iff.2 (by omega))]
      exact mul_le_mul_of_nonneg_left (finMean_layer_le hC hR hj' (by omega)) (by norm_num)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have h2 : ((sphere (n - j)).card : ℝ) ≤ 12 * n := by
      have h3 := card_sphere_le (n - j)
      have h4 : (sphere (n - j)).card ≤ 12 * n := by omega
      exact_mod_cast h4
    calc _ ≤ 12 * (n : ℝ) * (2 * (K * ((j : ℝ) + 1) ^ (-(1 / 8 : ℝ)))) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hsum : ∑ x ∈ sqr 0 n \ sqr 0 (n - R), siteInfl (betaR R) (fun _ => 0) (sqr 0 n) x ≤ 24 * n * K * (8 / 7 * (R : ℝ) ^ (7 / 8 : ℝ)) := by
    have hdisj : (Finset.range R : Set ℕ).PairwiseDisjoint fun j => sphere (n - j) := by
      intro i hi j hj hij
      refine Finset.disjoint_left.2 fun x hx hy => hij ?_
      have h1 := mem_sphere.1 hx
      have h2 := mem_sphere.1 hy
      have h3 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have h4 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun x hx _ => ?_).trans ?_
    · obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.1 hx
      have := mem_sphere.1 hxj
      exact hterm x (mem_sqr_iff.2 (by omega))
    · rw [Finset.sum_biUnion hdisj]
      refine (Finset.sum_le_sum hsph).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_rpow_le R) (by positivity)
  have hpow : (R : ℝ) ^ (-(15 / 8 : ℝ)) * (R : ℝ) ^ (7 / 8 : ℝ) = 1 / R := by
    rw [← Real.rpow_add hR0, one_div, ← Real.rpow_neg_one]; norm_num
  calc _ ≤ (R : ℝ) ^ (-(15 / 8 : ℝ)) * (24 * n * K * (8 / 7 * (R : ℝ) ^ (7 / 8 : ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 24 * 8 / 7 * n * K * ((R : ℝ) ^ (-(15 / 8 : ℝ)) * (R : ℝ) ^ (7 / 8 : ℝ)) := by ring
    _ = 192 / 7 * (K * (n / R)) := by rw [hpow]; ring
    _ ≤ 28 * (K * (n / R)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

end IsingParticleCounting
