-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.Counting

@[expose] public section

/-!
# Saturation of the density bound

`s j x` are the scaled shifts of the first particles, in nondecreasing order, along a filter. Upper bounds `limsup s_j ≤ ℓ_j`
for all `j`, and an upper bound for the sum of the `√(b - s_j)₊` by the same sum for the levels `ℓ_j`, force `s_j → ℓ_j`.
-/

namespace IsingParticleCounting

open Finset Filter Topology

/-- Only finitely many levels lie below a given number. -/
theorem levels_support {ℓ : ℕ → ℝ} (htop : Tendsto ℓ atTop atTop) (b : ℝ) :
    ∃ J : ℕ, ∀ j, J ≤ j → b < ℓ j := by
  obtain ⟨J, hJ⟩ := (tendsto_atTop_atTop.mp htop) (b + 1)
  exact ⟨J, fun j hj => by linarith [hJ j hj]⟩

theorem summable_levels {ℓ : ℕ → ℝ} (htop : Tendsto ℓ atTop atTop) (b : ℝ) :
    Summable fun j => Real.sqrt (max (b - ℓ j) 0) := by
  obtain ⟨J, hJ⟩ := levels_support htop b
  refine summable_of_ne_finset_zero (s := range J) fun j hj => ?_
  rw [mem_range, not_lt] at hj
  rw [max_eq_right (by linarith [hJ j hj]), Real.sqrt_zero]

theorem tsum_levels {ℓ : ℕ → ℝ} {b : ℝ} {J : ℕ} (hJ : ∀ j, J ≤ j → b ≤ ℓ j) :
    ∑' j, Real.sqrt (max (b - ℓ j) 0) = ∑ j ∈ range J, Real.sqrt (max (b - ℓ j) 0) := by
  refine tsum_eq_sum fun j hj => ?_
  rw [mem_range, not_lt] at hj
  rw [max_eq_right (by linarith [hJ j hj]), Real.sqrt_zero]

/-- The scalar step: a strict deficit at one index along a subsequence contradicts the density bound. -/
theorem saturation {X : Type*} {l : Filter X} {ℓ : ℕ → ℝ} (htop : Tendsto ℓ atTop atTop) {s : ℕ → X → ℝ}
    (hup : ∀ j, ∀ ε > 0, ∀ᶠ x in l, s j x ≤ ℓ j + ε)
    (hsum : ∀ b, 0 < b → ∀ J : ℕ, ∀ ε > 0, ∀ᶠ x in l,
      ∑ j ∈ range J, Real.sqrt (max (b - s j x) 0) ≤ ∑' j, Real.sqrt (max (b - ℓ j) 0) + ε) (j : ℕ) :
    Tendsto (s j) l (𝓝 (ℓ j)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  suffices hlow : ∀ᶠ x in l, ℓ j - δ < s j x by
    filter_upwards [hlow, hup j (δ / 2) (by positivity)] with x h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  set b := |ℓ j| + 1 with hb
  have hb0 : 0 < b := by positivity
  have hbj : ℓ j < b := by linarith [le_abs_self (ℓ j)]
  obtain ⟨J₀, hJ₀⟩ := levels_support htop b
  set J := max J₀ (j + 1) with hJdef
  have hjJ : j ∈ range J := mem_range.mpr (by omega)
  set gain := Real.sqrt (b - ℓ j + δ) - Real.sqrt (b - ℓ j) with hgain
  have hgain0 : 0 < gain := sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  set η := gain / (2 * (J + 1)) with hη
  have hη0 : 0 < η := by positivity
  -- each term is at least its limiting value up to `η`
  have hterm : ∀ i ∈ range J, ∀ᶠ x in l,
      Real.sqrt (max (b - ℓ i) 0) - η ≤ Real.sqrt (max (b - s i x) 0) := by
    intro i _
    have hcont : Continuous fun e : ℝ => Real.sqrt (max (b - ℓ i - e) 0) := by fun_prop
    have h0 := hcont.tendsto 0
    simp only [sub_zero] at h0
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp (h0.eventually (lt_mem_nhds
      (show Real.sqrt (max (b - ℓ i) 0) - η < Real.sqrt (max (b - ℓ i) 0) by linarith)))
    filter_upwards [hup i (e / 2) (by positivity)] with x hx
    refine (hball (y := e / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)).le.trans ?_
    exact Real.sqrt_le_sqrt (max_le_max (by linarith) le_rfl)
  have hall := (eventually_all_finset (range J)).mpr hterm
  filter_upwards [hall, hsum b hb0 J η hη0] with x hx hs
  by_contra hcon
  push Not at hcon
  have hj1 : Real.sqrt (max (b - ℓ j) 0) + gain ≤ Real.sqrt (max (b - s j x) 0) := by
    rw [max_eq_left (by linarith : (0:ℝ) ≤ b - ℓ j), hgain, add_sub_cancel]
    exact Real.sqrt_le_sqrt (le_max_of_le_left (by linarith))
  have hsplit : ∑ i ∈ range J, Real.sqrt (max (b - ℓ i) 0) + gain - J * η ≤
      ∑ i ∈ range J, Real.sqrt (max (b - s i x) 0) := by
    rw [← add_sum_erase _ _ hjJ, ← add_sum_erase _ (fun i => Real.sqrt (max (b - s i x) 0)) hjJ]
    have h1 : ∑ i ∈ (range J).erase j, (Real.sqrt (max (b - ℓ i) 0) - η) ≤
        ∑ i ∈ (range J).erase j, Real.sqrt (max (b - s i x) 0) :=
      sum_le_sum fun i hi => hx i (mem_of_mem_erase hi)
    rw [sum_sub_distrib, sum_const, card_erase_of_mem hjJ, card_range, nsmul_eq_mul] at h1
    have h2 : ((J - 1 : ℕ) : ℝ) * η ≤ J * η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le J 1) hη0.le
    linarith
  rw [tsum_levels (J := J) fun i hi => (hJ₀ i (by omega)).le] at hs
  have hfin : (J + 1) * η = gain / 2 := by
    rw [hη]
    field_simp
  linarith

end IsingParticleCounting
