-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import Mathlib
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.External.Airy.Basic
public import IsingParticleCounting.External.Airy.Properties
public import IsingParticleCounting.External.Airy.Positivity
public import IsingParticleCounting.Proofs.RiccatiPicone

@[expose] public section

/-!
# The zeros of the Airy function

The zeros of `s ↦ Ai(-s)` on `(0, ∞)` are enumerated in increasing order. They are simple, there
are infinitely many of them, and they tend to infinity.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology IsingParticleCounting.Proofs

/-- `Ai` and its derivative have no common zero. -/
theorem airyAi'_ne_zero_of_airyAi_eq_zero {x : ℝ} (hx : airyAi x = 0) : airyAi' x ≠ 0 := by
  intro hx'
  have hW := airyFG_wronskian x
  unfold airyAi at hx
  unfold airyAi' at hx'
  have h : airyC1 * (airyF x * airyG' x - airyF' x * airyG x) = 0 := by
    linear_combination airyG' x * hx - airyG x * hx'
  rw [hW, mul_one] at h
  exact airyC1_pos.ne' h

/-- The derivative of `s ↦ Ai(-s)`. -/
theorem hasDerivAt_airyAi_neg (s : ℝ) : HasDerivAt (fun s => airyAi (-s)) (-airyAi' (-s)) s := by
  exact ((hasDerivAt_airyAi (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)

/-- The derivative of `s ↦ -Ai'(-s)`. -/
theorem hasDerivAt_airyAi'_neg (s : ℝ) :
    HasDerivAt (fun s => -airyAi' (-s)) (-s * airyAi (-s)) s := by
  have h := ((hasDerivAt_airyAi' (-s)).scomp s (hasDerivAt_neg s)).neg
  refine h.congr_deriv ?_
  simp

/-- `s ↦ Ai(-s)` has a zero in every interval `[M, M + π]` with `2 ≤ M`. -/
theorem exists_airyAi_neg_zero_mem {M : ℝ} (hM : 2 ≤ M) :
    ∃ s ∈ Icc M (M + Real.pi), airyAi (-s) = 0 := by
  by_contra hcon
  push Not at hcon
  have hAB : M ≤ M + Real.pi := by linarith [Real.pi_pos]
  have hsd : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (x - M)) (Real.cos (x - M)) x := fun x => by
    exact (Real.hasDerivAt_sin (x - M)).comp_sub_const x M
  have hsL : LipschitzWith 1 (fun x : ℝ => Real.sin (x - M)) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x => (hsd x).differentiableAt) fun x => ?_
    rw [(hsd x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact_mod_cast Real.abs_cos_le_one _
  have h := riccati_picone (W := fun x => x) (z := fun s => airyAi (-s))
    (p := fun s => -airyAi' (-s)) (z' := fun s => -airyAi' (-s))
    (p' := fun s => -s * airyAi (-s)) hAB (hsL.lipschitzOnWith (s := Icc M (M + Real.pi)))
    (fun x _ => hasDerivAt_airyAi_neg x) (fun x _ => hasDerivAt_airyAi'_neg x)
    (continuous_airyAi'.comp continuous_neg).neg.continuousOn
    (continuous_neg.mul (continuous_airyAi.comp continuous_neg)).continuousOn
    continuousOn_id (fun x _ => le_of_eq (by ring)) (fun x hx h0 => absurd h0 (hcon x hx))
  simp only [(hsd _).deriv, sub_self, Real.sin_zero, add_sub_cancel_left, Real.sin_pi,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at h
  have h1 : ∫ x in M..(M + Real.pi), Real.cos (x - M) ^ 2 = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.cos x ^ 2)]
    simp [integral_cos_sq]
  have h2 : ∫ x in M..(M + Real.pi), Real.sin (x - M) ^ 2 = Real.pi / 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => Real.sin x ^ 2)]
    simp [integral_sin_sq]
  have h3 : ∫ x in M..(M + Real.pi), 2 * Real.sin (x - M) ^ 2 ≤
      ∫ x in M..(M + Real.pi), x * Real.sin (x - M) ^ 2 := by
    refine intervalIntegral.integral_mono_on hAB (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    have := hx.1
    gcongr
    linarith
  rw [intervalIntegral.integral_const_mul, h2] at h3
  rw [h1] at h
  linarith [Real.pi_pos]

/-- There is a zero of `s ↦ Ai(-s)` beyond every bound. -/
theorem exists_airyAi_neg_zero_gt (a : ℝ) : ∃ s, a < s ∧ airyAi (-s) = 0 := by
  obtain ⟨s, hs, h0⟩ := exists_airyAi_neg_zero_mem (M := max a 2 + 1)
    (by linarith [le_max_right a 2])
  exact ⟨s, by linarith [le_max_left a 2, hs.1], h0⟩

/-- The zeros of `s ↦ Ai(-s)` are isolated. -/
theorem eventually_airyAi_neg_ne_zero (a : ℝ) : ∀ᶠ s in 𝓝[≠] a, airyAi (-s) ≠ 0 := by
  by_cases h0 : airyAi (-a) = 0
  · exact (hasDerivAt_airyAi_neg a).eventually_ne (c := 0)
      (neg_ne_zero.mpr (airyAi'_ne_zero_of_airyAi_eq_zero h0))
  · exact ((hasDerivAt_airyAi_neg a).continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

/-- The next zero after `a` is attained. -/
theorem sInf_airyAi_zeros_mem (a : ℝ) :
    sInf {s : ℝ | a < s ∧ airyAi (-s) = 0} ∈ {s : ℝ | a < s ∧ airyAi (-s) = 0} := by
  obtain ⟨b, hab, hb⟩ : ∃ b, a < b ∧ ∀ s ∈ Ioo a b, airyAi (-s) ≠ 0 := by
    have h := (eventually_airyAi_neg_ne_zero a).filter_mono
      (nhdsWithin_mono a (fun x (hx : x ∈ Ioi a) => ne_of_gt hx))
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
    exact ⟨b, hb, fun s hs => hb' hs⟩
  have hset : {s : ℝ | a < s ∧ airyAi (-s) = 0} = Ici b ∩ {s : ℝ | airyAi (-s) = 0} := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hlt
      exact hb s ⟨h1, not_le.mp hlt⟩ h2
    · rintro ⟨h1, h2⟩
      exact ⟨hab.trans_le h1, h2⟩
  have hcl : IsClosed {s : ℝ | a < s ∧ airyAi (-s) = 0} := by
    rw [hset]
    exact isClosed_Ici.inter (isClosed_eq (continuous_airyAi.comp continuous_neg) continuous_const)
  exact hcl.csInf_mem (exists_airyAi_neg_zero_gt a) ⟨a, fun s hs => hs.1.le⟩

theorem airyZero_zero : airyZero 0 = 0 := rfl

theorem airyZero_succ (j : ℕ) :
    airyZero (j + 1) = sInf {s : ℝ | airyZero j < s ∧ airyAi (-s) = 0} := rfl

theorem airyZero_lt_succ (j : ℕ) : airyZero j < airyZero (j + 1) :=
  (sInf_airyAi_zeros_mem (airyZero j)).1

/-- The enumeration of the zeros is strictly increasing. -/
theorem airyZero_strictMono : StrictMono airyZero := strictMono_nat_of_lt_succ airyZero_lt_succ

/-- `Ai(-airyZero j) = 0` for `1 ≤ j`. -/
theorem airyAi_neg_airyZero {j : ℕ} (hj : 1 ≤ j) : airyAi (-airyZero j) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (sInf_airyAi_zeros_mem (airyZero i)).2

theorem airyZero_nonneg (j : ℕ) : 0 ≤ airyZero j :=
  airyZero_strictMono.monotone (Nat.zero_le j)

theorem airyZero_pos {j : ℕ} (hj : 1 ≤ j) : 0 < airyZero j :=
  airyZero_strictMono (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)

/-- The first zero agrees with `airyFirstZero`. -/
theorem airyZero_one : airyZero 1 = airyFirstZero := rfl

/-- There is no zero strictly between consecutive zeros. -/
theorem airyAi_neg_ne_zero_of_mem_Ioo {j : ℕ} {s : ℝ}
    (hs : s ∈ Ioo (airyZero j) (airyZero (j + 1))) : airyAi (-s) ≠ 0 := fun h0 =>
  absurd (csInf_le (s := {s : ℝ | airyZero j < s ∧ airyAi (-s) = 0})
    ⟨airyZero j, fun _ hr => hr.1.le⟩ ⟨hs.1, h0⟩) (not_le.mpr hs.2)

/-- The zeros tend to infinity. -/
theorem tendsto_airyZero_atTop : Tendsto airyZero atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone airyZero_strictMono.monotone fun b => ?_
  by_contra hcon
  push Not at hcon
  have hbdd : BddAbove (range airyZero) := ⟨b, by rintro _ ⟨n, rfl⟩; exact (hcon n).le⟩
  have hlim := tendsto_atTop_ciSup airyZero_strictMono.monotone hbdd
  have hlt : ∀ n, airyZero n < ⨆ i, airyZero i := fun n =>
    (airyZero_lt_succ n).trans_le (le_ciSup hbdd (n + 1))
  have hlim' : Tendsto airyZero atTop (𝓝[≠] (⨆ i, airyZero i)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hlt n).ne⟩
  obtain ⟨n, hn, hn1⟩ := ((hlim'.eventually (eventually_airyAi_neg_ne_zero _)).and
    (eventually_ge_atTop 1)).exists
  exact hn (airyAi_neg_airyZero hn1)

/-- Every positive number lies in one of the intervals between consecutive zeros. -/
theorem exists_mem_Ioc_airyZero {s : ℝ} (hs : 0 < s) :
    ∃ j, s ∈ Ioc (airyZero j) (airyZero (j + 1)) := by
  classical
  have hex : ∃ n, s ≤ airyZero n := (tendsto_airyZero_atTop.eventually_ge_atTop s).exists
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, airyZero_zero] at this
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  refine ⟨j, not_le.mp (Nat.find_min hex (by omega)), ?_⟩
  have := Nat.find_spec hex
  rwa [hj] at this

/-- The zeros of `s ↦ Ai(-s)` are exactly the numbers `airyZero j` with `1 ≤ j`. -/
theorem airyAi_neg_eq_zero_iff (s : ℝ) :
    airyAi (-s) = 0 ↔ ∃ j, 1 ≤ j ∧ s = airyZero j := by
  constructor
  · intro h0
    have hs : 0 < s := by
      by_contra hs
      exact (airyAi_pos_of_nonneg (x := -s) (by linarith)).ne' h0
    obtain ⟨j, hj⟩ := exists_mem_Ioc_airyZero hs
    refine ⟨j + 1, by omega, ?_⟩
    rcases hj.2.lt_or_eq with hlt | heq
    · exact absurd h0 (airyAi_neg_ne_zero_of_mem_Ioo ⟨hj.1, hlt⟩)
    · exact heq
  · rintro ⟨j, hj, rfl⟩
    exact airyAi_neg_airyZero hj

/-- `Ai` has constant sign between consecutive zeros. -/
theorem airyAi_constant_sign (j : ℕ) :
    (∀ s ∈ Ioo (airyZero j) (airyZero (j + 1)), 0 < airyAi (-s)) ∨
      (∀ s ∈ Ioo (airyZero j) (airyZero (j + 1)), airyAi (-s) < 0) := by
  have hc : ContinuousOn (fun s => airyAi (-s)) (Ioo (airyZero j) (airyZero (j + 1))) :=
    (continuous_airyAi.comp continuous_neg).continuousOn
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨s, hs, hs0⟩, ⟨t, ht, ht0⟩⟩ := hcon
  obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value hs ht hc ⟨hs0, ht0⟩
  exact airyAi_neg_ne_zero_of_mem_Ioo hr hr0

end IsingParticleCounting
