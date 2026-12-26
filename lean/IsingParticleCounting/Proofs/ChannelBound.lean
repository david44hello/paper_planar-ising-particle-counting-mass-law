-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.RiccatiPicone

@[expose] public section

/-!
# One-dimensional channels with an inverse-square loss at the ends

For a Lipschitz function `h` that vanishes at `ℓ` and `L - ℓ` and at about `ω L / π` further
points, the energy `∫ h'²` is at least `∫ (ω² + (1/s + 1/(L-s))² / 4) h²`. The number of points
exceeds `ω L / π` by a constant that does not depend on `L`. For `ω = 0` this is Hardy's
inequality.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

theorem hasDerivAt_inv_const_sub {L s : ℝ} (h : L - s ≠ 0) :
    HasDerivAt (fun s => (L - s)⁻¹) (((L - s) ^ 2)⁻¹) s := by
  have h1 : HasDerivAt (fun s => L - s) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub L
  refine (h1.inv h).congr_deriv ?_
  rw [neg_neg, one_div]

/-- **Hardy's inequality** on `[ℓ, L - ℓ]` with the weight of both end points `0` and `L`. -/
theorem hardy_channel {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L) {h : ℝ → ℝ} {K : NNReal}
    (hh : LipschitzWith K h) (h1 : h ℓ = 0) (h2 : h (L - ℓ) = 0) :
    ∫ s in ℓ..(L - ℓ), 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2 * h s ^ 2 ≤
      ∫ s in ℓ..(L - ℓ), deriv h s ^ 2 := by
  have hs : ∀ s ∈ Icc ℓ (L - ℓ), s ≠ 0 ∧ L - s ≠ 0 := fun s hs =>
    ⟨(hℓ.trans_le hs.1).ne', by linarith [hs.2]⟩
  have hc1 : ContinuousOn (fun s : ℝ => s⁻¹) (Icc ℓ (L - ℓ)) :=
    continuousOn_id.inv₀ fun s hs' => (hs s hs').1
  have hc2 : ContinuousOn (fun s : ℝ => (L - s)⁻¹) (Icc ℓ (L - ℓ)) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun s hs' => (hs s hs').2
  have hP := riccati_picone (A := ℓ) (B := L - ℓ) (W := fun s => 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2)
    (z := fun _ => 1) (z' := fun _ => 0) (p := fun s => 1 / 2 * (s⁻¹ - (L - s)⁻¹))
    (p' := fun s => 1 / 2 * (-(s ^ 2)⁻¹ - ((L - s) ^ 2)⁻¹)) (by linarith)
    (hh.lipschitzOnWith (s := Icc ℓ (L - ℓ))) (fun s _ => hasDerivAt_const s 1)
    (fun s hs' => ((hasDerivAt_inv (hs s hs').1).sub
      (hasDerivAt_inv_const_sub (hs s hs').2)).const_mul _)
    continuousOn_const
    (by simp only [← inv_pow]; exact continuousOn_const.mul ((hc1.pow 2).neg.sub (hc2.pow 2)))
    (continuousOn_const.mul ((hc1.add hc2).pow 2))
    (fun s _ => le_of_eq (by simp only [← inv_pow]; ring)) (fun s _ h0 => absurd h0 one_ne_zero)
  simpa [h1, h2] using hP

/-- The phase function for a channel with frequency `ω`. -/
noncomputable def channelPhase (ω L s : ℝ) : ℝ :=
  ω * s + 1 / (2 * ω) * ((L - s)⁻¹ - s⁻¹)

theorem hasDerivAt_channelPhase {ω L s : ℝ} (h1 : s ≠ 0) (h2 : L - s ≠ 0) :
    HasDerivAt (channelPhase ω L) (ω + 1 / (2 * ω) * (((L - s) ^ 2)⁻¹ + (s ^ 2)⁻¹)) s := by
  have h := ((hasDerivAt_id' s).const_mul ω).add
    (((hasDerivAt_inv_const_sub h2).sub (hasDerivAt_inv h1)).const_mul (1 / (2 * ω)))
  refine h.congr_deriv ?_
  ring

/-- The energy inequality for a function that vanishes where the cosine of the phase vanishes. -/
theorem phase_channel {ω ℓ L : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L) {h : ℝ → ℝ}
    {K : NNReal} (hh : LipschitzWith K h) (h1 : h ℓ = 0) (h2 : h (L - ℓ) = 0)
    (hn : ∀ s ∈ Icc ℓ (L - ℓ), Real.cos (channelPhase ω L s) = 0 → h s = 0) :
    ∫ s in ℓ..(L - ℓ), (ω ^ 2 + 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2) * h s ^ 2 ≤
      ∫ s in ℓ..(L - ℓ), deriv h s ^ 2 := by
  have hs : ∀ s ∈ Icc ℓ (L - ℓ), s ≠ 0 ∧ L - s ≠ 0 := fun s hs =>
    ⟨(hℓ.trans_le hs.1).ne', by linarith [hs.2]⟩
  have hc1 : ContinuousOn (fun s : ℝ => s⁻¹) (Icc ℓ (L - ℓ)) :=
    continuousOn_id.inv₀ fun s hs' => (hs s hs').1
  have hc2 : ContinuousOn (fun s : ℝ => (L - s)⁻¹) (Icc ℓ (L - ℓ)) :=
    (continuousOn_const.sub continuousOn_id).inv₀ fun s hs' => (hs s hs').2
  set θ' : ℝ → ℝ := fun s => ω + 1 / (2 * ω) * (((L - s) ^ 2)⁻¹ + (s ^ 2)⁻¹) with hθ'
  have hθ : ∀ s ∈ Icc ℓ (L - ℓ), HasDerivAt (channelPhase ω L) (θ' s) s := fun s hs' =>
    hasDerivAt_channelPhase (hs s hs').1 (hs s hs').2
  have hθc : ContinuousOn (channelPhase ω L) (Icc ℓ (L - ℓ)) := fun s hs' =>
    (hθ s hs').continuousAt.continuousWithinAt
  have hθ'c : ContinuousOn θ' (Icc ℓ (L - ℓ)) := by
    simp only [hθ', ← inv_pow]
    exact continuousOn_const.add (continuousOn_const.mul ((hc2.pow 2).add (hc1.pow 2)))
  have hθ'pos : ∀ s, 0 < θ' s := fun s => by simp only [hθ']; positivity
  have hP := riccati_picone (A := ℓ) (B := L - ℓ)
    (W := fun s => ω ^ 2 + 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2)
    (z := fun s => Real.cos (channelPhase ω L s))
    (z' := fun s => -Real.sin (channelPhase ω L s) * θ' s)
    (p := fun s => -ω * Real.sin (channelPhase ω L s))
    (p' := fun s => -ω * (Real.cos (channelPhase ω L s) * θ' s)) (by linarith)
    (hh.lipschitzOnWith (s := Icc ℓ (L - ℓ))) (fun s hs' => (hθ s hs').cos)
    (fun s hs' => (hθ s hs').sin.const_mul _)
    ((Real.continuous_sin.comp_continuousOn hθc).neg.mul hθ'c)
    (continuousOn_const.mul ((Real.continuous_cos.comp_continuousOn hθc).mul hθ'c))
    (continuousOn_const.add (continuousOn_const.mul ((hc1.add hc2).pow 2)))
    (fun s _ => by
      set S := Real.sin (channelPhase ω L s)
      set T := Real.cos (channelPhase ω L s)
      have hST : S ^ 2 + T ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have h3 : ω * θ' s = ω ^ 2 + 1 / 2 * ((L - s)⁻¹ ^ 2 + s⁻¹ ^ 2) := by
        simp only [hθ', ← inv_pow]
        field_simp
      have h4 : -ω * (T * θ' s) * T - -ω * S * (-S * θ' s) + (-ω * S) ^ 2 =
          -(ω * θ' s) * (S ^ 2 + T ^ 2) + ω ^ 2 * S ^ 2 := by ring
      have h5 : 0 ≤ T ^ 2 := sq_nonneg _
      have h6 : T ^ 2 ≤ 1 := by nlinarith [sq_nonneg S]
      have h7 : 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2 ≤ 1 / 2 * ((L - s)⁻¹ ^ 2 + s⁻¹ ^ 2) := by
        nlinarith [sq_nonneg (s⁻¹ - (L - s)⁻¹)]
      have h8 : 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2 * T ^ 2 ≤ 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2 :=
        mul_le_of_le_one_right (by positivity) h6
      rw [h4, hST, h3]
      have h9 : ω ^ 2 * S ^ 2 = ω ^ 2 - ω ^ 2 * T ^ 2 := by
        rw [← mul_one_sub, ← hST]; ring
      rw [h9]
      linarith)
    (fun s hs' h0 => by
      refine ⟨hn s hs' h0, mul_ne_zero (neg_ne_zero.mpr ?_) (hθ'pos s).ne'⟩
      intro h3
      have := Real.sin_sq_add_cos_sq (channelPhase ω L s)
      rw [h3, h0] at this
      norm_num at this)
  simpa [h1, h2] using hP

/-- The points of `[ℓ, L - ℓ]` where the cosine of the phase vanishes lie in a finite set with at
most `ω L / π + 2 / (π ω ℓ) + 1` elements. -/
theorem exists_phase_nodes {ω ℓ L : ℝ} (hω : 0 < ω) (hℓ : 0 < ℓ) (hL : 2 * ℓ ≤ L) :
    ∃ N : Finset ℝ, (N.card : ℝ) ≤ ω * L / Real.pi + (1 / (ω * ℓ * Real.pi) + 1) ∧
      ∀ s ∈ Icc ℓ (L - ℓ), Real.cos (channelPhase ω L s) = 0 → s ∈ N := by
  classical
  have hs : ∀ s ∈ Icc ℓ (L - ℓ), s ≠ 0 ∧ L - s ≠ 0 := fun s hs =>
    ⟨(hℓ.trans_le hs.1).ne', by linarith [hs.2]⟩
  have hπ := Real.pi_pos
  have hmono : StrictMonoOn (channelPhase ω L) (Icc ℓ (L - ℓ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs' =>
      (hasDerivAt_channelPhase (hs s hs').1 (hs s hs').2).continuousAt.continuousWithinAt)
      fun s hs' => ?_
    have hs' := interior_subset hs'
    rw [(hasDerivAt_channelPhase (hs s hs').1 (hs s hs').2).deriv]
    positivity
  set a := channelPhase ω L ℓ with ha
  set b := channelPhase ω L (L - ℓ) with hb
  have hle : ℓ ≤ L - ℓ := by linarith
  have hab : a ≤ b := hmono.monotoneOn (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  -- the integers `k` with `(2 k + 1) π / 2` in `[a, b]`
  let I : Finset ℤ := Finset.Icc ⌈a / Real.pi - 1 / 2⌉ ⌊b / Real.pi - 1 / 2⌋
  let inv : ℤ → ℝ := fun k =>
    if hk : ∃ s ∈ Icc ℓ (L - ℓ), channelPhase ω L s = (2 * k + 1) * Real.pi / 2 then hk.choose
      else 0
  refine ⟨I.image inv, ?_, fun s hs' h0 => ?_⟩
  · have h1 : ((I.image inv).card : ℝ) ≤ I.card := by exact_mod_cast Finset.card_image_le
    refine h1.trans ?_
    have h2 : (I.card : ℝ) ≤ (b - a) / Real.pi + 1 := by
      have h3 : ((⌊b / Real.pi - 1 / 2⌋ + 1 - ⌈a / Real.pi - 1 / 2⌉ : ℤ) : ℝ) ≤
          (b - a) / Real.pi + 1 := by
        have h4 := Int.floor_le (b / Real.pi - 1 / 2)
        have h5 := Int.le_ceil (a / Real.pi - 1 / 2)
        push_cast
        rw [sub_div]
        linarith
      have h6 : 0 ≤ (b - a) / Real.pi + 1 := by
        have : 0 ≤ b - a := by linarith
        positivity
      rw [Int.card_Icc]
      rcases le_total 0 (⌊b / Real.pi - 1 / 2⌋ + 1 - ⌈a / Real.pi - 1 / 2⌉) with h7 | h7
      · have h8 : ((⌊b / Real.pi - 1 / 2⌋ + 1 - ⌈a / Real.pi - 1 / 2⌉).toNat : ℝ) =
            ((⌊b / Real.pi - 1 / 2⌋ + 1 - ⌈a / Real.pi - 1 / 2⌉ : ℤ) : ℝ) := by
          exact_mod_cast congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg h7)
        rw [h8]
        exact h3
      · rw [Int.toNat_of_nonpos h7]
        simpa using h6
    refine h2.trans ?_
    have h9 : b - a ≤ ω * L + 1 / (ω * ℓ) := by
      have h10 : b - a = ω * (L - 2 * ℓ) + 1 / (2 * ω) * (2 * (ℓ⁻¹ - (L - ℓ)⁻¹)) := by
        simp only [ha, hb, channelPhase, sub_sub_cancel]
        ring
      have h11 : 0 ≤ (L - ℓ)⁻¹ := inv_nonneg.mpr (by linarith)
      have h12 : 1 / (2 * ω) * (2 * (ℓ⁻¹ - (L - ℓ)⁻¹)) ≤ 1 / (2 * ω) * (2 * ℓ⁻¹) := by
        gcongr
        linarith
      have h13 : 1 / (2 * ω) * (2 * ℓ⁻¹) = 1 / (ω * ℓ) := by field_simp
      nlinarith [mul_pos hω hℓ]
    have h14 : (b - a) / Real.pi ≤ (ω * L + 1 / (ω * ℓ)) / Real.pi := by gcongr
    rw [add_div, div_div] at h14
    linarith
  · obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h0
    have hex : ∃ s ∈ Icc ℓ (L - ℓ), channelPhase ω L s = (2 * k + 1) * Real.pi / 2 := ⟨s, hs', hk⟩
    refine Finset.mem_image.mpr ⟨k, ?_, ?_⟩
    · have h1 : a ≤ channelPhase ω L s :=
        hmono.monotoneOn (left_mem_Icc.mpr hle) hs' hs'.1
      have h2 : channelPhase ω L s ≤ b :=
        hmono.monotoneOn hs' (right_mem_Icc.mpr hle) hs'.2
      rw [hk] at h1 h2
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor
      · rw [sub_le_iff_le_add, div_le_iff₀ hπ]
        linarith
      · rw [le_sub_iff_add_le, le_div_iff₀ hπ]
        linarith
    · simp only [inv, dite_eq_left hex]
      exact hmono.injOn hex.choose_spec.1 hs' (hex.choose_spec.2.trans hk.symm)

/-- **Channel bound.** For a frequency `ω ≥ 0` and `ℓ > 0` there is a constant `C` such that for
all `L ≥ 2 ℓ` the vanishing of a Lipschitz function at `ℓ`, `L - ℓ` and at most `ω L / π + C`
further points implies the energy inequality with the additional weight
`(1/s + 1/(L-s))² / 4`. -/
theorem channel_bound {ω ℓ : ℝ} (hω : 0 ≤ ω) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 2 * ℓ ≤ L → ∃ N : Finset ℝ, (N.card : ℝ) ≤ ω * L / Real.pi + C ∧
      ∀ (h : ℝ → ℝ) (K : NNReal), LipschitzWith K h → h ℓ = 0 → h (L - ℓ) = 0 →
        (∀ s ∈ N, h s = 0) →
        ∫ s in ℓ..(L - ℓ), (ω ^ 2 + 1 / 4 * (s⁻¹ + (L - s)⁻¹) ^ 2) * h s ^ 2 ≤
          ∫ s in ℓ..(L - ℓ), deriv h s ^ 2 := by
  rcases hω.eq_or_lt with rfl | hω
  · refine ⟨0, le_rfl, fun L hL => ⟨∅, by simp, fun h K hh h1 h2 _ => ?_⟩⟩
    simpa using hardy_channel hℓ hL hh h1 h2
  · refine ⟨1 / (ω * ℓ * Real.pi) + 1, by have := Real.pi_pos; positivity, fun L hL => ?_⟩
    obtain ⟨N, hN, hN'⟩ := exists_phase_nodes hω hℓ hL
    exact ⟨N, hN, fun h K hh h1 h2 h3 =>
      phase_channel hω hℓ hL hh h1 h2 fun s hs h0 => h3 s (hN' s hs h0)⟩

end IsingParticleCounting
