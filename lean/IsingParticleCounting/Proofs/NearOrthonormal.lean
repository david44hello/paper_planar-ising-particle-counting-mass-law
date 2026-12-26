-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.EnergyCutoff
public import IsingParticleCounting.Proofs.TraceSub

@[expose] public section

/-!
# Nearly orthonormal families and the localized trace

Bessel's inequality for a family with a Gram matrix close to the identity, and the consequence for representatives of an orthonormal family
of vectors of low energy that depend nearly on the spins of one interval: their number is at most the limit of the localized trace.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

section Bessel
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {ι : Type*} [Fintype ι]

open Classical in
/-- Bessel's inequality for a nearly orthonormal family. -/
theorem sum_inner_sq_le_of_near {φ : ι → X} {γ : ℝ} (hφ : ∀ i j, ‖⟪φ i, φ j⟫_ℂ - if i = j then 1 else 0‖ ≤ γ) (x : X) :
    ∑ i, ‖⟪φ i, x⟫_ℂ‖ ^ 2 ≤ (1 + Fintype.card ι * γ) * ‖x‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hγ : 0 ≤ γ := (norm_nonneg _).trans (hφ i₀ i₀)
  set c : ι → ℂ := fun i => ⟪φ i, x⟫_ℂ with hc
  set S := ∑ i, ‖c i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set y := ∑ i, c i • φ i with hy
  have h1 : ⟪y, x⟫_ℂ = (S : ℂ) := by
    rw [hy, sum_inner, hS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h2 : S ≤ ‖y‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) y x
    rwa [h1, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have h3 : ‖y‖ ^ 2 ≤ (1 + Fintype.card ι * γ) * S := by
    have e1 : ((‖y‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, (starRingEnd ℂ (c i) * c j) * ⟪φ i, φ j⟫_ℂ := by
      have : ((‖y‖ ^ 2 : ℝ) : ℂ) = ⟪y, y⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [this, hy, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_right, mul_assoc]
    have e2 : ((‖y‖ ^ 2 : ℝ) : ℂ) - (S : ℂ) = ∑ i, ∑ j, (starRingEnd ℂ (c i) * c j) * (⟪φ i, φ j⟫_ℂ - if i = j then 1 else 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← e1]
      congr 1
      rw [hS, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    have e3 : ‖y‖ ^ 2 - S ≤ ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * γ := by
      have h4 : ‖y‖ ^ 2 - S ≤ ‖((‖y‖ ^ 2 : ℝ) : ℂ) - (S : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real]; exact le_abs_self _
      refine h4.trans ?_
      rw [e2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hφ i j) (by positivity)
    have e4 : ∑ i, ∑ j, ‖c i‖ * ‖c j‖ * γ = γ * (∑ i, ‖c i‖) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e5 : (∑ i, ‖c i‖) ^ 2 ≤ Fintype.card ι * S := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun i => ‖c i‖)
      simpa using this
    have e6 := mul_le_mul_of_nonneg_left e5 hγ
    rw [e4] at e3
    nlinarith
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : S ^ 2 ≤ (1 + Fintype.card ι * γ) * S * ‖x‖ ^ 2 := by
      calc S ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS0 h2 2
        _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    have h5 : S * S ≤ S * ((1 + Fintype.card ι * γ) * ‖x‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h5 h0

variable [CompleteSpace X] {κ : Type*} [Fintype κ]

open Classical in
/-- The parts in the range of `E` of a nearly orthonormal family in the range of a symmetric projection `P`. -/
theorem IsFrame.sum_norm_sq_le_of_near {E : X →L[ℂ] X} {e : κ → X} (hE : IsFrame E e) {P : X →L[ℂ] X} (hP : ∀ f g, ⟪P f, g⟫_ℂ = ⟪f, P g⟫_ℂ)
    {φ : ι → X} (hφP : ∀ i, P (φ i) = φ i) {γ : ℝ} (hφ : ∀ i j, ‖⟪φ i, φ j⟫_ℂ - if i = j then 1 else 0‖ ≤ γ) :
    ∑ i, ‖E (φ i)‖ ^ 2 ≤ (1 + Fintype.card ι * γ) * fhs e P := by
  simp only [hE.norm_sq_eq_sum]
  rw [Finset.sum_comm, fhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ∀ i, ‖⟪e k, φ i⟫_ℂ‖ = ‖⟪φ i, P (e k)⟫_ℂ‖ := fun i => by
    rw [← hP, hφP, ← inner_conj_symm, RCLike.norm_conj]
  simp only [h1]
  exact sum_inner_sq_le_of_near hφ (P (e k))

end Bessel

variable {u : ℝ} {T : ScalingTheory u} {𝓕 : Filter ℕ}

open Classical in
/-- The number of orthonormal vectors with energies below `a` that depend on the interval `[0, L)` up to the error `δ` is, up to the factor
`(1 - δ)²`, at most every eventual upper bound of the localized trace. -/
theorem card_mul_le_of_rep (hu : 0 ≤ u) [𝓕.NeBot] (h𝓕 : 𝓕 ≤ atTop) {ι : Type*} [Fintype ι] {ψ : ι → T.H} (hψ : Orthonormal ℂ ψ)
    {w : ι → ∀ R : ℕ, RowSpace u R} (hw : ∀ i, Rep T 𝓕 (w i) (ψ i)) {a : ℝ}
    (hlow : ∀ i, Tendsto (fun R : ℕ => ‖w i R - lowProj u R a (w i R)‖) 𝓕 (𝓝 0)) {L : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hloc : ∀ i, ∀ᶠ R in 𝓕, ‖w i R - rowExp u R (seg R 0 L) (w i R)‖ ≤ δ) {B : ℝ} (hB : ∀ᶠ R : ℕ in atTop, localTrace u R L a ≤ B) :
    Fintype.card ι * (1 - δ) ^ 2 ≤ B := by
  -- the representatives with the energy cutoff
  set φ : ι → ∀ R : ℕ, RowSpace u R := fun i R => lowProj u R a (w i R) with hφ
  have hB0 : 0 ≤ B := by
    obtain ⟨R, hR⟩ := hB.exists
    exact (localTrace_nonneg _ _).trans hR
  have hinner : ∀ i j, Tendsto (fun R : ℕ => ⟪w i R, w j R⟫_ℂ) 𝓕 (𝓝 (if i = j then 1 else 0)) := fun i j => by
    have := (hw i).inner hu h𝓕 (hw j)
    rwa [orthonormal_iff_ite.1 hψ i j] at this
  have hnorm : ∀ i, Tendsto (fun R : ℕ => ‖w i R‖) 𝓕 (𝓝 1) := fun i => by
    have h1 := hinner i i
    simp only [ite_true] at h1
    simp only [norm_eq_sqrt_inner_re]
    have h2 := (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h1)
    simp only [Complex.one_re, Real.sqrt_one] at h2
    exact h2
  have hgram : ∀ i j, Tendsto (fun R : ℕ => ‖⟪φ i R, φ j R⟫_ℂ - if i = j then 1 else 0‖) 𝓕 (𝓝 0) := fun i j => by
    have h1 : ∀ R : ℕ, ⟪φ i R, φ j R⟫_ℂ = ⟪w i R, w j R⟫_ℂ - ⟪w i R - φ i R, w j R⟫_ℂ := fun R => by
      rw [inner_sub_left, sub_sub_cancel, hφ]
      simp only
      rw [← lowProj_symm, lowProj_lowProj le_rfl]
    have h2 : Tendsto (fun R : ℕ => ⟪w i R - φ i R, w j R⟫_ℂ) 𝓕 (𝓝 0) := by
      refine squeeze_zero_norm (fun R => norm_inner_le_norm _ _) ?_
      simpa using (hlow i).mul (hnorm j)
    have h3 := ((hinner i j).sub h2).sub_const (if i = j then (1 : ℂ) else 0)
    simp only [sub_zero, sub_self] at h3
    simp only [h1]
    simpa using h3.norm
  -- for every `κ > 0`
  have key : ∀ κ : ℝ, 0 < κ → δ + 2 * κ ≤ 1 → Fintype.card ι * (1 - (δ + 2 * κ)) ^ 2 ≤ (1 + Fintype.card ι * κ) * B := by
    intro κ hκ hκ1
    have e1 : ∀ᶠ R in 𝓕, ∀ i j, ‖⟪φ i R, φ j R⟫_ℂ - if i = j then 1 else 0‖ ≤ κ :=
      eventually_all.2 fun i => eventually_all.2 fun j => ((hgram i j).eventually_lt_const hκ).mono fun R hR => hR.le
    have e2 : ∀ᶠ R in 𝓕, ∀ i, 1 - κ < ‖w i R‖ := eventually_all.2 fun i => (hnorm i).eventually_const_lt (by linarith)
    have e3 : ∀ᶠ R in 𝓕, ∀ i, ‖w i R - φ i R‖ < κ := eventually_all.2 fun i => (hlow i).eventually_lt_const hκ
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := (e1.and (e2.and (e3.and ((eventually_all.2 hloc).and (hB.filter_mono h𝓕))))).exists
    have hE := isFrame_cells hu R (seg R 0 L)
    have h1 := hE.sum_norm_sq_le_of_near (P := lowProj u R a) (lowProj_symm a) (φ := fun i => φ i R)
      (fun i => lowProj_lowProj le_rfl (w i R)) r1
    have h2 : ∀ i, (1 - (δ + 2 * κ)) ^ 2 ≤ ‖rowExp u R (seg R 0 L) (φ i R)‖ ^ 2 := fun i => by
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      have h3 : w i R = (w i R - rowExp u R (seg R 0 L) (w i R)) + rowExp u R (seg R 0 L) (w i R - φ i R) +
          rowExp u R (seg R 0 L) (φ i R) := by rw [map_sub]; abel
      have h4 := norm_add₃_le (a := w i R - rowExp u R (seg R 0 L) (w i R)) (b := rowExp u R (seg R 0 L) (w i R - φ i R))
        (c := rowExp u R (seg R 0 L) (φ i R))
      rw [← h3] at h4
      have h5 := norm_rowExp_le (seg R 0 L : Set ℤ) (w i R - φ i R)
      linarith [r2 i, r3 i, r4 i]
    calc (Fintype.card ι : ℝ) * (1 - (δ + 2 * κ)) ^ 2 = ∑ _i : ι, (1 - (δ + 2 * κ)) ^ 2 := by simp
      _ ≤ ∑ i, ‖rowExp u R (seg R 0 L) (φ i R)‖ ^ 2 := Finset.sum_le_sum fun i _ => h2 i
      _ ≤ (1 + Fintype.card ι * κ) * localTrace u R L a := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left r5 (by positivity)
  have t1 : Tendsto (fun κ : ℝ => (Fintype.card ι : ℝ) * (1 - (δ + 2 * κ)) ^ 2) (𝓝[>] 0) (𝓝 (Fintype.card ι * (1 - δ) ^ 2)) := by
    have : Continuous fun κ : ℝ => (Fintype.card ι : ℝ) * (1 - (δ + 2 * κ)) ^ 2 := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have t2 : Tendsto (fun κ : ℝ => (1 + Fintype.card ι * κ) * B) (𝓝[>] 0) (𝓝 B) := by
    have : Continuous fun κ : ℝ => (1 + (Fintype.card ι : ℝ) * κ) * B := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  refine le_of_tendsto_of_tendsto t1 t2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 - δ) / 2 by linarith)] with κ hκ
  exact key κ hκ.1 (by linarith [hκ.2])

end IsingParticleCounting
