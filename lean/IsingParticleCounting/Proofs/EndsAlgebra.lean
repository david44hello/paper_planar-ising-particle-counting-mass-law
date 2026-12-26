-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Two separated ends: finite sums

A finite probability space of triples `(a, f, z)`: the left end, the middle, and the right end of an interval. `P` is the joint law of two
copies of the triple, the rows at two times. If the middle separates the ends up to a small error, for one row and for the pair, then the
quadratic form of `P` is small on the functions whose conditional means given `(a, f)` and given `(f, z)` vanish: a factor close to one for
the pair is lost at each end, so the form is of the second order in the correlation of the two rows.
-/

namespace IsingParticleCounting

open scoped ComplexConjugate

variable {α φ ζ : Type*} [Fintype α] [Fintype φ] [Fintype ζ]

/-- The laws of a triple and of a pair of triples, with their marginals. The two copies are independent up to the relative error `η`, and
for middles that are not bad the ends are independent given the middle up to the relative error `ε`. -/
structure TwoEnds (p : α × φ × ζ → ℝ) (pA : α → φ → ℝ) (pB : φ → ζ → ℝ) (pF : φ → ℝ) (P : α × φ × ζ → α × φ × ζ → ℝ)
    (PA : α → φ → α → φ → ℝ) (PB : φ → ζ → φ → ζ → ℝ) (PF : φ → φ → ℝ) (bad : φ → φ → Prop) (η ε : ℝ) : Prop where
  p_pos : ∀ ω, 0 < p ω
  pA_pos : ∀ a f, 0 < pA a f
  pB_pos : ∀ f z, 0 < pB f z
  pF_pos : ∀ f, 0 < pF f
  sumA : ∀ a f, ∑ z, p (a, f, z) = pA a f
  sumB : ∀ f z, ∑ a, p (a, f, z) = pB f z
  sumF : ∀ f, ∑ a, pA a f = pF f
  sum1 : ∑ f, pF f = 1
  near : ∀ ω ω', |P ω ω' - p ω * p ω'| ≤ η * (p ω * p ω')
  nearA : ∀ a f a' f', |PA a f a' f' - pA a f * pA a' f'| ≤ η * (pA a f * pA a' f')
  nearB : ∀ f z f' z', |PB f z f' z' - pB f z * pB f' z'| ≤ η * (pB f z * pB f' z')
  nearF : ∀ f f', |PF f f' - pF f * pF f'| ≤ η * (pF f * pF f')
  dec : ∀ f f', ¬ bad f f' → ∀ a z, |p (a, f, z) * pF f - pA a f * pB f z| ≤ ε * (pA a f * pB f z)
  dec' : ∀ f f', ¬ bad f f' → ∀ a z, |p (a, f', z) * pF f' - pA a f' * pB f' z| ≤ ε * (pA a f' * pB f' z)
  decP : ∀ f f', ¬ bad f f' → ∀ a z a' z', |P (a, f, z) (a', f', z') * PF f f' - PA a f a' f' * PB f z f' z'| ≤
    ε * (PA a f a' f' * PB f z f' z')

/-! ### Real numbers -/

theorem ratio_expansion {η ε gA gB gF x s s' : ℝ} (hη : η ≤ 1 / 4) (hε : ε ≤ 1 / 8) (hA : |gA - 1| ≤ η) (hB : |gB - 1| ≤ η)
    (hF : |gF - 1| ≤ η) (hx : |x - 1| ≤ ε) (hs : |s - 1| ≤ ε) (hs' : |s' - 1| ≤ ε) :
    |x * (gA * gB) / (gF * (s * s')) - (gA + gB - gF)| ≤ 11 * ε + 6 * η ^ 2 := by
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hA
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hx
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hB
  obtain ⟨f1, f2⟩ := abs_le.1 hF
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨t1, t2⟩ := abs_le.1 hs'
  have hgF : 3 / 4 ≤ gF := by linarith
  have hs0 : 7 / 8 ≤ s := by linarith
  have ht0 : 7 / 8 ≤ s' := by linarith
  have hq : gA * gB / gF ≤ 25 / 12 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hq0 : 0 ≤ gA * gB / gF := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h1 : |x / (s * s') - 1| ≤ 5 * ε := by
    have hss : 49 / 64 ≤ s * s' := by nlinarith
    have h2 : x / (s * s') - 1 = (x - s * s') / (s * s') := by field_simp
    rw [h2, abs_div, abs_of_pos (show 0 < s * s' by linarith), div_le_iff₀ (by linarith)]
    have h3 : |x - s * s'| ≤ 3 * ε + ε ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    nlinarith
  have h2 : |gA * gB / gF - (gA + gB - gF)| ≤ 6 * η ^ 2 := by
    have h3 : gA * gB / gF - (gA + gB - gF) = (gA - gF) * (gB - gF) / gF := by
      field_simp
      ring
    rw [h3, abs_div, abs_of_pos (show 0 < gF by linarith), div_le_iff₀ (by linarith), abs_mul]
    have h4 : |gA - gF| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    have h5 : |gB - gF| ≤ 2 * η := by rw [abs_le]; constructor <;> linarith
    have h6 := mul_le_mul h4 h5 (abs_nonneg _) (by linarith)
    nlinarith [sq_nonneg η]
  have h3 : x * (gA * gB) / (gF * (s * s')) - (gA + gB - gF) =
      gA * gB / gF * (x / (s * s') - 1) + (gA * gB / gF - (gA + gB - gF)) := by
    have : gF ≠ 0 := by linarith
    have : s ≠ 0 := by linarith
    have : s' ≠ 0 := by linarith
    field_simp
    ring
  rw [h3]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_mul, abs_of_nonneg hq0]
  calc gA * gB / gF * |x / (s * s') - 1| ≤ 25 / 12 * (5 * ε) := mul_le_mul hq h1 (abs_nonneg _) (by norm_num)
    _ ≤ 11 * ε := by linarith

theorem abs_div_sub_one_le {x y e : ℝ} (hy : 0 < y) (h : |x - y| ≤ e * y) : |x / y - 1| ≤ e := by
  have h1 : x / y - 1 = (x - y) / y := by field_simp
  rwa [h1, abs_div, abs_of_pos hy, div_le_iff₀ hy]

section
variable {p : α × φ × ζ → ℝ} {pA : α → φ → ℝ} {pB : φ → ζ → ℝ} {pF : φ → ℝ} {P : α × φ × ζ → α × φ × ζ → ℝ}
  {PA : α → φ → α → φ → ℝ} {PB : φ → ζ → φ → ζ → ℝ} {PF : φ → φ → ℝ} {bad : φ → φ → Prop} {η ε : ℝ}

namespace TwoEnds

variable (H : TwoEnds p pA pB pF P PA PB PF bad η ε)
include H

theorem sum_p : ∑ ω, p ω = 1 := by
  rw [Fintype.sum_prod_type_right, ← H.sum1, Fintype.sum_prod_type]
  simp only [← H.sumF, ← H.sumA]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_comm

/-- For middles that are not bad: the density of the pair is a sum of densities of the parts, up to a small error. -/
theorem abs_pair_sub_le (hη : η ≤ 1 / 4) (hε : ε ≤ 1 / 8) {f f' : φ} (hb : ¬ bad f f') (a a' : α) (z z' : ζ) :
    |P (a, f, z) (a', f', z') - p (a, f, z) * p (a', f', z') *
      (PA a f a' f' / (pA a f * pA a' f') + PB f z f' z' / (pB f z * pB f' z') - PF f f' / (pF f * pF f'))| ≤
      (11 * ε + 6 * η ^ 2) * (p (a, f, z) * p (a', f', z')) := by
  have h1 := H.p_pos (a, f, z)
  have h2 := H.p_pos (a', f', z')
  have h3 := H.pA_pos a f
  have h4 := H.pA_pos a' f'
  have h5 := H.pB_pos f z
  have h6 := H.pB_pos f' z'
  have h7 := H.pF_pos f
  have h8 := H.pF_pos f'
  have pos : ∀ {x y : ℝ}, 0 < y → |x - y| ≤ η * y → 0 < x := fun {x y} hy h => by nlinarith [(abs_le.1 h).1]
  have k1 := pos (mul_pos h3 h4) (H.nearA a f a' f')
  have k2 := pos (mul_pos h5 h6) (H.nearB f z f' z')
  have k3 := pos (mul_pos h7 h8) (H.nearF f f')
  have key := ratio_expansion hη hε (abs_div_sub_one_le (mul_pos h3 h4) (H.nearA a f a' f'))
    (abs_div_sub_one_le (mul_pos h5 h6) (H.nearB f z f' z')) (abs_div_sub_one_le (mul_pos h7 h8) (H.nearF f f'))
    (abs_div_sub_one_le (mul_pos k1 k2) (H.decP f f' hb a z a' z')) (abs_div_sub_one_le (mul_pos h3 h5) (H.dec f f' hb a z))
    (abs_div_sub_one_le (mul_pos h4 h6) (H.dec' f f' hb a' z'))
  set S := PA a f a' f' / (pA a f * pA a' f') + PB f z f' z' / (pB f z * pB f' z') - PF f f' / (pF f * pF f')
  have e : P (a, f, z) (a', f', z') - p (a, f, z) * p (a', f', z') * S = p (a, f, z) * p (a', f', z') *
      (P (a, f, z) (a', f', z') * PF f f' / (PA a f a' f' * PB f z f' z') *
        (PA a f a' f' / (pA a f * pA a' f') * (PB f z f' z' / (pB f z * pB f' z'))) /
        (PF f f' / (pF f * pF f') * (p (a, f, z) * pF f / (pA a f * pB f z) * (p (a', f', z') * pF f' / (pA a' f' * pB f' z')))) - S) := by
    field_simp
  rw [e, abs_mul, abs_of_pos (mul_pos h1 h2), mul_comm]
  exact mul_le_mul_of_nonneg_right key (mul_pos h1 h2).le

/-- The inequality of Cauchy and Schwarz. -/
theorem sum_norm_le {y : α × φ × ζ → ℂ} (hy : ∑ ω, p ω * ‖y ω‖ ^ 2 ≤ 1) : ∑ ω, p ω * ‖y ω‖ ≤ 1 := by
  have h1 : ∀ ω, p ω * ‖y ω‖ ≤ (p ω + p ω * ‖y ω‖ ^ 2) / 2 := fun ω => by
    nlinarith [H.p_pos ω, mul_nonneg (H.p_pos ω).le (sq_nonneg (‖y ω‖ - 1))]
  refine (Finset.sum_le_sum fun ω _ => h1 ω).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, H.sum_p]
  linarith

end TwoEnds

/-- The middles for which a bad partner is improbable. -/
def FewBad (bad : φ → φ → Prop) (pF : φ → ℝ) (θ : ℝ) (f : φ) : Prop :=
  open Classical in (∑ f', if bad f f' then pF f' else 0) ≤ θ ∧ (∑ f', if bad f' f then pF f' else 0) ≤ θ

open Classical in
/-- The function `v` cut off to the middles with few bad partners. -/
noncomputable def cutBad (bad : φ → φ → Prop) (pF : φ → ℝ) (θ : ℝ) (v : α × φ × ζ → ℂ) (ω : α × φ × ζ) : ℂ :=
  if FewBad bad pF θ ω.2.1 then v ω else 0

omit [Fintype α] [Fintype ζ] in
theorem norm_cutBad_le (bad : φ → φ → Prop) (pF : φ → ℝ) (θ : ℝ) (v : α × φ × ζ → ℂ) (ω : α × φ × ζ) :
    ‖cutBad bad pF θ v ω‖ ≤ ‖v ω‖ := by
  unfold cutBad
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem sum_mul_right_eq_zero {q : α × φ × ζ → ℂ} (hq : ∀ f z, ∑ a, q (a, f, z) = 0) (k : φ → ζ → ℂ) :
    ∑ ω, q ω * k ω.2.1 ω.2.2 = 0 := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun y _ => ?_
  change ∑ a, q (a, y.1, y.2) * k y.1 y.2 = 0
  rw [← Finset.sum_mul, hq y.1 y.2, zero_mul]

theorem sum_mul_left_eq (q : α × φ × ζ → ℂ) (k : α → φ → ℂ) :
    ∑ ω, q ω * k ω.1 ω.2.1 = ∑ a, ∑ f, (∑ z, q (a, f, z)) * k a f := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]

namespace TwoEnds

variable (H : TwoEnds p pA pB pF P PA PB PF bad η ε)
include H

/-- If the middle has few bad partners, it has a partner that is not bad. -/
theorem exists_not_bad {θ : ℝ} (hθ : θ < 1) {f : φ} (hf : FewBad bad pF θ f) : ∃ f', ¬ bad f f' := by
  by_contra hc
  push Not at hc
  have h1 := hf.1
  simp only [hc, ite_true] at h1
  rw [H.sum1] at h1
  linarith

/-- The conditional means given `(a, f)` of the function `v = y - E[y | f, z]` are small if those of `y` vanish. -/
theorem sum_norm_mean_le (hε0 : 0 ≤ ε) {θ : ℝ} (hθ : θ < 1) {y v : α × φ × ζ → ℂ} {b : φ → ζ → ℂ}
    (hy : ∀ a f, ∑ z, (p (a, f, z) : ℂ) * y (a, f, z) = 0) (hb : ∀ f z, (pB f z : ℂ) * b f z = ∑ a, (p (a, f, z) : ℂ) * y (a, f, z))
    (hv : ∀ a f z, v (a, f, z) = y (a, f, z) - b f z) (hny : ∑ ω, p ω * ‖y ω‖ ^ 2 ≤ 1) :
    ∑ a, ∑ f, ‖∑ z, (p (a, f, z) : ℂ) * cutBad bad pF θ v (a, f, z)‖ ≤ ε := by
  classical
  have hbn : ∀ f, ∑ z, pB f z * ‖b f z‖ ≤ ∑ z, ∑ a, p (a, f, z) * ‖y (a, f, z)‖ := fun f => by
    refine Finset.sum_le_sum fun z _ => ?_
    have h1 : pB f z * ‖b f z‖ = ‖(pB f z : ℂ) * b f z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (H.pB_pos f z).le]
    rw [h1, hb]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (H.p_pos _).le]
  have hone : ∀ a f, ‖∑ z, (p (a, f, z) : ℂ) * cutBad bad pF θ v (a, f, z)‖ ≤
      ε * (pA a f / pF f * ∑ z, pB f z * ‖b f z‖) := by
    intro a f
    have hnn : 0 ≤ ε * (pA a f / pF f * ∑ z, pB f z * ‖b f z‖) :=
      mul_nonneg hε0 (mul_nonneg (div_nonneg (H.pA_pos a f).le (H.pF_pos f).le)
        (Finset.sum_nonneg fun z _ => mul_nonneg (H.pB_pos f z).le (norm_nonneg _)))
    by_cases hf : FewBad bad pF θ f
    · obtain ⟨f', hf'⟩ := H.exists_not_bad hθ hf
      have hF := H.pF_pos f
      have hFc : (pF f : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
      have h0 : ∑ z, (pB f z : ℂ) * b f z = 0 := by
        simp only [hb]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun a _ => hy a f
      have h1 : ∑ z, (p (a, f, z) : ℂ) * cutBad bad pF θ v (a, f, z) =
          -∑ z, ((p (a, f, z) - pA a f * pB f z / pF f : ℝ) : ℂ) * b f z := by
        have h2 : ∑ z, ((p (a, f, z) - pA a f * pB f z / pF f : ℝ) : ℂ) * b f z =
            ∑ z, (p (a, f, z) : ℂ) * b f z - (pA a f / pF f : ℂ) * ∑ z, (pB f z : ℂ) * b f z := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          push_cast
          ring
        rw [h2, h0, mul_zero, sub_zero]
        have h3 : ∀ z, (p (a, f, z) : ℂ) * cutBad bad pF θ v (a, f, z) = (p (a, f, z) : ℂ) * y (a, f, z) - (p (a, f, z) : ℂ) * b f z := fun z => by
          rw [cutBad, ite_eq_left hf, hv]
          ring
        simp only [h3]
        rw [Finset.sum_sub_distrib, hy, zero_sub]
      rw [h1, norm_neg, Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 : |p (a, f, z) - pA a f * pB f z / pF f| ≤ ε * (pA a f / pF f * pB f z) := by
        have h5 := H.dec f f' hf' a z
        have h6 : p (a, f, z) - pA a f * pB f z / pF f = (p (a, f, z) * pF f - pA a f * pB f z) / pF f := by field_simp
        rw [h6, abs_div, abs_of_pos hF, div_le_iff₀ hF]
        refine h5.trans (le_of_eq ?_)
        field_simp
      calc _ ≤ ε * (pA a f / pF f * pB f z) * ‖b f z‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
        _ = _ := by ring
    · simpa [cutBad, hf] using hnn
  calc _ ≤ ∑ a, ∑ f, ε * (pA a f / pF f * ∑ z, pB f z * ‖b f z‖) := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun f _ => hone a f
    _ = ε * ∑ f, ∑ z, pB f z * ‖b f z‖ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div, H.sumF, div_self (H.pF_pos f).ne', one_mul]
    _ ≤ ε * ∑ ω, p ω * ‖y ω‖ := by
        refine mul_le_mul_of_nonneg_left ?_ hε0
        refine (Finset.sum_le_sum fun f _ => hbn f).trans (le_of_eq ?_)
        rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    _ ≤ ε := mul_le_of_le_one_right hε0 (H.sum_norm_le hny)

/-- The sum over a bad partner. -/
theorem sum_bad_le {θ : ℝ} (v : α × φ × ζ → ℂ) (ω : α × φ × ζ) :
    open Classical in (∑ ω', if bad ω.2.1 ω'.2.1 then p ω' else 0) * ‖cutBad bad pF θ v ω‖ ^ 2 ≤ θ * ‖cutBad bad pF θ v ω‖ ^ 2 ∧
      (∑ ω', if bad ω'.2.1 ω.2.1 then p ω' else 0) * ‖cutBad bad pF θ v ω‖ ^ 2 ≤ θ * ‖cutBad bad pF θ v ω‖ ^ 2 := by
  classical
  have hs : ∀ Q : φ → Prop, ∑ ω' : α × φ × ζ, (if Q ω'.2.1 then p ω' else 0) = ∑ f', if Q f' then pF f' else 0 := fun Q => by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f' _ => ?_
    by_cases hQ : Q f'
    · simp only [hQ, ite_true]
      rw [← H.sumF f', Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => H.sumA a f'
    · simp [hQ]
  by_cases hf : FewBad bad pF θ ω.2.1
  · rw [hs fun f' => bad ω.2.1 f', hs fun f' => bad f' ω.2.1]
    exact ⟨mul_le_mul_of_nonneg_right (by convert hf.1) (sq_nonneg _), mul_le_mul_of_nonneg_right (by convert hf.2) (sq_nonneg _)⟩
  · simp [cutBad, hf]

/-- **The quadratic form of the pair on the functions with two excitations.** -/
theorem norm_form_le (hη : η ≤ 1 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    {y v : α × φ × ζ → ℂ} {b : φ → ζ → ℂ}
    (hy : ∀ a f, ∑ z, (p (a, f, z) : ℂ) * y (a, f, z) = 0) (hb : ∀ f z, (pB f z : ℂ) * b f z = ∑ a, (p (a, f, z) : ℂ) * y (a, f, z))
    (hv : ∀ a f z, v (a, f, z) = y (a, f, z) - b f z) (hny : ∑ ω, p ω * ‖y ω‖ ^ 2 ≤ 1) (hnv : ∑ ω, p ω * ‖v ω‖ ^ 2 ≤ 1) :
    ‖∑ ω, ∑ ω', conj (cutBad bad pF θ v ω) * cutBad bad pF θ v ω' * (P ω ω' : ℂ)‖ ≤ 13 * ε + 6 * η ^ 2 + 2 * θ := by
  classical
  set h := cutBad bad pF θ v with hh
  -- the main part of the pair density
  let gA : α × φ × ζ → α × φ × ζ → ℝ := fun ω ω' => PA ω.1 ω.2.1 ω'.1 ω'.2.1 / (pA ω.1 ω.2.1 * pA ω'.1 ω'.2.1)
  let gB : α × φ × ζ → α × φ × ζ → ℝ := fun ω ω' => PB ω.2.1 ω.2.2 ω'.2.1 ω'.2.2 / (pB ω.2.1 ω.2.2 * pB ω'.2.1 ω'.2.2) -
    PF ω.2.1 ω'.2.1 / (pF ω.2.1 * pF ω'.2.1)
  let ok : α × φ × ζ → α × φ × ζ → ℝ := fun ω ω' => if bad ω.2.1 ω'.2.1 then 0 else 1
  let bd : α × φ × ζ → α × φ × ζ → ℝ := fun ω ω' => if bad ω.2.1 ω'.2.1 then 1 else 0
  let q : α × φ × ζ → ℂ := fun ω => (p ω : ℂ) * h ω
  have hnh : ∑ ω, p ω * ‖h ω‖ ^ 2 ≤ 1 := (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_cutBad_le bad pF θ v ω) 2) (H.p_pos ω).le).trans hnv
  have hn1 : ∑ ω, p ω * ‖h ω‖ ≤ 1 := H.sum_norm_le hnh
  have hn0 : 0 ≤ ∑ ω, p ω * ‖h ω‖ := Finset.sum_nonneg fun ω _ => mul_nonneg (H.p_pos ω).le (norm_nonneg _)
  -- the means given `(f, z)` vanish
  have hqB : ∀ f z, ∑ a, q (a, f, z) = 0 := fun f z => by
    by_cases hf : FewBad bad pF θ f
    · have h1 : ∀ a, q (a, f, z) = (p (a, f, z) : ℂ) * y (a, f, z) - (p (a, f, z) : ℂ) * b f z := fun a => by
        simp only [q, hh, cutBad, hf, ite_true, hv]
        ring
      simp only [h1]
      rw [Finset.sum_sub_distrib, ← hb, ← Finset.sum_mul, ← Complex.ofReal_sum, H.sumB, sub_self]
    · exact Finset.sum_eq_zero fun a _ => by simp [q, hh, cutBad, hf]
  have hmA := H.sum_norm_mean_le hε0 hθ hy hb hv hny
  -- the part with the density of `(a, f)`
  have hpartA : ‖∑ ω, ∑ ω', conj (q ω) * q ω' * ((ok ω ω' * gA ω ω' : ℝ) : ℂ)‖ ≤ 5 / 4 * ε ^ 2 := by
    let k : α → φ → α → φ → ℝ := fun a f a' f' => (if bad f f' then 0 else 1) * (PA a f a' f' / (pA a f * pA a' f'))
    have hk : ∀ a f a' f', |k a f a' f'| ≤ 5 / 4 := fun a f a' f' => by
      have h1 := abs_le.1 (abs_div_sub_one_le (mul_pos (H.pA_pos a f) (H.pA_pos a' f')) (H.nearA a f a' f'))
      simp only [k]
      split_ifs
      · norm_num
      · rw [one_mul, abs_le]; constructor <;> linarith [h1.1, h1.2]
    let m : ℝ := ∑ a, ∑ f, ‖∑ z, q (a, f, z)‖
    have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hin : ∀ a f, ‖∑ ω' : α × φ × ζ, q ω' * (k a f ω'.1 ω'.2.1 : ℂ)‖ ≤ 5 / 4 * m := fun a f => by
      rw [sum_mul_left_eq q fun a' f' => (k a f a' f' : ℂ), Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f' _ => ?_)
      rw [norm_mul, Complex.norm_real, mul_comm]
      exact mul_le_mul_of_nonneg_right (hk a f a' f') (norm_nonneg _)
    have h1 : ∑ ω, ∑ ω', conj (q ω) * q ω' * ((ok ω ω' * gA ω ω' : ℝ) : ℂ) =
        ∑ a, ∑ f, (∑ z, conj (q (a, f, z))) * ∑ ω' : α × φ × ζ, q ω' * (k a f ω'.1 ω'.2.1 : ℂ) := by
      rw [← sum_mul_left_eq (fun ω => conj (q ω)) fun a f => ∑ ω' : α × φ × ζ, q ω' * (k a f ω'.1 ω'.2.1 : ℂ)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      simp only [ok, gA, k]
      push_cast
      ring
    rw [h1]
    have h2 : ‖∑ a, ∑ f, (∑ z, conj (q (a, f, z))) * ∑ ω' : α × φ × ζ, q ω' * (k a f ω'.1 ω'.2.1 : ℂ)‖ ≤ m * (5 / 4 * m) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
      rw [norm_mul, ← map_sum, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (hin a f) (norm_nonneg _)
    refine h2.trans ?_
    have h3 : m ≤ ε := hmA
    nlinarith
  -- the part with the densities of `(f, z)` and `f`
  have hpartB : ∑ ω, ∑ ω', conj (q ω) * q ω' * ((ok ω ω' * gB ω ω' : ℝ) : ℂ) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    have h1 := sum_mul_right_eq_zero (q := fun ω => conj (q ω)) (fun f z => by rw [← map_sum, hqB, map_zero]) fun f z =>
      q ω' * (((if bad f ω'.2.1 then 0 else 1) * (PB f z ω'.2.1 ω'.2.2 / (pB f z * pB ω'.2.1 ω'.2.2) -
        PF f ω'.2.1 / (pF f * pF ω'.2.1)) : ℝ) : ℂ)
    rw [← h1]
    exact Finset.sum_congr rfl fun ω _ => by simp only [ok, gB]; ring
  -- the error of the expansion
  have hpartE : ‖∑ ω, ∑ ω', conj (h ω) * h ω' * ((ok ω ω' * (P ω ω' - p ω * p ω' * (gA ω ω' + gB ω ω')) : ℝ) : ℂ)‖ ≤ 11 * ε + 6 * η ^ 2 := by
    have h1 : ∀ ω ω', ‖conj (h ω) * h ω' * ((ok ω ω' * (P ω ω' - p ω * p ω' * (gA ω ω' + gB ω ω')) : ℝ) : ℂ)‖ ≤
        (11 * ε + 6 * η ^ 2) * ((p ω * ‖h ω‖) * (p ω' * ‖h ω'‖)) := by
      rintro ⟨a, f, z⟩ ⟨a', f', z'⟩
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |ok (a, f, z) (a', f', z') * (P (a, f, z) (a', f', z') - p (a, f, z) * p (a', f', z') *
          (gA (a, f, z) (a', f', z') + gB (a, f, z) (a', f', z')))| ≤ (11 * ε + 6 * η ^ 2) * (p (a, f, z) * p (a', f', z')) := by
        by_cases hbd : bad f f'
        · simp only [ok, hbd, ite_true, zero_mul, abs_zero]
          exact mul_nonneg (by positivity) (mul_pos (H.p_pos _) (H.p_pos _)).le
        · have h3 := H.abs_pair_sub_le hη hε hbd a a' z z'
          simp only [ok, hbd, ite_false, one_mul, gA, gB]
          rwa [← add_sub_assoc]
      calc _ ≤ ‖h (a, f, z)‖ * ‖h (a', f', z')‖ * ((11 * ε + 6 * η ^ 2) * (p (a, f, z) * p (a', f', z'))) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    calc _ ≤ ∑ ω, ∑ ω', (11 * ε + 6 * η ^ 2) * ((p ω * ‖h ω‖) * (p ω' * ‖h ω'‖)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω' _ => h1 ω ω'))
      _ = (11 * ε + 6 * η ^ 2) * ((∑ ω, p ω * ‖h ω‖) * ∑ ω, p ω * ‖h ω‖) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left hn0 hn1).trans hn1)
  -- the bad pairs
  have hpartC : ‖∑ ω, ∑ ω', conj (h ω) * h ω' * ((bd ω ω' * P ω ω' : ℝ) : ℂ)‖ ≤ 5 / 4 * θ := by
    have h1 : ∀ ω ω', ‖conj (h ω) * h ω' * ((bd ω ω' * P ω ω' : ℝ) : ℂ)‖ ≤
        5 / 8 * (p ω * ((if bad ω.2.1 ω'.2.1 then p ω' else 0) * ‖h ω‖ ^ 2)) +
          5 / 8 * (p ω' * ((if bad ω.2.1 ω'.2.1 then p ω else 0) * ‖h ω'‖ ^ 2)) := by
      intro ω ω'
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      by_cases hbd : bad ω.2.1 ω'.2.1
      · simp only [bd, hbd, ite_true, one_mul]
        have h2 := mul_pos (H.p_pos ω) (H.p_pos ω')
        have h3 : |P ω ω'| ≤ 5 / 4 * (p ω * p ω') := by
          have h4 := abs_le.1 (H.near ω ω')
          rw [abs_le]
          constructor <;> nlinarith
        have h4 : ‖h ω‖ * ‖h ω'‖ ≤ (‖h ω‖ ^ 2 + ‖h ω'‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖h ω‖ - ‖h ω'‖)]
        calc _ ≤ (‖h ω‖ ^ 2 + ‖h ω'‖ ^ 2) / 2 * (5 / 4 * (p ω * p ω')) := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
          _ = _ := by ring
      · simp [bd, hbd]
    calc _ ≤ ∑ ω, ∑ ω', (5 / 8 * (p ω * ((if bad ω.2.1 ω'.2.1 then p ω' else 0) * ‖h ω‖ ^ 2)) +
          5 / 8 * (p ω' * ((if bad ω.2.1 ω'.2.1 then p ω else 0) * ‖h ω'‖ ^ 2))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω' _ => h1 ω ω'))
      _ = 5 / 8 * ∑ ω, p ω * ((∑ ω', if bad ω.2.1 ω'.2.1 then p ω' else 0) * ‖h ω‖ ^ 2) +
          5 / 8 * ∑ ω, p ω * ((∑ ω', if bad ω'.2.1 ω.2.1 then p ω' else 0) * ‖h ω‖ ^ 2) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 5 / 8 * ∑ ω, p ω * (θ * ‖h ω‖ ^ 2) + 5 / 8 * ∑ ω, p ω * (θ * ‖h ω‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (H.p_pos ω).le) (by norm_num))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (H.p_pos ω).le) (by norm_num))
          · convert (H.sum_bad_le (θ := θ) v ω).1
          · convert (H.sum_bad_le (θ := θ) v ω).2
      _ = 5 / 4 * (θ * ∑ ω, p ω * ‖h ω‖ ^ 2) := by
          have h2 : ∑ ω, p ω * (θ * ‖h ω‖ ^ 2) = θ * ∑ ω, p ω * ‖h ω‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ => by ring
          rw [h2]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hθ0 hnh) (by norm_num)
  have hsplit : ∑ ω, ∑ ω', conj (h ω) * h ω' * (P ω ω' : ℂ) =
      ∑ ω, ∑ ω', conj (h ω) * h ω' * ((bd ω ω' * P ω ω' : ℝ) : ℂ) +
      ∑ ω, ∑ ω', conj (h ω) * h ω' * ((ok ω ω' * (P ω ω' - p ω * p ω' * (gA ω ω' + gB ω ω')) : ℝ) : ℂ) +
      ∑ ω, ∑ ω', conj (q ω) * q ω' * ((ok ω ω' * gA ω ω' : ℝ) : ℂ) + ∑ ω, ∑ ω', conj (q ω) * q ω' * ((ok ω ω' * gB ω ω' : ℝ) : ℂ) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => ?_
    have h1 : bd ω ω' + ok ω ω' = 1 := by
      simp only [bd, ok]
      split_ifs <;> norm_num
    have h2 : (P ω ω' : ℂ) = ((bd ω ω' + ok ω ω' : ℝ) : ℂ) * (P ω ω' : ℂ) := by rw [h1]; simp
    rw [h2]
    simp only [q, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [hsplit, hpartB, add_zero]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  nlinarith

/-- The functions that are small on the bad pairs are small off the middles with few bad partners. -/
theorem sum_not_fewBad_le (hη : η ≤ 1 / 4) {θ ρ : ℝ} (hθ : 0 < θ) (g : α × φ × ζ → ℂ)
    (h1 : open Classical in ∑ ω, ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω‖ ^ 2 ≤ ρ)
    (h2 : open Classical in ∑ ω, ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω'‖ ^ 2 ≤ ρ) :
    open Classical in ∑ ω, p ω * (if FewBad bad pF θ ω.2.1 then 0 else ‖g ω‖ ^ 2) ≤ 3 * ρ / θ := by
  classical
  have hs : ∀ Q : φ → Prop, ∑ ω' : α × φ × ζ, (if Q ω'.2.1 then p ω' else 0) = ∑ f', if Q f' then pF f' else 0 := fun Q => by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f' _ => ?_
    by_cases hQ : Q f'
    · simp only [hQ, ite_true]
      rw [← H.sumF f', Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => H.sumA a f'
    · simp [hQ]
  have hlow : ∀ ω ω', p ω * p ω' ≤ 4 / 3 * P ω ω' := fun ω ω' => by
    have h3 := (abs_le.1 (H.near ω ω')).1
    have h4 := mul_pos (H.p_pos ω) (H.p_pos ω')
    nlinarith
  have hone : ∀ ω, θ * (p ω * (if FewBad bad pF θ ω.2.1 then 0 else ‖g ω‖ ^ 2)) ≤
      4 / 3 * ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω‖ ^ 2 +
        4 / 3 * ∑ ω', (if bad ω'.2.1 ω.2.1 then P ω' ω else 0) * ‖g ω‖ ^ 2 := by
    intro ω
    have hpos : ∀ ω ω', 0 ≤ P ω ω' := fun ω ω' => by nlinarith [hlow ω ω', mul_pos (H.p_pos ω) (H.p_pos ω')]
    have a1 : p ω * (∑ f', if bad ω.2.1 f' then pF f' else 0) * ‖g ω‖ ^ 2 ≤ 4 / 3 * ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω‖ ^ 2 := by
      rw [← hs fun f' => bad ω.2.1 f', Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ => ?_
      split_ifs
      · nlinarith [mul_le_mul_of_nonneg_right (hlow ω ω') (sq_nonneg ‖g ω‖)]
      · simp
    have a2 : p ω * (∑ f', if bad f' ω.2.1 then pF f' else 0) * ‖g ω‖ ^ 2 ≤ 4 / 3 * ∑ ω', (if bad ω'.2.1 ω.2.1 then P ω' ω else 0) * ‖g ω‖ ^ 2 := by
      rw [← hs fun f' => bad f' ω.2.1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω' _ => ?_
      split_ifs
      · nlinarith [mul_le_mul_of_nonneg_right (hlow ω' ω) (sq_nonneg ‖g ω‖)]
      · simp
    have b1 : 0 ≤ 4 / 3 * ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω' _ => mul_nonneg (by split_ifs; exacts [hpos _ _, le_rfl]) (sq_nonneg _))
    have b2 : 0 ≤ 4 / 3 * ∑ ω', (if bad ω'.2.1 ω.2.1 then P ω' ω else 0) * ‖g ω‖ ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun ω' _ => mul_nonneg (by split_ifs; exacts [hpos _ _, le_rfl]) (sq_nonneg _))
    by_cases hf : FewBad bad pF θ ω.2.1
    · rw [ite_eq_left hf, mul_zero, mul_zero]
      exact add_nonneg b1 b2
    · rw [ite_eq_right hf]
      have hpg : 0 ≤ p ω * ‖g ω‖ ^ 2 := mul_nonneg (H.p_pos ω).le (sq_nonneg _)
      unfold FewBad at hf
      rw [not_and_or, not_le, not_le] at hf
      rcases hf with hf | hf
      · have := mul_le_mul_of_nonneg_right hf.le hpg
        have e : (∑ f', if bad ω.2.1 f' then pF f' else 0) * (p ω * ‖g ω‖ ^ 2) = p ω * (∑ f', if bad ω.2.1 f' then pF f' else 0) * ‖g ω‖ ^ 2 := by
          ring
        have a1' := e.le.trans a1
        have : θ * (p ω * ‖g ω‖ ^ 2) ≤ (∑ f', if bad ω.2.1 f' then pF f' else 0) * (p ω * ‖g ω‖ ^ 2) := by convert this
        linarith
      · have := mul_le_mul_of_nonneg_right hf.le hpg
        have e : (∑ f', if bad f' ω.2.1 then pF f' else 0) * (p ω * ‖g ω‖ ^ 2) = p ω * (∑ f', if bad f' ω.2.1 then pF f' else 0) * ‖g ω‖ ^ 2 := by
          ring
        have a2' := e.le.trans a2
        have : θ * (p ω * ‖g ω‖ ^ 2) ≤ (∑ f', if bad f' ω.2.1 then pF f' else 0) * (p ω * ‖g ω‖ ^ 2) := by convert this
        linarith
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hone ω
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h3 : ∑ ω, ∑ ω', (if bad ω'.2.1 ω.2.1 then P ω' ω else 0) * ‖g ω‖ ^ 2 ≤ ρ := by
    rw [Finset.sum_comm]
    convert h2
  have h4 : ∑ ω, ∑ ω', (if bad ω.2.1 ω'.2.1 then P ω ω' else 0) * ‖g ω‖ ^ 2 ≤ ρ := by convert h1
  have h5 : 0 ≤ ρ := by
    refine le_trans (Finset.sum_nonneg fun ω _ => Finset.sum_nonneg fun ω' _ => mul_nonneg ?_ (sq_nonneg _)) h4
    split_ifs
    · nlinarith [hlow ω ω', mul_pos (H.p_pos ω) (H.p_pos ω')]
    · exact le_rfl
  rw [le_div_iff₀ hθ, mul_comm]
  have h6 : θ * ∑ ω, p ω * (if FewBad bad pF θ ω.2.1 then 0 else ‖g ω‖ ^ 2) ≤ 3 * ρ := by linarith
  convert h6

end TwoEnds
end

end IsingParticleCounting
