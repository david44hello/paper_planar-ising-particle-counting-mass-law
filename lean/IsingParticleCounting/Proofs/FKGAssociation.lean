-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGLaw

@[expose] public section

/-!
# Monotone conditional means and positive association

For a law with the lattice condition the conditional mean of an increasing function of finitely many
spins increases with the given spins, and two increasing functions of finitely many spins are
positively correlated under every conditional law. Both proofs reveal one site at a time.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

/-- Both values at one more site. -/
theorem cyl_split {N : Finset S} {x : S} (hx : x ∉ N) (n : S → Bool) :
    cyl N n = cyl (N ∪ {x}) (N.piecewise n fun _ => true) ∪
      cyl (N ∪ {x}) (N.piecewise n fun _ => false) := by
  ext σ
  simp only [cyl_union, Set.mem_union, Set.mem_inter_iff, Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_singleton_left.2 hx), ← and_or_left]
  refine ⟨fun hσ => ⟨hσ, ?_⟩, fun hσ => hσ.1⟩
  cases hσx : σ x
  · exact Or.inr fun y hy => by rw [Finset.mem_singleton.1 hy, hσx]
  · exact Or.inl fun y hy => by rw [Finset.mem_singleton.1 hy, hσx]

/-- The two values at one more site exclude each other. -/
theorem disjoint_cyl_split {N : Finset S} {x : S} (hx : x ∉ N)
    (n : S → Bool) : Disjoint (cyl (N ∪ {x}) (N.piecewise n fun _ => true))
      (cyl (N ∪ {x}) (N.piecewise n fun _ => false)) := by
  refine Set.disjoint_left.2 fun σ h1 h2 => ?_
  have h1' := h1 x (by simp)
  have h2' := h2 x (by simp)
  rw [Finset.piecewise_eq_of_notMem _ _ _ hx] at h1' h2'
  exact absurd (h1'.symm.trans h2') (by simp)

/-- The probability as a sum over the two values at one more site. -/
theorem pr_split (μ : Measure (S → Bool)) [IsFiniteMeasure μ]
    {N : Finset S} {x : S} (hx : x ∉ N) (n : S → Bool) :
    pr μ N n = pr μ (N ∪ {x}) (N.piecewise n fun _ => true) +
      pr μ (N ∪ {x}) (N.piecewise n fun _ => false) := by
  conv_lhs => rw [pr, cyl_split hx n]
  exact measureReal_union (disjoint_cyl_split hx n) (measurableSet_cyl _ _)

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- Reveal the spin at one more site. -/
theorem cex_split (h : FKGLaw μ) {N : Finset S} {x : S} (hx : x ∉ N) (n : S → Bool)
    {f : (S → Bool) → ℝ} (hf : Integrable f μ) :
    cex μ N n f =
      cpr μ N n {x} (fun _ => true) * cex μ (N ∪ {x}) (N.piecewise n fun _ => true) f +
      (1 - cpr μ N n {x} fun _ => true) *
        cex μ (N ∪ {x}) (N.piecewise n fun _ => false) f := by
  have := h.prob
  have hint : ∫ σ in cyl N n, f σ ∂μ = ∫ σ in cyl (N ∪ {x}) (N.piecewise n fun _ => true), f σ ∂μ +
      ∫ σ in cyl (N ∪ {x}) (N.piecewise n fun _ => false), f σ ∂μ := by
    conv_lhs => rw [cyl_split hx n]
    exact setIntegral_union (disjoint_cyl_split hx n) (measurableSet_cyl _ _) hf.integrableOn
      hf.integrableOn
  have h1 := h.pr_ne_zero (N ∪ {x}) (N.piecewise n fun _ => true)
  have h2 := h.pr_ne_zero (N ∪ {x}) (N.piecewise n fun _ => false)
  have h0 := h.pr_ne_zero N n
  have e : 1 - pr μ (N ∪ {x}) (N.piecewise n fun _ => true) / pr μ N n =
      pr μ (N ∪ {x}) (N.piecewise n fun _ => false) / pr μ N n := by
    rw [eq_div_iff h0, sub_mul, one_mul, div_mul_cancel₀ _ h0, pr_split μ hx n]; ring
  rw [cex, cex, cex, cpr, hint, e]
  field_simp

/-- The probability of `+` at one site increases with the given spins. -/
theorem cpr_single_mono (h : FKGLaw μ) {N : Finset S} {x : S} (hx : x ∉ N) {n n' : S → Bool}
    (hn : ∀ y ∈ N, n y ≤ n' y) :
    cpr μ N n {x} (fun _ => true) ≤ cpr μ N n' {x} (fun _ => true) := by
  have := h.prob
  have key := h.super (N ∪ {x}) (N.piecewise n fun _ => true) (N.piecewise n' fun _ => false)
  have e1 : pr μ (N ∪ {x}) ((N.piecewise n fun _ => true) ⊓ N.piecewise n' fun _ => false) =
      pr μ (N ∪ {x}) (N.piecewise n fun _ => false) := by
    refine pr_congr μ fun y _ => ?_
    by_cases hy : y ∈ N
    · rw [Pi.inf_apply]; simp only [Finset.piecewise_eq_of_mem _ _ _ hy]
      exact inf_eq_left.2 (hn y hy)
    · simp [hy]
  have e2 : pr μ (N ∪ {x}) ((N.piecewise n fun _ => true) ⊔ N.piecewise n' fun _ => false) =
      pr μ (N ∪ {x}) (N.piecewise n' fun _ => true) := by
    refine pr_congr μ fun y _ => ?_
    by_cases hy : y ∈ N
    · rw [Pi.sup_apply]; simp only [Finset.piecewise_eq_of_mem _ _ _ hy]
      exact sup_eq_right.2 (hn y hy)
    · simp [hy]
  rw [e1, e2] at key
  rw [cpr, cpr, div_le_div_iff₀ (h.pos _ _) (h.pos _ _), pr_split μ hx n, pr_split μ hx n']
  nlinarith

/-- **Monotone conditional means**: the conditional mean of an increasing function of finitely many
spins increases with the given spins. -/
theorem cex_mono_left (h : FKGLaw μ) {f : (S → Bool) → ℝ} (hf : Monotone f) {A : Finset S}
    (hA : DependsOn f (A : Set S)) {N : Finset S} {n n' : S → Bool}
    (hn : ∀ x ∈ N, n x ≤ n' x) : cex μ N n f ≤ cex μ N n' f := by
  have := h.prob
  have hint := integrable_of_dependsOn μ hA
  generalize hk : (A \ N).card = k
  induction k generalizing N n n' with
  | zero =>
    have hAN : A ⊆ N := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)
    have hd := dependsOn_mono hAN hA
    rw [h.cex_of_dependsOn N n hd, h.cex_of_dependsOn N n' hd]
    have e : f n = f (N.piecewise n n') := hd fun x hx => by
      simp [Finset.mem_coe.1 hx]
    rw [e]
    refine hf fun x => ?_
    by_cases hx : x ∈ N
    · simpa [hx] using hn x hx
    · simp [hx]
  | succ k ih =>
    obtain ⟨x, hx⟩ : (A \ N).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hxA, hxN⟩ := Finset.mem_sdiff.1 hx
    have hk' : (A \ (N ∪ {x})).card = k := by
      have : A \ (N ∪ {x}) = (A \ N).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hx, hk]; rfl
    rw [h.cex_split hxN n hint, h.cex_split hxN n' hint]
    have hp := h.cpr_single_mono hxN hn
    have hp0 := h.cpr_pos N n {x} fun _ => true
    have hp1 := h.cpr_le_one N n {x} fun _ => true
    have ha : cex μ (N ∪ {x}) (N.piecewise n fun _ => true) f ≤
        cex μ (N ∪ {x}) (N.piecewise n' fun _ => true) f :=
      ih (fun y _ => by by_cases hy : y ∈ N <;> simp [hy, hn]) hk'
    have hb : cex μ (N ∪ {x}) (N.piecewise n fun _ => false) f ≤
        cex μ (N ∪ {x}) (N.piecewise n' fun _ => false) f :=
      ih (fun y _ => by by_cases hy : y ∈ N <;> simp [hy, hn]) hk'
    have hab : cex μ (N ∪ {x}) (N.piecewise n' fun _ => false) f ≤
        cex μ (N ∪ {x}) (N.piecewise n' fun _ => true) f :=
      ih (fun y _ => by by_cases hy : y ∈ N <;> simp [hy]) hk'
    nlinarith [mul_le_mul_of_nonneg_left ha hp0.le,
      mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hp1), mul_nonneg (sub_nonneg.2 hp)
        (sub_nonneg.2 hab)]

/-- The conditional mean of a decreasing function decreases with the given spins. -/
theorem cex_anti_left (h : FKGLaw μ) {f : (S → Bool) → ℝ} (hf : Antitone f) {A : Finset S}
    (hA : DependsOn f (A : Set S)) {N : Finset S} {n n' : S → Bool}
    (hn : ∀ x ∈ N, n x ≤ n' x) : cex μ N n' f ≤ cex μ N n f := by
  have := h.cex_mono_left (f := fun σ => -f σ) (fun _ _ hσ => neg_le_neg (hf hσ))
    (dependsOn_op (fun t => -t) hA) hn
  rw [h.cex_neg, h.cex_neg] at this
  exact neg_le_neg_iff.1 this

/-- The conditional mean of an increasing function of finitely many spins, as a function of the
given configuration, is increasing. -/
theorem monotone_cex (h : FKGLaw μ) {f : (S → Bool) → ℝ} (hf : Monotone f) {A : Finset S}
    (hA : DependsOn f (A : Set S)) (N : Finset S) : Monotone fun σ => cex μ N σ f :=
  fun _ _ hσ => h.cex_mono_left hf hA fun x _ => hσ x

/-- **Positive association**: increasing functions of finitely many spins are positively
correlated under every conditional law. -/
theorem association (h : FKGLaw μ) {f g : (S → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g)
    {A B : Finset S} (hA : DependsOn f (A : Set S)) (hB : DependsOn g (B : Set S))
    (N : Finset S) (n : S → Bool) :
    cex μ N n f * cex μ N n g ≤ cex μ N n fun σ => f σ * g σ := by
  have := h.prob
  replace hA := dependsOn_mono (Finset.subset_union_left (s₂ := B)) hA
  replace hB := dependsOn_mono (Finset.subset_union_right (s₁ := A)) hB
  generalize A ∪ B = C at hA hB
  have hfg := dependsOn_op₂ (fun s t => s * t) hA hB
  generalize hk : (C \ N).card = k
  induction k generalizing N n with
  | zero =>
    have hCN : C ⊆ N := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk)
    rw [h.cex_of_dependsOn N n (dependsOn_mono hCN hA), h.cex_of_dependsOn N n
      (dependsOn_mono hCN hB), h.cex_of_dependsOn N n (dependsOn_mono hCN hfg)]
  | succ k ih =>
    obtain ⟨x, hx⟩ : (C \ N).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨hxC, hxN⟩ := Finset.mem_sdiff.1 hx
    have hk' : (C \ (N ∪ {x})).card = k := by
      have : C \ (N ∪ {x}) = (C \ N).erase x := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hx, hk]; rfl
    rw [h.cex_split hxN n (integrable_of_dependsOn μ hA),
      h.cex_split hxN n (integrable_of_dependsOn μ hB),
      h.cex_split hxN n (integrable_of_dependsOn μ hfg)]
    have hp0 := h.cpr_pos N n {x} fun _ => true
    have hp1 := h.cpr_le_one N n {x} fun _ => true
    have ht := ih (N ∪ {x}) (N.piecewise n fun _ => true) hk'
    have hff := ih (N ∪ {x}) (N.piecewise n fun _ => false) hk'
    have hle : ∀ y ∈ N ∪ {x}, N.piecewise n (fun _ => false) y ≤ N.piecewise n (fun _ => true) y :=
      fun y _ => by by_cases hy : y ∈ N <;> simp [hy]
    have hf1 := h.cex_mono_left hf hA hle
    have hg1 := h.cex_mono_left hg hB hle
    generalize cpr μ N n {x} (fun _ => true) = p at *
    generalize cex μ (N ∪ {x}) (N.piecewise n fun _ => true) f = a1 at *
    generalize cex μ (N ∪ {x}) (N.piecewise n fun _ => true) g = a2 at *
    generalize cex μ (N ∪ {x}) (N.piecewise n fun _ => false) f = b1 at *
    generalize cex μ (N ∪ {x}) (N.piecewise n fun _ => false) g = b2 at *
    have h3 := mul_nonneg (mul_nonneg hp0.le (sub_nonneg.2 hp1))
      (mul_nonneg (sub_nonneg.2 hf1) (sub_nonneg.2 hg1))
    have h4 := mul_le_mul_of_nonneg_left ht hp0.le
    have h5 := mul_le_mul_of_nonneg_left hff (sub_nonneg.2 hp1)
    nlinarith

/-- Conditioning on more `+` spins raises the conditional mean of an increasing function. -/
theorem cex_le_cex_true (h : FKGLaw μ) {f : (S → Bool) → ℝ} (hf : Monotone f) {A : Finset S}
    (hA : DependsOn f (A : Set S)) (N : Finset S) (n : S → Bool) (B : Finset S) :
    cex μ N n f ≤ cex μ (N ∪ B) (N.piecewise n fun _ => true) f := by
  have := h.prob
  rw [← h.cex_tower N n B (integrable_of_dependsOn μ hA)]
  conv_rhs => rw [← h.cex_const N n (cex μ (N ∪ B) (N.piecewise n fun _ => true) f)]
  refine h.cex_le_cex (dependsOn_cex μ (N ∪ B) f) (fun _ _ _ => rfl) fun σ hσ => ?_
  refine h.cex_mono_left hf hA fun x _ => ?_
  by_cases hx : x ∈ N
  · simp [hx, hσ x hx]
  · simp [hx]

/-- Conditioning on more `-` spins lowers the conditional mean of an increasing function. -/
theorem cex_false_le_cex (h : FKGLaw μ) {f : (S → Bool) → ℝ} (hf : Monotone f) {A : Finset S}
    (hA : DependsOn f (A : Set S)) (N : Finset S) (n : S → Bool) (B : Finset S) :
    cex μ (N ∪ B) (N.piecewise n fun _ => false) f ≤ cex μ N n f := by
  have := h.prob
  rw [← h.cex_tower N n B (integrable_of_dependsOn μ hA)]
  conv_lhs => rw [← h.cex_const N n (cex μ (N ∪ B) (N.piecewise n fun _ => false) f)]
  refine h.cex_le_cex (fun _ _ _ => rfl) (dependsOn_cex μ (N ∪ B) f) fun σ hσ => ?_
  refine h.cex_mono_left hf hA fun x _ => ?_
  by_cases hx : x ∈ N
  · simp [hx, hσ x hx]
  · simp [hx]

omit [DecidableEq S] in
theorem monotone_indicator_true (B : Finset S) :
    Monotone ((cyl B fun _ => true).indicator fun _ => (1 : ℝ)) := by
  intro σ τ hστ
  by_cases hσ : σ ∈ cyl B fun _ => true
  · have hτ : τ ∈ cyl B fun _ => true := fun x hx =>
      Bool.eq_true_of_true_le (by simpa [hσ x hx] using hστ x)
    rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hτ]
  · rw [Set.indicator_of_notMem hσ]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

omit [DecidableEq S] in
theorem antitone_indicator_false (B : Finset S) :
    Antitone ((cyl B fun _ => false).indicator fun _ => (1 : ℝ)) := by
  intro σ τ hστ
  by_cases hτ : τ ∈ cyl B fun _ => false
  · have hσ : σ ∈ cyl B fun _ => false := fun x hx =>
      Bool.eq_false_of_le_false (by simpa [hτ x hx] using hστ x)
    rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hτ]
  · rw [Set.indicator_of_notMem hτ]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The probability of `+` on a finite set increases with the given spins. -/
theorem cpr_true_mono (h : FKGLaw μ) {N : Finset S} {n n' : S → Bool}
    (hn : ∀ x ∈ N, n x ≤ n' x) (B : Finset S) :
    cpr μ N n B (fun _ => true) ≤ cpr μ N n' B (fun _ => true) := by
  rw [h.cpr_eq_cex, h.cpr_eq_cex]
  exact h.cex_mono_left (monotone_indicator_true _) (dependsOn_indicator_cyl _ _) hn

/-- The probability of `-` on a finite set decreases with the given spins. -/
theorem cpr_false_anti (h : FKGLaw μ) {N : Finset S} {n n' : S → Bool}
    (hn : ∀ x ∈ N, n x ≤ n' x) (B : Finset S) :
    cpr μ N n' B (fun _ => false) ≤ cpr μ N n B (fun _ => false) := by
  rw [h.cpr_eq_cex, h.cpr_eq_cex]
  exact h.cex_anti_left (antitone_indicator_false _) (dependsOn_indicator_cyl _ _) hn

end FKGLaw

end IsingParticleCounting
