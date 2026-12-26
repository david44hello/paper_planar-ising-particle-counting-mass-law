-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGAssociation

@[expose] public section

/-!
# The pin inequality

Reveal the spins on a finite set `P`, then those on a finite set `b`. For an increasing function `F`
of finitely many spins, `osc μ P b F σ` is the largest minus the smallest value of the conditional
mean of `F` given the spins on `P ∪ b`, when the spins on `P` agree with `σ`. The pin inequality
bounds the mean of this oscillation by the difference of the conditional means of `F` given `+` on
`b` alone and given `-` on `b` alone. The set `P` is arbitrary, so for a sequence `b 0, b 1, …` of
finite sets one takes `P = (Finset.range j).biUnion b` and `b j`.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

/-- The conditional mean of `F` given `σ` on `P` and `+` on the rest of `b`, minus the one given `σ`
on `P` and `-` on the rest of `b`. -/
noncomputable def osc (μ : Measure (S → Bool)) (P b : Finset S) (F : (S → Bool) → ℝ)
    (σ : S → Bool) : ℝ :=
  cex μ (P ∪ b) (P.piecewise σ fun _ => true) F - cex μ (P ∪ b) (P.piecewise σ fun _ => false) F

theorem dependsOn_osc (μ : Measure (S → Bool)) (P b : Finset S) (F : (S → Bool) → ℝ) :
    DependsOn (osc μ P b F) (P : Set S) := by
  intro σ τ hστ
  have e : ∀ c : Bool, ∀ x ∈ P ∪ b,
      P.piecewise σ (fun _ => c) x = P.piecewise τ (fun _ => c) x := by
    intro c x _
    by_cases hx : x ∈ P
    · simp [hx, hστ x hx]
    · simp [hx]
  rw [osc, osc, cex_congr_left μ (e true), cex_congr_left μ (e false)]

namespace FKGLaw

variable {μ : Measure (S → Bool)} {F : (S → Bool) → ℝ} {A : Finset S}

/-- `osc` bounds the difference of the conditional means for any two assignments on `P ∪ b` that
agree with `σ` on `P`. Both extreme values are attained, by definition of `osc`. -/
theorem abs_sub_le_osc (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    {P b : Finset S} {σ ξ ξ' : S → Bool} (hξ : ∀ x ∈ P, ξ x = σ x) (hξ' : ∀ x ∈ P, ξ' x = σ x) :
    |cex μ (P ∪ b) ξ F - cex μ (P ∪ b) ξ' F| ≤ osc μ P b F σ := by
  have up : ∀ χ : S → Bool, (∀ x ∈ P, χ x = σ x) →
      cex μ (P ∪ b) χ F ≤ cex μ (P ∪ b) (P.piecewise σ fun _ => true) F := by
    intro χ hχ
    refine h.cex_mono_left hF hA fun x _ => ?_
    by_cases hx : x ∈ P
    · simp [hx, hχ x hx]
    · simp [hx]
  have low : ∀ χ : S → Bool, (∀ x ∈ P, χ x = σ x) →
      cex μ (P ∪ b) (P.piecewise σ fun _ => false) F ≤ cex μ (P ∪ b) χ F := by
    intro χ hχ
    refine h.cex_mono_left hF hA fun x _ => ?_
    by_cases hx : x ∈ P
    · simp [hx, hχ x hx]
    · simp [hx]
  have h1 := up ξ hξ
  have h2 := up ξ' hξ'
  have h3 := low ξ hξ
  have h4 := low ξ' hξ'
  rw [abs_le, osc]
  constructor <;> linarith

theorem osc_nonneg (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    (P b : Finset S) (σ : S → Bool) : 0 ≤ osc μ P b F σ :=
  (abs_nonneg _).trans (h.abs_sub_le_osc hF hA (ξ := σ) (ξ' := σ) (fun _ _ => rfl) fun _ _ => rfl)

/-- Revealing the spins on `b` changes the conditional mean by at most the oscillation. -/
theorem abs_increment_le_osc (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    (P b : Finset S) (σ : S → Bool) :
    |cex μ (P ∪ b) σ F - cex μ P σ F| ≤ osc μ P b F σ := by
  have h1 := h.cex_le_cex_true hF hA P σ b
  have h2 := h.cex_false_le_cex hF hA P σ b
  have h3 : cex μ (P ∪ b) σ F ≤ cex μ (P ∪ b) (P.piecewise σ fun _ => true) F :=
    h.cex_mono_left hF hA fun x _ => by by_cases hx : x ∈ P <;> simp [hx]
  have h4 : cex μ (P ∪ b) (P.piecewise σ fun _ => false) F ≤ cex μ (P ∪ b) σ F :=
    h.cex_mono_left hF hA fun x _ => by by_cases hx : x ∈ P <;> simp [hx]
  rw [abs_le, osc]
  constructor <;> linarith

/-- **Pin inequality** for the conditional law given `n` on `N`: the mean oscillation, when the spins
on `b` are revealed after those on `P`, is at most the difference of the conditional means given `+`
and given `-` on `b`. -/
theorem pin_inequality (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    (N : Finset S) (n : S → Bool) (P b : Finset S) :
    cex μ N n (osc μ (N ∪ P) b F) ≤
      cex μ (N ∪ b) (N.piecewise n fun _ => true) F -
        cex μ (N ∪ b) (N.piecewise n fun _ => false) F := by
  have := h.prob
  let G : Bool → (S → Bool) → ℝ := fun c σ =>
    cex μ ((N ∪ P) ∪ b) ((N ∪ P).piecewise σ fun _ => c) F
  have hGd : ∀ c, DependsOn (G c) ((N ∪ P : Finset S) : Set S) := by
    intro c σ τ hστ
    refine cex_congr_left μ (fun x _ => ?_) F
    by_cases hx : x ∈ N ∪ P
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hx, hστ x hx]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hx]
  have hGm : ∀ c, Monotone (G c) := by
    intro c σ τ hστ
    refine h.cex_mono_left hF hA fun x _ => ?_
    by_cases hx : x ∈ N ∪ P
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hx]
      exact hστ x
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hx]
  have hGt : ∀ c, cex μ (N ∪ b) (N.piecewise n fun _ => c) (G c) =
      cex μ (N ∪ b) (N.piecewise n fun _ => c) F := by
    intro c
    rw [← h.cex_tower (N ∪ b) _ P (integrable_of_dependsOn μ hA)]
    refine h.cex_congr_fun fun σ hσ => ?_
    have hs : (N ∪ P) ∪ b = (N ∪ b) ∪ P := Finset.union_right_comm _ _ _
    simp only [G, hs]
    refine cex_congr_left μ (fun x hx => ?_) F
    by_cases hxP : x ∈ N ∪ P
    · rw [Finset.piecewise_eq_of_mem _ _ _ hxP]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hxP]
      have hxN : x ∉ N := fun hc => hxP (Finset.mem_union_left _ hc)
      have hxb : x ∈ N ∪ b := (Finset.mem_union.1 hx).resolve_right fun hc =>
        hxP (Finset.mem_union_right _ hc)
      rw [hσ x hxb, Finset.piecewise_eq_of_notMem _ _ _ hxN]
  have h1 := h.cex_le_cex_true (hGm true) (hGd true) N n b
  have h2 := h.cex_false_le_cex (hGm false) (hGd false) N n b
  rw [hGt] at h1 h2
  have h3 : cex μ N n (osc μ (N ∪ P) b F) = cex μ N n (G true) - cex μ N n (G false) :=
    h.cex_sub N n (hGd true) (hGd false)
  rw [h3]
  linarith

/-- The mean absolute change of the conditional mean of an increasing function, when the spins on `b`
are revealed after those on `P`. -/
theorem mean_abs_increment_le (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    (N : Finset S) (n : S → Bool) (P b : Finset S) :
    cex μ N n (fun σ => |cex μ (N ∪ (P ∪ b)) σ F - cex μ (N ∪ P) σ F|) ≤
      cex μ (N ∪ b) (N.piecewise n fun _ => true) F -
        cex μ (N ∪ b) (N.piecewise n fun _ => false) F := by
  refine le_trans ?_ (h.pin_inequality hF hA N n P b)
  have hs : N ∪ P ⊆ N ∪ (P ∪ b) := Finset.union_subset_union_right Finset.subset_union_left
  refine h.cex_le_cex (A := N ∪ (P ∪ b)) ?_ (dependsOn_mono hs (dependsOn_osc μ _ b F)) ?_
  · exact dependsOn_op₂ (fun s t => |s - t|) (dependsOn_cex μ _ F)
      (dependsOn_mono hs (dependsOn_cex μ _ F))
  · intro σ _
    rw [← Finset.union_assoc]
    exact h.abs_increment_le_osc hF hA (N ∪ P) b σ

/-- **Increments of conditional probabilities**, for the conditional law given `n` on `N`: `C` is a
finite set off `P` and `b` that gets the constant sign `e`. -/
theorem sum_increments_cond (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {P b C : Finset S}
    (hP : Disjoint C P) (hb : Disjoint C b) (e : Bool) :
    cex μ N n (fun σ => |cpr μ (N ∪ (P ∪ b)) σ C (fun _ => e) / cpr μ N n C (fun _ => e) -
        cpr μ (N ∪ P) σ C (fun _ => e) / cpr μ N n C (fun _ => e)|) ≤
      |cpr μ (N ∪ b) (N.piecewise n fun _ => true) C (fun _ => e) -
        cpr μ (N ∪ b) (N.piecewise n fun _ => false) C (fun _ => e)| /
        cpr μ N n C (fun _ => e) := by
  have hp := h.cpr_pos N n C fun _ => e
  -- the conditional probabilities are conditional means of one fixed indicator
  have hc : ∀ (Q : Finset S) (σ : S → Bool), Disjoint C Q → cpr μ (N ∪ Q) σ C (fun _ => e) =
      cex μ (N ∪ Q) σ ((cyl (C \ N) fun _ => e).indicator fun _ => 1) := by
    intro Q σ hQ
    have : C \ (N ∪ Q) = C \ N := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, Finset.disjoint_left.1 hQ hx.1⟩⟩
    rw [h.cpr_eq_cex, this]
  have hPb : Disjoint C (P ∪ b) := Finset.disjoint_union_right.2 ⟨hP, hb⟩
  simp only [hc _ _ hPb, hc _ _ hP, hc _ _ hb]
  simp only [← sub_div, abs_div, abs_of_pos hp]
  have hdiv : ∀ f : (S → Bool) → ℝ, cex μ N n (fun σ => f σ / cpr μ N n C fun _ => e) =
      cex μ N n f / cpr μ N n C fun _ => e := by
    intro f
    simp only [div_eq_inv_mul]
    exact h.cex_const_mul N n _ f
  rw [hdiv]
  refine div_le_div_of_nonneg_right ?_ hp.le
  have hd := dependsOn_indicator_cyl (C \ N) fun _ => e
  cases e
  · have hm : Monotone fun σ => -(cyl (C \ N) fun _ => false).indicator (fun _ => (1 : ℝ)) σ :=
      fun _ _ hσ => neg_le_neg (antitone_indicator_false _ hσ)
    have := h.mean_abs_increment_le hm (dependsOn_op (fun t => -t) hd) N n P b
    simp only [h.cex_neg] at this
    refine le_trans (le_of_eq ?_) (this.trans ?_)
    · refine congrArg _ (funext fun σ => ?_)
      rw [← abs_neg]; congr 1; ring
    · refine le_trans (le_of_eq ?_) (neg_le_abs _)
      ring
  · exact (h.mean_abs_increment_le (monotone_indicator_true _) hd N n P b).trans (le_abs_self _)

/-! ### The same without conditioning -/

omit [DecidableEq S] in
theorem cex_empty (h : FKGLaw μ) (n : S → Bool) (f : (S → Bool) → ℝ) :
    cex μ ∅ n f = ∫ σ, f σ ∂μ := by
  have := h.prob
  rw [cex, pr_empty, div_one]
  simp [cyl]

theorem cpr_empty (h : FKGLaw μ) (n : S → Bool) (B : Finset S) (ξ : S → Bool) :
    cpr μ ∅ n B ξ = pr μ B ξ := by
  have := h.prob
  rw [cpr, pr_empty, div_one, Finset.empty_union, Finset.piecewise_empty]

/-- **Pin inequality**: the mean oscillation, when the spins on `b` are revealed after those on `P`,
is at most the difference of the conditional means given `+` and given `-` on `b`. -/
theorem pin_inequality_integral (h : FKGLaw μ) (hF : Monotone F) (hA : DependsOn F (A : Set S))
    (P b : Finset S) :
    ∫ σ, osc μ P b F σ ∂μ ≤ cex μ b (fun _ => true) F - cex μ b (fun _ => false) F := by
  have := h.pin_inequality hF hA ∅ (fun _ => true) P b
  rwa [h.cex_empty, Finset.empty_union, Finset.empty_union, Finset.piecewise_empty,
    Finset.piecewise_empty] at this

/-- **Increments of conditional probabilities**: `C` is a finite set off `P` and `b` that gets the
constant sign `e`. -/
theorem sum_increments (h : FKGLaw μ) {P b C : Finset S} (hP : Disjoint C P) (hb : Disjoint C b)
    (e : Bool) :
    ∫ σ, |cpr μ (P ∪ b) σ C (fun _ => e) / pr μ C (fun _ => e) -
        cpr μ P σ C (fun _ => e) / pr μ C (fun _ => e)| ∂μ ≤
      |cpr μ b (fun _ => true) C (fun _ => e) - cpr μ b (fun _ => false) C (fun _ => e)| /
        pr μ C (fun _ => e) := by
  have := h.sum_increments_cond ∅ (fun _ => true) hP hb e
  simpa only [h.cex_empty, h.cpr_empty, Finset.empty_union, Finset.piecewise_empty] using this

/-- The increments along a sequence `b 0, b 1, …` of finite sets off `C`, step `j`. -/
theorem sum_increments_seq (h : FKGLaw μ) {b : ℕ → Finset S} {C : Finset S} (j : ℕ)
    (hb : ∀ i ≤ j, Disjoint C (b i)) (e : Bool) :
    ∫ σ, |cpr μ ((Finset.range (j + 1)).biUnion b) σ C (fun _ => e) / pr μ C (fun _ => e) -
        cpr μ ((Finset.range j).biUnion b) σ C (fun _ => e) / pr μ C (fun _ => e)| ∂μ ≤
      |cpr μ (b j) (fun _ => true) C (fun _ => e) - cpr μ (b j) (fun _ => false) C (fun _ => e)| /
        pr μ C (fun _ => e) := by
  have hs : (Finset.range (j + 1)).biUnion b = (Finset.range j).biUnion b ∪ b j := by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  rw [hs]
  refine h.sum_increments ?_ (hb j le_rfl) e
  exact (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hb i (Finset.mem_range.1 hi).le

end FKGLaw

end IsingParticleCounting
