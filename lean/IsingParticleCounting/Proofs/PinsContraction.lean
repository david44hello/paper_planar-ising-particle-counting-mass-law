-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorMany

@[expose] public section

/-!
# The influence across a separating set contracts

Let `T` separate `B` from `V`, given pins on `N`. If two assignments on `T` change the conditional probability of an assignment on `B`
by at most `L`, two assignments on `V` change it by at most `t L`, where `t` bounds the total variation distance of the two laws
on `T`:
* `FKGLaw.abs_cex_sub_le_of_sum`: `t` is the sum of the cross ratios of the pieces of `T` and `V`,
* `FKGLaw.abs_cex_sub_le_of_Gam_le`: `t = 1 - e^{-C₀}`, if the cross ratio of `T` and `V` is at most `C₀`.

A relative change `η` on every piece of a set gives a bound of its cross ratio (`FKGLaw.Gam_le_of_osc`, `FKGLaw.Gam_biUnion_le_of_osc`).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

omit [DecidableEq S] in
/-- A function whose values differ by at most `L` has its values in an interval of length `L`. -/
theorem exists_interval {f : (S → Bool) → ℝ} {L : ℝ} (hf : ∀ σ τ, |f σ - f τ| ≤ L) : ∃ a, ∀ σ, a ≤ f σ ∧ f σ ≤ a + L := by
  have hb : BddBelow (Set.range f) := by
    refine ⟨f (fun _ => true) - L, ?_⟩
    rintro _ ⟨σ, rfl⟩
    linarith [(abs_le.1 (hf (fun _ => true) σ)).2]
  refine ⟨⨅ σ, f σ, fun σ => ⟨ciInf_le hb σ, ?_⟩⟩
  have : f σ - L ≤ ⨅ τ, f τ := le_ciInf fun τ => by linarith [(abs_le.1 (hf σ τ)).2]
  linarith

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- The conditional probabilities on `B`, given the spins on `V`, are means of those given the spins on a separating set `T`. -/
theorem cpr_eq_cex_of_sep (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V T : Finset S} (hBT : Disjoint B T) (hBV : Disjoint B V)
    (hsep : ∀ σ, pr μ (N ∪ T ∪ B ∪ V) σ * pr μ (N ∪ T) σ = pr μ (N ∪ T ∪ B) σ * pr μ (N ∪ T ∪ V) σ) (ξ ζ : S → Bool) :
    cpr μ (N ∪ V) (N.piecewise n ζ) B ξ =
      cex μ (N ∪ V) (N.piecewise n ζ) fun σ => cpr μ (N ∪ T) (N.piecewise n σ) B ξ := by
  rw [← h.cex_cpr (N ∪ V) (N.piecewise n ζ) hBT ξ]
  refine h.cex_congr_fun fun σ hσ => ?_
  rw [Finset.union_right_comm, h.cpr_eq_of_sep hBV hsep]
  refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
  by_cases hN : x ∈ N
  · have := hσ x (Finset.mem_union_left _ hN)
    simpa [hN] using this
  · simp [hN]

theorem dependsOn_cpr_pins (μ : Measure (S → Bool)) (N T : Finset S) (n : S → Bool) (B : Finset S) (ξ : S → Bool) :
    DependsOn (fun σ => cpr μ (N ∪ T) (N.piecewise n σ) B ξ) (T : Set S) := by
  intro σ τ hστ
  refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
  by_cases hN : x ∈ N
  · simp [hN]
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
    exact hστ x ((Finset.mem_union.1 hx).resolve_left hN)

theorem cex_sub_const (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {f : (S → Bool) → ℝ} {A : Finset S} (hf : DependsOn f (A : Set S))
    (a : ℝ) : cex μ N n (fun σ => f σ - a) = cex μ N n f - a := by
  rw [h.cex_sub N n hf (g := fun _ => a) fun _ _ _ => rfl, h.cex_const]

/-- **Contraction by cross ratios.** If the values of `f`, a function of the spins on the union of the sets `b j`, differ by at most
`L`, two assignments on `V` change its conditional mean by at most `L ∑ Γ_n(b j, V)`. -/
theorem abs_cex_sub_le_of_sum (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (V : Finset S) {ι : Type*} (J : Finset ι) (b : ι → Finset S)
    (hbV : ∀ j ∈ J, Disjoint (b j) V) {f : (S → Bool) → ℝ} (hf : DependsOn f ((J.biUnion b : Finset S) : Set S)) {L G : ℝ}
    (hL : ∀ σ τ, |f σ - f τ| ≤ L) (hG : ∑ j ∈ J, Gam μ N n (b j) V ≤ G) (ζ ζ' : S → Bool) :
    |cex μ (N ∪ V) (N.piecewise n ζ) f - cex μ (N ∪ V) (N.piecewise n ζ') f| ≤ G * L := by
  obtain ⟨a, ha⟩ := exists_interval hL
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL (fun _ => true) fun _ => true)
  rcases hL0.eq_or_lt with h0 | h0
  · have hfa : f = fun _ => a := funext fun σ => le_antisymm (by linarith [(ha σ).2]) (ha σ).1
    rw [hfa, h.cex_const, h.cex_const, ← h0]
    simp
  have hd : ∀ ζ, cex μ (N ∪ V) (N.piecewise n ζ) (fun σ => L⁻¹ * (f σ - a)) = L⁻¹ * (cex μ (N ∪ V) (N.piecewise n ζ) f - a) := by
    intro ζ
    rw [h.cex_const_mul, h.cex_sub_const _ _ hf]
  have key := h.tv_le_sum_finset N n V J b hbV (T := J.biUnion b) (f := fun σ => L⁻¹ * (f σ - a)) subset_rfl
    (dependsOn_op (fun t => L⁻¹ * (t - a)) hf)
    (fun σ => mul_nonneg (inv_nonneg.2 h0.le) (sub_nonneg.2 (ha σ).1))
    (fun σ => by rw [inv_mul_le_iff₀ h0]; linarith [(ha σ).2]) ζ ζ'
  rw [hd, hd, ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0] at key
  calc _ ≤ L * ∑ j ∈ J, Gam μ N n (b j) V := key
    _ ≤ L * G := mul_le_mul_of_nonneg_left hG hL0
    _ = G * L := mul_comm _ _

/-- The law on `T`, given an assignment on `V`, dominates `e^{-Γ}` times the law without `V`. -/
theorem exp_neg_Gam_mul_cex_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {T V : Finset S} (hTV : Disjoint T V)
    {F : (S → Bool) → ℝ} (hF : DependsOn F (T : Set S)) (h0 : ∀ σ, 0 ≤ F σ) (ζ : S → Bool) :
    Real.exp (-Gam μ N n T V) * cex μ N n F ≤ cex μ (N ∪ V) (N.piecewise n ζ) F := by
  rw [h.cex_eq_sum N n T (dependsOn_mono Finset.subset_union_right hF),
    h.cex_eq_sum (N ∪ V) _ T (dependsOn_mono Finset.subset_union_right hF)]
  have hidx : T \ (N ∪ V) = T \ N := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, Finset.disjoint_left.1 hTV hx.1⟩⟩
  rw [hidx, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have hF' : F ((N ∪ V).piecewise (N.piecewise n ζ) ξ) = F (N.piecewise n ξ) := hF fun x hx => by
    have hxV := Finset.disjoint_left.1 hTV hx
    by_cases hN : x ∈ N <;> simp [hN, hxV]
  rw [hF', ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (h0 _)
  have h1 := (h.density_bounds N n hTV ξ ζ).1
  rw [h.cpr_pair N n hTV] at h1
  refine le_of_mul_le_mul_left ?_ (h.cpr_pos N n V ζ)
  linarith

/-- **Contraction by a bounded cross ratio.** If the values of `f`, a function of the spins on `T`, differ by at most `L`, two
assignments on `V` change its conditional mean by at most `(1 - e^{-C₀}) L`. -/
theorem abs_cex_sub_le_of_Gam_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {T V : Finset S} (hTV : Disjoint T V)
    {f : (S → Bool) → ℝ} (hf : DependsOn f (T : Set S)) {L C₀ : ℝ} (hL : ∀ σ τ, |f σ - f τ| ≤ L) (hC : Gam μ N n T V ≤ C₀)
    (ζ ζ' : S → Bool) :
    |cex μ (N ∪ V) (N.piecewise n ζ) f - cex μ (N ∪ V) (N.piecewise n ζ') f| ≤ (1 - Real.exp (-C₀)) * L := by
  obtain ⟨a, ha⟩ := exists_interval hL
  have he : Real.exp (-C₀) ≤ Real.exp (-Gam μ N n T V) := Real.exp_le_exp.2 (by linarith)
  have hda : ∀ a : ℝ, DependsOn (fun _ : S → Bool => a) (T : Set S) := fun a _ _ _ => rfl
  have hM : a ≤ cex μ N n f ∧ cex μ N n f ≤ a + L := by
    have h1 := h.cex_le_cex (N := N) (n := n) (hda a) hf fun σ _ => (ha σ).1
    have h2 := h.cex_le_cex (N := N) (n := n) hf (hda (a + L)) fun σ _ => (ha σ).2
    rw [h.cex_const] at h1 h2
    exact ⟨h1, h2⟩
  have low : ∀ ζ, a + Real.exp (-C₀) * (cex μ N n f - a) ≤ cex μ (N ∪ V) (N.piecewise n ζ) f := by
    intro ζ
    have h1 := h.exp_neg_Gam_mul_cex_le N n hTV (F := fun σ => f σ - a) (dependsOn_op (fun t => t - a) hf)
      (fun σ => sub_nonneg.2 (ha σ).1) ζ
    rw [h.cex_sub_const _ _ hf, h.cex_sub_const _ _ hf] at h1
    have h2 := mul_le_mul_of_nonneg_right he (sub_nonneg.2 hM.1)
    linarith
  have up : ∀ ζ, cex μ (N ∪ V) (N.piecewise n ζ) f ≤ a + L - Real.exp (-C₀) * (a + L - cex μ N n f) := by
    intro ζ
    have h1 := h.exp_neg_Gam_mul_cex_le N n hTV (F := fun σ => a + L - f σ) (dependsOn_op (fun t => a + L - t) hf)
      (fun σ => sub_nonneg.2 (ha σ).2) ζ
    rw [h.cex_sub _ _ (hda (a + L)) hf, h.cex_sub _ _ (hda (a + L)) hf, h.cex_const, h.cex_const] at h1
    have h2 := mul_le_mul_of_nonneg_right he (sub_nonneg.2 hM.2)
    linarith
  rw [abs_le]
  constructor <;> linarith [low ζ, low ζ', up ζ, up ζ']

/-- A conditional probability on `B` changes at most by the factor `e^{C₀}`, when spins on `V` are added. -/
theorem cpr_le_of_Gam_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) {C₀ : ℝ}
    (hC : Gam μ N n B V ≤ C₀) (ξ ζ : S → Bool) :
    cpr μ (N ∪ V) (N.piecewise n ζ) B ξ ≤ Real.exp C₀ * cpr μ N n B ξ := by
  have h1 := (h.density_bounds N n hBV ξ ζ).2
  rw [h.cpr_pair N n hBV] at h1
  have hs := h.cpr_pos N n V ζ
  refine le_of_mul_le_mul_left (h1.trans ?_) hs
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hC) (mul_pos (h.cpr_pos N n B ξ) hs).le
  linarith

theorem le_cpr_of_Gam_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) {C₀ : ℝ}
    (hC : Gam μ N n B V ≤ C₀) (ξ ζ : S → Bool) :
    Real.exp (-C₀) * cpr μ N n B ξ ≤ cpr μ (N ∪ V) (N.piecewise n ζ) B ξ := by
  have h1 := (h.density_bounds N n hBV ξ ζ).1
  rw [h.cpr_pair N n hBV] at h1
  have hs := h.cpr_pos N n V ζ
  refine le_of_mul_le_mul_left (le_trans ?_ h1) hs
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hC)) (mul_pos (h.cpr_pos N n B ξ) hs).le
  linarith

theorem abs_cpr_sub_le_of_Gam_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) {C₀ : ℝ}
    (hC : Gam μ N n B V ≤ C₀) (ξ ζ ζ' : S → Bool) :
    |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ (N ∪ V) (N.piecewise n ζ') B ξ| ≤ Real.exp C₀ * cpr μ N n B ξ := by
  have h1 := h.cpr_le_of_Gam_le N n hBV hC ξ ζ
  have h2 := h.cpr_le_of_Gam_le N n hBV hC ξ ζ'
  have h3 := cpr_nonneg μ (N ∪ V) (N.piecewise n ζ) B ξ
  have h4 := cpr_nonneg μ (N ∪ V) (N.piecewise n ζ') B ξ
  rw [abs_le]
  constructor <;> linarith

/-! ### From relative changes to cross ratios -/

/-- If two assignments on `V` change the conditional probability of `ξ` on `B` by at most `η` times its value without `V`, they
change its logarithm by at most `3 η`. -/
theorem log_cpr_sub_le_of_osc (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) {η : ℝ}
    (hη : η ≤ 1 / 4) (ξ : S → Bool) (hdiff : ∀ ζ ζ', |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ (N ∪ V) (N.piecewise n ζ') B ξ| ≤
      η * cpr μ N n B ξ) (ζ ζ' : S → Bool) :
    Real.log (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ) - Real.log (cpr μ (N ∪ V) (N.piecewise n ζ') B ξ) ≤ 3 * η := by
  have hq := h.cpr_pos N n B ξ
  have hnear : ∀ ζ, |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ N n B ξ| ≤ η * cpr μ N n B ξ := by
    intro ζ
    have hd := dependsOn_cpr_left μ (N ∪ V) B ξ
    have hpt : ∀ σ ∈ cyl N n, cpr μ (N ∪ V) σ B ξ = cpr μ (N ∪ V) (N.piecewise n σ) B ξ := by
      intro σ hσ
      refine cpr_congr μ (fun x _ => ?_) fun _ _ _ => rfl
      by_cases hN : x ∈ N
      · simp [hN, hσ x hN]
      · simp [hN]
    have hc : ∀ r : ℝ, DependsOn (fun _ : S → Bool => r) ((N ∪ V : Finset S) : Set S) := fun _ _ _ _ => rfl
    have h1 := h.cex_le_cex (N := N) (n := n) hd
      (hc (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ + η * cpr μ N n B ξ)) fun σ hσ => by
        rw [hpt σ hσ]; linarith [(abs_le.1 (hdiff σ ζ)).2]
    have h2 := h.cex_le_cex (N := N) (n := n)
      (hc (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - η * cpr μ N n B ξ)) hd fun σ hσ => by
        rw [hpt σ hσ]; linarith [(abs_le.1 (hdiff σ ζ)).1]
    rw [h.cex_cpr N n hBV, h.cex_const] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  exact log_sub_log_le_of_near hq hη (hnear ζ) (hnear ζ')

/-- One piece: a relative change `η` of the conditional probabilities of the constant signs gives `Γ_n(B, V) ≤ 6 η`. -/
theorem Gam_le_of_osc (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) {η : ℝ}
    (hη : η ≤ 1 / 4) (hdiff : ∀ (e : Bool) (ζ ζ' : S → Bool), |cpr μ (N ∪ V) (N.piecewise n ζ) B (fun _ => e) -
      cpr μ (N ∪ V) (N.piecewise n ζ') B fun _ => e| ≤ η * cpr μ N n B fun _ => e) : Gam μ N n B V ≤ 6 * η := by
  rw [h.Gam_eq_cond N n hBV]
  have h1 := h.log_cpr_sub_le_of_osc N n hBV hη (fun _ => true) (hdiff true) (fun _ => true) fun _ => false
  have h2 := h.log_cpr_sub_le_of_osc N n hBV hη (fun _ => false) (hdiff false) (fun _ => false) fun _ => true
  linarith

theorem log_cpr_biUnion_sub_le_of_osc (h : FKGLaw μ) {κ : Type*} (N : Finset S) (n : S → Bool) {V : Finset S} (I : Finset κ)
    (B : κ → Finset S) (hBV : ∀ i ∈ I, Disjoint (B i) V) {η : ℝ} (hη : η ≤ 1 / 4)
    (hdiff : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ i ∈ I, ∀ (e : Bool) (ζ ζ' : S → Bool),
      |cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ) (B i) (fun _ => e) -
        cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ') (B i) fun _ => e| ≤ η * cpr μ (N ∪ N'') n' (B i) fun _ => e)
    (e c c' : Bool) {I' : Finset κ} (hI' : I' ⊆ I) :
    Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => c) (I'.biUnion B) fun _ => e) -
        Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => c') (I'.biUnion B) fun _ => e) ≤ I'.card * (3 * η) := by
  classical
  induction I' using Finset.induction_on with
  | empty =>
    have e0 : ∀ w : S → Bool, cpr μ (N ∪ V) w ∅ (fun _ => e) = 1 := by
      intro w
      rw [cpr, Finset.union_empty,
        pr_congr μ (η := w) fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx, div_self (h.pr_ne_zero _ _)]
    simp [e0]
  | insert i I' hi ih =>
    have hiI : i ∈ I := hI' (Finset.mem_insert_self _ _)
    have hsub : I' ⊆ I := fun x hx => hI' (Finset.mem_insert_of_mem hx)
    set W := I'.biUnion B with hW
    have hWU : W ⊆ I.biUnion B := Finset.biUnion_subset_biUnion_of_subset_left _ hsub
    have hWV : Disjoint W V := (Finset.disjoint_biUnion_left _ _ _).2 fun x hx => hBV x (hsub hx)
    set m : S → Bool := N.piecewise n fun _ => e with hm
    have hmn : ∀ x ∈ N, m x = n x := fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx
    have hstep : ∀ d : Bool, Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => d) (W ∪ B i) fun _ => e) =
        Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => d) W fun _ => e) +
          Real.log (cpr μ (N ∪ W ∪ V) ((N ∪ W).piecewise m fun _ => d) (B i) fun _ => e) := by
      intro d
      rw [h.cpr_union, Real.log_mul (h.cpr_pos _ _ _ _).ne' (h.cpr_pos _ _ _ _).ne', Finset.union_right_comm N V W]
      congr 2
      refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
      by_cases hN : x ∈ N
      · simp [hm, hN]
      · by_cases hxW : x ∈ W
        · simp [hm, hN, hxW, Finset.disjoint_left.1 hWV hxW]
        · have hxV : x ∈ V := by simpa [hN, hxW] using hx
          simp [hN, hxW, hxV]
    have h1 := h.log_cpr_sub_le_of_osc (N ∪ W) m (hBV i hiI) hη (fun _ => e) (hdiff W hWU m hmn i hiI e) (fun _ => c) fun _ => c'
    have h2 := ih hsub
    rw [Finset.biUnion_insert, Finset.union_comm (B i), ← hW, hstep, hstep, Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-- Several pieces, revealed one after the other: relative changes at most `η`, for all pins on `N` and on a part of the union, give
`Γ_n(⋃ B i, V) ≤ 6 |I| η`. -/
theorem Gam_biUnion_le_of_osc (h : FKGLaw μ) {κ : Type*} (N : Finset S) (n : S → Bool) {V : Finset S} (I : Finset κ)
    (B : κ → Finset S) (hBV : ∀ i ∈ I, Disjoint (B i) V) {η : ℝ} (hη : η ≤ 1 / 4)
    (hdiff : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ i ∈ I, ∀ (e : Bool) (ζ ζ' : S → Bool),
      |cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ) (B i) (fun _ => e) -
        cpr μ (N ∪ N'' ∪ V) ((N ∪ N'').piecewise n' ζ') (B i) fun _ => e| ≤ η * cpr μ (N ∪ N'') n' (B i) fun _ => e) :
    Gam μ N n (I.biUnion B) V ≤ 6 * I.card * η := by
  rw [h.Gam_eq_cond N n ((Finset.disjoint_biUnion_left _ _ _).2 hBV)]
  have key := fun e c c' : Bool => h.log_cpr_biUnion_sub_le_of_osc N n I B hBV hη hdiff e c c' subset_rfl
  have h1 := key true true false
  have h2 := key false false true
  linarith

/-! ### Pins beyond a separating set -/

/-- Pins on a set `E` off `B` can be moved to the second set. -/
theorem Gam_union_le (h : FKGLaw μ) (N E : Finset S) (n : S → Bool) {B : Finset S} (V : Finset S) (hBE : Disjoint B E) :
    Gam μ (N ∪ E) n B V ≤ Gam μ N n B (E ∪ V) := by
  have h0 := h.pos N n
  have h1 := h.pos (N ∪ E) n
  have e : ∀ b c : Bool, Real.log (cpr μ (N ∪ E) n (B ∪ V) (two B b c)) =
      Real.log (cpr μ N n (B ∪ (E ∪ V)) (B.piecewise (fun _ => b) (E.piecewise n fun _ => c))) + Real.log (pr μ N n) -
        Real.log (pr μ (N ∪ E) n) := by
    intro b c
    rw [← Real.log_mul (h.cpr_pos _ _ _ _).ne' h0.ne', ← Real.log_div (mul_pos (h.cpr_pos _ _ _ _) h0).ne' h1.ne', cpr, cpr,
      div_mul_cancel₀ _ h0.ne', Finset.union_assoc N E, Finset.union_left_comm E B V]
    congr 2
    refine pr_congr μ fun x _ => ?_
    by_cases hN : x ∈ N
    · simp [hN]
    · by_cases hB : x ∈ B
      · simp [two, hN, hB, Finset.disjoint_left.1 hBE hB]
      · by_cases hE : x ∈ E <;> simp [two, hN, hB, hE]
  have key := h.log_cross_le N n B (E ∪ V) (fun _ => true) (fun _ => false) (E.piecewise n fun _ => true)
    (E.piecewise n fun _ => false)
  rw [h.Gam_eq, e, e, e, e]
  linarith

end FKGLaw

/-- **The Markov property for cross ratios.** Let every bond that leaves the region `Q` end in the set `bd` outside of `Q`. For a set
`B` in `Q` and a set `W` outside, pins `E` outside of `Q` do not matter: the cross ratio is at most the one of `B` and `bd`, with the
other pins only. -/
theorem FKGLaw.Gam_le_boundary {μ : Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {Q : Set Site} (P E : Finset Site) (n : Config)
    {B bd W : Finset Site} (hB : ∀ x ∈ B, x ∈ Q) (hE : ∀ x ∈ E, x ∉ Q) (hW : ∀ x ∈ W, x ∉ Q) (hbd : ∀ x ∈ bd, x ∉ Q)
    (hedge : ∀ x y, Adj x y → x ∈ Q → y ∉ Q → y ∈ bd) : Gam μ (P ∪ E) n B W ≤ Gam μ P n B bd := by
  have hdis : ∀ X : Finset Site, (∀ x ∈ X, x ∉ Q) → Disjoint B X := fun X hX =>
    Finset.disjoint_left.2 fun x hx hxX => hX x hxX (hB x hx)
  have hEW : ∀ x ∈ E ∪ W, x ∉ Q := fun x hx => (Finset.mem_union.1 hx).elim (hE x) (hW x)
  have hall : ∀ x ∈ bd ∪ (E ∪ W), x ∉ Q := fun x hx => (Finset.mem_union.1 hx).elim (hbd x) (hEW x)
  refine (h.Gam_union_le P E n W (hdis E hE)).trans
    ((h.Gam_mono_right P n (hdis _ hall) Finset.subset_union_right).trans (le_of_eq ?_))
  have e : ∀ c b : Bool, cpr μ (P ∪ (bd ∪ (E ∪ W))) (P.piecewise n fun _ => c) B (fun _ => b) =
      cpr μ (P ∪ bd) (P.piecewise n fun _ => c) B fun _ => b := by
    intro c b
    rw [← Finset.union_assoc]
    exact h.cpr_eq_of_sep (hdis _ hEW) (hM Q (P ∪ bd) B (E ∪ W) hB hEW fun x y hxy hx hy =>
      Or.inr (Finset.mem_union_right _ (hedge x y hxy hx hy))) _ _
  rw [h.Gam_eq_cond P n (hdis _ hall), h.Gam_eq_cond P n (hdis _ hbd)]
  simp only [e]

end IsingParticleCounting
