-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.LocalMix
public import IsingParticleCounting.Proofs.FKGPin
public import IsingParticleCounting.Proofs.FKGTotalVariation

@[expose] public section

/-!
# Cross ratios across a separating set, with pins

* `FKGLaw.Gam_pin_le`: pins can be moved to the second set.
* `FKGLaw.abs_cpr_sub_le_of_separator`: if the spins on a set `T`, together with the pins, separate `B` from `V`, then an
  assignment on `V` changes the conditional probabilities on `B` by a small relative error.
* `FKGLaw.Gam_le_of_separator`: the same for a union of pieces, which are revealed one after the other.
* `FKGLaw.Gam_le_of_region`: the same for a law with the Markov property and a separating set of lattice sites.
* `FKGLaw.gam_le_of_patchRatio`: the bound of `Gam` with pins from the ratio bound for constant signs without pins.
-/

open MeasureTheory

namespace IsingParticleCounting

/-- Two numbers that are close to `q > 0` have close logarithms. -/
theorem log_sub_log_le_of_near {q a b ε : ℝ} (hq : 0 < q) (hε : ε ≤ 1 / 4) (ha : |a - q| ≤ ε * q)
    (hb : |b - q| ≤ ε * q) : Real.log a - Real.log b ≤ 3 * ε := by
  have h0 : 0 ≤ ε := by
    by_contra hc
    have := (abs_nonneg _).trans ha
    nlinarith
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, _⟩ := abs_le.1 hb
  have hεq : ε * q ≤ 1 / 4 * q := mul_le_mul_of_nonneg_right hε hq.le
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  rw [← Real.log_div hapos.ne' hbpos.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hapos hbpos)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hbpos]
  have h1 : (3 * ε + 1) * (q - ε * q) ≤ (3 * ε + 1) * b :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ ε * (1 / 4 - ε) * q := mul_nonneg (mul_nonneg h0 (by linarith)) hq.le
  nlinarith [mul_nonneg h0 hq.le]

variable {S : Type*} [DecidableEq S]

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- The chain rule for assignments on two disjoint sets. -/
theorem cpr_pair (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) (ξ ζ : S → Bool) :
    cpr μ N n (B ∪ V) (B.piecewise ξ ζ) = cpr μ N n V ζ * cpr μ (N ∪ V) (N.piecewise n ζ) B ξ := by
  have hV : ∀ x ∈ V, B.piecewise ξ ζ x = ζ x := fun x hx =>
    Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hBV hx)
  rw [Finset.union_comm, h.cpr_union]
  congr 1
  · exact cpr_congr μ (fun _ _ => rfl) fun x hx _ => hV x hx
  · refine cpr_congr μ (fun x hx => ?_) fun x hx _ => Finset.piecewise_eq_of_mem _ _ _ hx
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      exact hV x ((Finset.mem_union.1 hx).resolve_left hN)

/-- `Gam` in terms of the conditional probabilities on `B`, given constant signs on `V`. -/
theorem Gam_eq_cond (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (hBV : Disjoint B V) :
    Gam μ N n B V =
      (Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => true) B fun _ => true) -
        Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => false) B fun _ => true)) +
      (Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => false) B fun _ => false) -
        Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => true) B fun _ => false)) := by
  have e : ∀ b c : Bool, Real.log (cpr μ N n (B ∪ V) (two B b c)) = Real.log (cpr μ N n V fun _ => c) +
      Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => c) B fun _ => b) := by
    intro b c
    rw [two, h.cpr_pair N n hBV, Real.log_mul (h.cpr_pos _ _ _ _).ne' (h.cpr_pos _ _ _ _).ne']
  rw [h.Gam_eq, e, e, e, e]
  ring

/-- Pins off the first set can be moved to the second set. -/
theorem Gam_pin_le (h : FKGLaw μ) (N : Finset S) (n m : S → Bool) {B : Finset S} (V : Finset S) (hBN : Disjoint B N) :
    Gam μ N n B V ≤ Gam μ ∅ m B (N ∪ V) := by
  have hN := h.pos N n
  have e : ∀ b c : Bool, Real.log (cpr μ N n (B ∪ V) (two B b c)) =
      Real.log (cpr μ ∅ m (B ∪ (N ∪ V)) (B.piecewise (fun _ => b) (N.piecewise n fun _ => c))) - Real.log (pr μ N n) := by
    intro b c
    rw [h.cpr_empty, ← Real.log_div (h.pos _ _).ne' hN.ne', cpr, Finset.union_left_comm]
    congr 2
    refine pr_congr μ fun x _ => ?_
    by_cases hB : x ∈ B
    · simp [two, hB, Finset.disjoint_left.1 hBN hB]
    · by_cases hx : x ∈ N <;> simp [two, hB, hx]
  have key := h.log_cross_le ∅ m B (N ∪ V) (fun _ => true) (fun _ => false) (N.piecewise n fun _ => true)
    (N.piecewise n fun _ => false)
  rw [h.Gam_eq, e, e, e, e]
  linarith

/-- The Markov property in terms of conditional probabilities. -/
theorem cpr_eq_of_sep (h : FKGLaw μ) {T B V : Finset S} (hBV : Disjoint B V)
    (hsep : ∀ σ, pr μ (T ∪ B ∪ V) σ * pr μ T σ = pr μ (T ∪ B) σ * pr μ (T ∪ V) σ) (σ ξ : S → Bool) :
    cpr μ (T ∪ V) σ B ξ = cpr μ T σ B ξ := by
  have key := hsep ((T ∪ V).piecewise σ ξ)
  have e1 : pr μ T ((T ∪ V).piecewise σ ξ) = pr μ T σ :=
    pr_congr μ fun x hx => Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_union_left _ hx)
  have e2 : pr μ (T ∪ V) ((T ∪ V).piecewise σ ξ) = pr μ (T ∪ V) σ :=
    pr_congr μ fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx
  have e3 : pr μ (T ∪ B) ((T ∪ V).piecewise σ ξ) = pr μ (T ∪ B) (T.piecewise σ ξ) := by
    refine pr_congr μ fun x hx => ?_
    by_cases hT : x ∈ T
    · simp [hT]
    · have hV := Finset.disjoint_left.1 hBV ((Finset.mem_union.1 hx).resolve_left hT)
      simp [hT, hV]
  rw [e1, e2, e3] at key
  rw [cpr, cpr, div_eq_div_iff (h.pr_ne_zero _ _) (h.pr_ne_zero _ _), Finset.union_right_comm, key]

variable {ι : Type*}

/-- **Separator, one piece.** The sets `b j` and the pins `N` separate `B` from `V`. Then two assignments on `V` change every
conditional probability on `B` by a small multiple of its value without `V`. -/
theorem abs_cpr_sub_le_of_separator (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (J : Finset ι)
    (b : ι → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V) (hBb : Disjoint B (J.biUnion b)) (hBV : Disjoint B V)
    (hsep : ∀ σ, pr μ (N ∪ J.biUnion b ∪ B ∪ V) σ * pr μ (N ∪ J.biUnion b) σ =
      pr μ (N ∪ J.biUnion b ∪ B) σ * pr μ (N ∪ J.biUnion b ∪ V) σ)
    {C₀ : ℝ} (hC : Gam μ N n B (J.biUnion b) ≤ C₀) (ξ ζ ζ' : S → Bool) :
    |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ (N ∪ V) (N.piecewise n ζ') B ξ| ≤
      Real.exp C₀ * (∑ j ∈ J, Gam μ N n (b j) V) * cpr μ N n B ξ := by
  set T := J.biUnion b with hT
  have hq := h.cpr_pos N n B ξ
  set K := Real.exp C₀ * cpr μ N n B ξ with hK
  have hKpos : 0 < K := mul_pos (Real.exp_pos _) hq
  let g : (S → Bool) → ℝ := fun σ => cpr μ (N ∪ T) (N.piecewise n σ) B ξ
  have hgT : DependsOn g (T : Set S) := by
    intro σ τ hστ
    refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      exact hστ x ((Finset.mem_union.1 hx).resolve_left hN)
  have hgK : ∀ σ, g σ ≤ K := by
    intro σ
    have h1 := (h.density_bounds N n hBb ξ σ).2
    rw [h.cpr_pair N n hBb] at h1
    have hs := h.cpr_pos N n T σ
    refine le_of_mul_le_mul_left (h1.trans ?_) hs
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hC) (mul_pos hq hs).le
    refine h2.trans (le_of_eq ?_)
    rw [hK]; ring
  have hmean : ∀ ζ, cpr μ (N ∪ V) (N.piecewise n ζ) B ξ = cex μ (N ∪ V) (N.piecewise n ζ) g := by
    intro ζ
    rw [← h.cex_cpr (N ∪ V) (N.piecewise n ζ) hBb ξ]
    refine h.cex_congr_fun fun σ hσ => ?_
    rw [Finset.union_right_comm, h.cpr_eq_of_sep hBV hsep]
    refine cpr_congr μ (fun x hx => ?_) fun _ _ _ => rfl
    by_cases hN : x ∈ N
    · have := hσ x (Finset.mem_union_left _ hN)
      simpa [hN] using this
    · simp [hN]
  have hdiv : ∀ ζ, cex μ (N ∪ V) (N.piecewise n ζ) (fun σ => K⁻¹ * g σ) =
      K⁻¹ * cex μ (N ∪ V) (N.piecewise n ζ) g := fun ζ => h.cex_const_mul _ _ _ _
  have key := h.tv_le_sum_finset N n V J b hbV (T := T) (f := fun σ => K⁻¹ * g σ) subset_rfl
    (dependsOn_op (fun t => K⁻¹ * t) hgT)
    (fun σ => mul_nonneg (inv_nonneg.2 hKpos.le) (cpr_nonneg _ _ _ _ _))
    (fun σ => by rw [inv_mul_le_iff₀ hKpos, mul_one]; exact hgK σ) ζ ζ'
  rw [hdiv, hdiv, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos), inv_mul_le_iff₀ hKpos] at key
  rw [hmean, hmean]
  refine key.trans (le_of_eq ?_)
  rw [hK]; ring

/-- Separator, one piece: the change of the logarithm of the conditional probabilities. -/
theorem log_cpr_sub_le_of_separator (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {B V : Finset S} (J : Finset ι)
    (b : ι → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V) (hBb : Disjoint B (J.biUnion b)) (hBV : Disjoint B V)
    (hsep : ∀ σ, pr μ (N ∪ J.biUnion b ∪ B ∪ V) σ * pr μ (N ∪ J.biUnion b) σ =
      pr μ (N ∪ J.biUnion b ∪ B) σ * pr μ (N ∪ J.biUnion b ∪ V) σ)
    {C₀ G : ℝ} (hC : Gam μ N n B (J.biUnion b) ≤ C₀) (hG : ∑ j ∈ J, Gam μ N n (b j) V ≤ G)
    (hsmall : Real.exp C₀ * G ≤ 1 / 4) (ξ ζ ζ' : S → Bool) :
    Real.log (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ) - Real.log (cpr μ (N ∪ V) (N.piecewise n ζ') B ξ) ≤
      3 * (Real.exp C₀ * G) := by
  have hq := h.cpr_pos N n B ξ
  have hdiff : ∀ ζ ζ', |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ (N ∪ V) (N.piecewise n ζ') B ξ| ≤
      Real.exp C₀ * G * cpr μ N n B ξ := fun ζ ζ' =>
    (h.abs_cpr_sub_le_of_separator N n J b hbV hBb hBV hsep hC ξ ζ ζ').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le) hq.le)
  -- the probability without `V` is a mean of the probabilities with `V`
  have hnear : ∀ ζ, |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ N n B ξ| ≤ Real.exp C₀ * G * cpr μ N n B ξ := by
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
      (hc (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ + Real.exp C₀ * G * cpr μ N n B ξ)) fun σ hσ => by
        rw [hpt σ hσ]; linarith [(abs_le.1 (hdiff σ ζ)).2]
    have h2 := h.cex_le_cex (N := N) (n := n)
      (hc (cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - Real.exp C₀ * G * cpr μ N n B ξ)) hd fun σ hσ => by
        rw [hpt σ hσ]; linarith [(abs_le.1 (hdiff σ ζ)).1]
    rw [h.cex_cpr N n hBV, h.cex_const] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  exact log_sub_log_le_of_near hq hsmall (hnear ζ) (hnear ζ')

/-- Separator, several pieces `B i`, `i ∈ I`, with a constant sign on their union: reveal the pieces one after the other. -/
theorem log_cpr_biUnion_sub_le (h : FKGLaw μ) {κ : Type*} (N : Finset S) (n : S → Bool) {V : Finset S} (J : Finset ι)
    (b : ι → Finset S) (I : Finset κ) (B : κ → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V)
    (hBb : ∀ i ∈ I, Disjoint (B i) (J.biUnion b)) (hBV : ∀ i ∈ I, Disjoint (B i) V)
    (hsep : ∀ N'' ⊆ I.biUnion B, ∀ i ∈ I, ∀ σ,
      pr μ (N ∪ N'' ∪ J.biUnion b ∪ B i ∪ V) σ * pr μ (N ∪ N'' ∪ J.biUnion b) σ =
        pr μ (N ∪ N'' ∪ J.biUnion b ∪ B i) σ * pr μ (N ∪ N'' ∪ J.biUnion b ∪ V) σ)
    {C₀ G : ℝ} (hC : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ i ∈ I,
      Gam μ (N ∪ N'') n' (B i) (J.biUnion b) ≤ C₀)
    (hG : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∑ j ∈ J, Gam μ (N ∪ N'') n' (b j) V ≤ G)
    (hsmall : Real.exp C₀ * G ≤ 1 / 4) (e c c' : Bool) {I' : Finset κ} (hI' : I' ⊆ I) :
    Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => c) (I'.biUnion B) fun _ => e) -
        Real.log (cpr μ (N ∪ V) (N.piecewise n fun _ => c') (I'.biUnion B) fun _ => e) ≤
      I'.card * (3 * (Real.exp C₀ * G)) := by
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
    have h1 := h.log_cpr_sub_le_of_separator (N ∪ W) m J b hbV (hBb i hiI) (hBV i hiI) (hsep W hWU i hiI)
      (hC W hWU m hmn i hiI) (hG W hWU m hmn) hsmall (fun _ => e) (fun _ => c) fun _ => c'
    have h2 := ih hsub
    rw [Finset.biUnion_insert, Finset.union_comm (B i), ← hW, hstep, hstep, Finset.card_insert_of_notMem hi]
    push_cast
    linarith

/-- **Separator lemma with pins.** Let `U` be the union of the pieces `B i`, `i ∈ I`, and let the sets `b j`, `j ∈ J`, together
with the pins, separate `U` from `V`. Suppose that for all pins on `N` and on a part of `U` the cross ratios of the `b j` and
`V` have a sum at most `G`, and the cross ratios of a piece and the separator are at most `C₀`. Then
`Γ_n(U, V) ≤ 6 |I| e^{C₀} G`, if `e^{C₀} G ≤ 1/4`. -/
theorem Gam_le_of_separator (h : FKGLaw μ) {κ : Type*} (N : Finset S) (n : S → Bool) {V : Finset S} (J : Finset ι)
    (b : ι → Finset S) (I : Finset κ) (B : κ → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V)
    (hBb : ∀ i ∈ I, Disjoint (B i) (J.biUnion b)) (hBV : ∀ i ∈ I, Disjoint (B i) V)
    (hsep : ∀ N'' ⊆ I.biUnion B, ∀ i ∈ I, ∀ σ,
      pr μ (N ∪ N'' ∪ J.biUnion b ∪ B i ∪ V) σ * pr μ (N ∪ N'' ∪ J.biUnion b) σ =
        pr μ (N ∪ N'' ∪ J.biUnion b ∪ B i) σ * pr μ (N ∪ N'' ∪ J.biUnion b ∪ V) σ)
    {C₀ G : ℝ} (hC : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ i ∈ I,
      Gam μ (N ∪ N'') n' (B i) (J.biUnion b) ≤ C₀)
    (hG : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∑ j ∈ J, Gam μ (N ∪ N'') n' (b j) V ≤ G)
    (hsmall : Real.exp C₀ * G ≤ 1 / 4) :
    Gam μ N n (I.biUnion B) V ≤ 6 * I.card * (Real.exp C₀ * G) := by
  have key := fun e c c' : Bool =>
    h.log_cpr_biUnion_sub_le N n J b I B hbV hBb hBV hsep hC hG hsmall e c c' subset_rfl
  rw [h.Gam_eq_cond N n ((Finset.disjoint_biUnion_left _ _ _).2 hBV)]
  have h1 := key true true false
  have h2 := key false false true
  linarith

end FKGLaw

/-- **Separator lemma for a law with the Markov property.** Let `U` be the union of the pieces `B i`, `i ∈ I`, in a region `D`, and
`V` a set off `D`. Suppose that every bond between `D` and its complement has an end in one of the sets `b j`, `j ∈ J`, or in `N`.
Suppose that for all pins on `N` and on a part of `U`, with the values `n` on `N`, the cross ratio of `b j` and `V` is at most `γ j`,
and the cross ratio of a piece and the union of the `b j` is at most `C₀`. Then `Γ_n(U, V) ≤ 6 |I| e^{C₀} ∑ γ j`, if
`e^{C₀} ∑ γ j ≤ 1/4`. -/
theorem FKGLaw.Gam_le_of_region {μ : Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {ι κ : Type*} (D : Set Site)
    (N : Finset Site) (n : Config) {V : Finset Site} (J : Finset ι) (b : ι → Finset Site) (I : Finset κ) (B : κ → Finset Site)
    (hBD : ∀ i ∈ I, ∀ x ∈ B i, x ∈ D) (hVD : ∀ x ∈ V, x ∉ D)
    (hedge : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ N ∪ J.biUnion b ∨ y ∈ N ∪ J.biUnion b)
    (hbV : ∀ j ∈ J, Disjoint (b j) V) (hBb : ∀ i ∈ I, Disjoint (B i) (J.biUnion b)) {C₀ : ℝ} {γ : ι → ℝ}
    (hC : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ i ∈ I, Gam μ (N ∪ N'') n' (B i) (J.biUnion b) ≤ C₀)
    (hγ : ∀ N'' ⊆ I.biUnion B, ∀ n', (∀ x ∈ N, n' x = n x) → ∀ j ∈ J, Gam μ (N ∪ N'') n' (b j) V ≤ γ j)
    (hsmall : Real.exp C₀ * ∑ j ∈ J, γ j ≤ 1 / 4) :
    Gam μ N n (I.biUnion B) V ≤ 6 * I.card * (Real.exp C₀ * ∑ j ∈ J, γ j) := by
  have hsub : ∀ N'' : Finset Site, N ∪ J.biUnion b ⊆ N ∪ N'' ∪ J.biUnion b := fun N'' =>
    Finset.union_subset_union_left Finset.subset_union_left
  exact h.Gam_le_of_separator N n J b I B hbV hBb
    (fun i hi => Finset.disjoint_left.2 fun x hx hxV => hVD x hxV (hBD i hi x hx))
    (fun N'' _ i hi => hM D (N ∪ N'' ∪ J.biUnion b) (B i) V (hBD i hi) hVD fun x y hxy hx hy =>
      (hedge x y hxy hx hy).imp (fun hc => hsub N'' hc) fun hc => hsub N'' hc)
    hC (fun N'' hN'' n' hn' => Finset.sum_le_sum (hγ N'' hN'' n' hn')) hsmall

/-! ### From the ratio bound for constant signs to `Gam` with pins -/

theorem PatchRatio.nonneg {R : ℕ} {μ : Measure Config} {s y : ℝ} (hY : PatchRatio R μ s y) (h : FKGLaw μ) : 0 ≤ y := by
  have := h.prob
  have key := hY ∅ ∅ ⟨fun _ => (0, 0), fun x hx => by simp at hx⟩ (fun x hx => by simp at hx) true true
  simpa [pr_empty] using key

/-- The ratio bound for constant signs in terms of the conditional probability given the sign on `V`. -/
theorem FKGLaw.ratio_iff {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) {U V : Finset S}
    (hUV : Disjoint U V) {y : ℝ} (b c : Bool) :
    |pr μ (U ∪ V) (two U b c) - pr μ U (fun _ => b) * pr μ V (fun _ => c)| ≤
        y * (pr μ U (fun _ => b) * pr μ V (fun _ => c)) ↔
      |cpr μ V (fun _ => c) U (fun _ => b) - pr μ U fun _ => b| ≤ y * pr μ U fun _ => b := by
  have hV := h.pos V fun _ => c
  have e := h.cpr_pair ∅ (fun _ => c) hUV (fun _ => b) fun _ => c
  rw [h.cpr_empty, h.cpr_empty, Finset.empty_union, Finset.piecewise_empty] at e
  rw [two, e, mul_comm (pr μ U _), ← mul_sub, abs_mul, abs_of_pos hV, mul_left_comm]
  exact mul_le_mul_iff_right₀ hV

/-- `Gam` without pins from a ratio bound for constant signs. -/
theorem FKGLaw.Gam_le_of_ratio {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) (m : S → Bool)
    {U V : Finset S} (hUV : Disjoint U V) {y : ℝ} (hy : y ≤ 1 / 4)
    (hr : ∀ b c : Bool, |pr μ (U ∪ V) (two U b c) - pr μ U (fun _ => b) * pr μ V (fun _ => c)| ≤
      y * (pr μ U (fun _ => b) * pr μ V (fun _ => c))) : Gam μ ∅ m U V ≤ 6 * y := by
  have hU := fun b : Bool => h.pos U fun _ => b
  -- the conditional probability given the sign `c` on `V` is close to the unconditional probability
  have hnear : ∀ b c : Bool, |cpr μ (∅ ∪ V) (Finset.piecewise ∅ m fun _ => c) U (fun _ => b) - pr μ U fun _ => b| ≤
      y * pr μ U fun _ => b := by
    intro b c
    rw [Finset.empty_union, Finset.piecewise_empty]
    exact (h.ratio_iff hUV b c).1 (hr b c)
  rw [h.Gam_eq_cond ∅ m hUV]
  have h1 := log_sub_log_le_of_near (hU true) hy (hnear true true) (hnear true false)
  have h2 := log_sub_log_le_of_near (hU false) hy (hnear false false) (hnear false true)
  linarith

/-- If `Y(s) ≤ y ≤ 1/4`, then `Γ_n(U, V) ≤ 6 y` for every set `U` in one unit patch, when the pins and the set `V` have distance at
least `s > 0` from `U`. -/
theorem FKGLaw.gam_le_of_patchRatio {R : ℕ} {μ : Measure Config} (h : FKGLaw μ) {s y : ℝ} (hs : 0 < s) (hy : y ≤ 1 / 4)
    (hY : PatchRatio R μ s y) {N U V : Finset Site} (n : Config) (hU : CoveredBy R 1 (U : Set Site))
    (hN : FarApart R s U N) (hV : FarApart R s U V) : Gam μ N n U V ≤ 6 * y := by
  have hself : ∀ x : Site, siteDist R x x = 0 := fun x => by simp [siteDist]
  have hdis : ∀ W : Finset Site, FarApart R s U W → Disjoint U W := fun W hW =>
    Finset.disjoint_left.2 fun x hxU hxW => absurd (hW x hxU x hxW) (by rw [hself]; exact not_le.2 hs)
  have hNV : FarApart R s U ((N ∪ V : Finset Site) : Set Site) := by
    intro x hx y hy
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
    · exact hN x hx y hy
    · exact hV x hx y hy
  exact (h.Gam_pin_le N n n V (hdis N hN)).trans
    (h.Gam_le_of_ratio n (hdis _ hNV) hy fun b c => hY U (N ∪ V) hU hNV b c)

end IsingParticleCounting
