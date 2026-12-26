-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGCrossRatio

@[expose] public section

/-!
# Total variation and cross ratios

Two boundary conditions `z ≤ z'` on a finite set `M` get the probability `1/2` each. `tilt C σ` is
the difference of the posterior probabilities of `z'` and `z`, given the spins `σ` on `C`. Its mean
absolute value under the mixture bounds the change of the conditional mean of every function of the
spins on `C` with values in `[0, 1]`. When the set `C` is revealed in pieces `b j`, each piece
contributes at most half of the cross ratio `Gam` of `b j` and the set where `z` and `z'` differ.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

/-- The difference of the posterior probabilities of `z'` and `z`, given the spins `σ` on `C`. -/
noncomputable def tilt (μ : Measure (S → Bool)) (M : Finset S) (z z' : S → Bool) (C : Finset S)
    (σ : S → Bool) : ℝ :=
  (cpr μ M z' C σ - cpr μ M z C σ) / (cpr μ M z' C σ + cpr μ M z C σ)

/-- The mean for the mixture of the conditional laws given `z` and given `z'`, weight `1/2` each. -/
noncomputable def mix (μ : Measure (S → Bool)) (M : Finset S) (z z' : S → Bool)
    (f : (S → Bool) → ℝ) : ℝ :=
  (cex μ M z f + cex μ M z' f) / 2

/-! ### Two inequalities for real numbers -/

theorem sub_div_add_mono {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : u * y ≤ x * v) : (u - v) / (u + v) ≤ (x - y) / (x + y) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem monotoneOn_half_log_sub :
    MonotoneOn (fun t : ℝ => Real.log t / 2 - (t - 1) / (t + 1)) (Set.Ioi 0) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => Real.log t / 2 - (t - 1) / (t + 1))
      (t⁻¹ / 2 - (1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2) t := by
    intro t ht
    exact ((Real.hasDerivAt_log ht.ne').div_const 2).sub
      (((hasDerivAt_id t).sub_const 1).div ((hasDerivAt_id t).add_const 1) (by simp; positivity))
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (by simpa using ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  have ht0 : 0 < t := by simpa using ht
  rw [(hd t ht0).deriv]
  have e : t⁻¹ / 2 - (1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2 =
      (t - 1) ^ 2 / (2 * t * (t + 1) ^ 2) := by
    field_simp; ring
  rw [e]
  positivity

/-- The difference of two hyperbolic tangents is at most the difference of the arguments. -/
theorem sub_div_add_sub_le {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (h : u * y ≤ x * v) : (x - y) / (x + y) - (u - v) / (u + v) ≤
      (Real.log x - Real.log y - (Real.log u - Real.log v)) / 2 := by
  have hle : u / v ≤ x / y := (div_le_div_iff₀ hv hy).2 h
  have key := monotoneOn_half_log_sub (Set.mem_Ioi.2 (div_pos hu hv))
    (Set.mem_Ioi.2 (div_pos hx hy)) hle
  have e : ∀ s t : ℝ, 0 < s → 0 < t → (s / t - 1) / (s / t + 1) = (s - t) / (s + t) := by
    intro s t hs ht
    field_simp
  simp only [e _ _ hx hy, e _ _ hu hv, Real.log_div hx.ne' hy.ne', Real.log_div hu.ne' hv.ne'] at key
  linarith

theorem dependsOn_tilt (μ : Measure (S → Bool)) (M : Finset S) (z z' : S → Bool) (C : Finset S) :
    DependsOn (tilt μ M z z' C) (C : Set S) := by
  intro σ τ hστ
  rw [tilt, tilt, dependsOn_cpr μ M z C hστ, dependsOn_cpr μ M z' C hστ]

namespace FKGLaw

variable {μ : Measure (S → Bool)} {M : Finset S} {z z' : S → Bool}

/-! ### The mixture -/

/-- Increasing functions of finitely many spins are positively correlated under the mixture. -/
theorem mix_association (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) {f g : (S → Bool) → ℝ}
    (hf : Monotone f) (hg : Monotone g) {A B : Finset S} (hA : DependsOn f (A : Set S))
    (hB : DependsOn g (B : Set S)) :
    mix μ M z z' f * mix μ M z z' g ≤ mix μ M z z' fun σ => f σ * g σ := by
  have h1 := h.association hf hg hA hB M z
  have h2 := h.association hf hg hA hB M z'
  have h3 := h.cex_mono_left hf hA hz
  have h4 := h.cex_mono_left hg hB hz
  have h5 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)
  simp only [mix]
  nlinarith

/-- The posterior difference integrates to the difference of the conditional means. -/
theorem mix_tilt_mul (h : FKGLaw μ) {C : Finset S} (hC : Disjoint C M) {G : (S → Bool) → ℝ}
    (hG : DependsOn G (C : Set S)) :
    mix μ M z z' (fun σ => tilt μ M z z' C σ * G σ) = (cex μ M z' G - cex μ M z G) / 2 := by
  have e : ∀ (w : S → Bool) {f : (S → Bool) → ℝ}, DependsOn f (C : Set S) →
      cex μ M w f = ∑ ξ ∈ asg C, cpr μ M w C ξ * f ξ := by
    intro w f hf
    rw [h.cex_eq_sum M w C (dependsOn_mono Finset.subset_union_right hf),
      Finset.sdiff_eq_self_of_disjoint hC]
    refine Finset.sum_congr rfl fun ξ _ => congrArg _ (hf fun x hx => ?_)
    exact Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hC hx)
  have ht := dependsOn_op₂ (fun s t => s * t) (dependsOn_tilt μ M z z' C) hG
  rw [mix, e z ht, e z' ht, e z hG, e z' hG, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have h1 := h.cpr_pos M z C ξ
  have h2 := h.cpr_pos M z' C ξ
  have h3 : cpr μ M z' C ξ + cpr μ M z C ξ ≠ 0 := (add_pos h2 h1).ne'
  rw [tilt]
  field_simp
  ring

/-- The lattice condition for the spins on `C` and the choice between `z` and `z'`. -/
theorem cpr_cross (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) (C : Finset S) {σ τ : S → Bool}
    (hστ : ∀ x ∈ C, σ x ≤ τ x) :
    cpr μ M z' C σ * cpr μ M z C τ ≤ cpr μ M z' C τ * cpr μ M z C σ := by
  have key := h.super (M ∪ C) (M.piecewise z' σ) (M.piecewise z τ)
  have e1 : pr μ (M ∪ C) (M.piecewise z' σ ⊓ M.piecewise z τ) =
      pr μ (M ∪ C) (M.piecewise z σ) := by
    refine pr_congr μ fun x hx => ?_
    rw [Pi.inf_apply]
    by_cases hM : x ∈ M
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hM]
      exact inf_eq_right.2 (hz x hM)
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hM]
      exact inf_eq_left.2 (hστ x ((Finset.mem_union.1 hx).resolve_left hM))
  have e2 : pr μ (M ∪ C) (M.piecewise z' σ ⊔ M.piecewise z τ) =
      pr μ (M ∪ C) (M.piecewise z' τ) := by
    refine pr_congr μ fun x hx => ?_
    rw [Pi.sup_apply]
    by_cases hM : x ∈ M
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hM]
      exact sup_eq_left.2 (hz x hM)
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hM]
      exact sup_eq_right.2 (hστ x ((Finset.mem_union.1 hx).resolve_left hM))
  rw [e1, e2, mul_comm (pr μ (M ∪ C) (M.piecewise z σ))] at key
  simp only [cpr, div_mul_div_comm]
  exact div_le_div_of_nonneg_right key (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _))

/-- The posterior difference increases with the spins. -/
theorem tilt_mono (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) (C : Finset S) {σ τ : S → Bool}
    (hστ : ∀ x ∈ C, σ x ≤ τ x) : tilt μ M z z' C σ ≤ tilt μ M z z' C τ :=
  sub_div_add_mono (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _)
    (h.cpr_cross hz C hστ)

/-- The chain rule with a constant sign on the sites of `b` off `P`. -/
theorem cpr_union_const (h : FKGLaw μ) (w : S → Bool) (P b : Finset S) (σ : S → Bool) (c : Bool) :
    cpr μ M w (P ∪ b) (P.piecewise σ fun _ => c) =
      cpr μ M w P σ * cpr μ (M ∪ P) (M.piecewise w σ) b fun _ => c := by
  rw [h.cpr_union]
  congr 1
  · exact cpr_congr μ (fun _ _ => rfl) fun x hx _ => Finset.piecewise_eq_of_mem _ _ _ hx
  · refine cpr_congr μ (fun x hx => ?_) fun x _ hx => ?_
    · by_cases hM : x ∈ M
      · simp [hM]
      · simp [hM, (Finset.mem_union.1 hx).resolve_left hM]
    · exact Finset.piecewise_eq_of_notMem _ _ _ fun hc => hx (Finset.mem_union_right _ hc)

theorem tilt_le_true (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) (P b : Finset S) (σ : S → Bool) :
    tilt μ M z z' P σ ≤ tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true) := by
  refine sub_div_add_mono (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _)
    (h.cpr_pos _ _ _ _) ?_
  rw [h.cpr_union_const, h.cpr_union_const]
  have hm : cpr μ (M ∪ P) (M.piecewise z σ) b (fun _ => true) ≤
      cpr μ (M ∪ P) (M.piecewise z' σ) b fun _ => true := by
    refine h.cpr_true_mono (fun x _ => ?_) b
    by_cases hM : x ∈ M
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hM]; exact hz x hM
    · simp [hM]
  have := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (cpr_nonneg μ M z' P σ) (cpr_nonneg μ M z P σ))
  linarith

theorem tilt_false_le (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) (P b : Finset S) (σ : S → Bool) :
    tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false) ≤ tilt μ M z z' P σ := by
  refine sub_div_add_mono (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _) (h.cpr_pos _ _ _ _)
    (h.cpr_pos _ _ _ _) ?_
  rw [h.cpr_union_const, h.cpr_union_const]
  have hm : cpr μ (M ∪ P) (M.piecewise z' σ) b (fun _ => false) ≤
      cpr μ (M ∪ P) (M.piecewise z σ) b fun _ => false := by
    refine h.cpr_false_anti (fun x _ => ?_) b
    by_cases hM : x ∈ M
    · simp only [Finset.piecewise_eq_of_mem _ _ _ hM]; exact hz x hM
    · simp [hM]
  have := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (cpr_nonneg μ M z' P σ) (cpr_nonneg μ M z P σ))
  linarith

theorem dependsOn_tilt_const (μ : Measure (S → Bool)) (M : Finset S) (z z' : S → Bool)
    (P b : Finset S) (c : Bool) :
    DependsOn (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => c)) (P : Set S) := by
  intro σ τ hστ
  refine dependsOn_tilt μ M z z' (P ∪ b) fun x _ => ?_
  by_cases hx : x ∈ P
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hx]; exact hστ x hx
  · simp [hx]

theorem monotone_tilt_const (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) (P b : Finset S) (c : Bool) :
    Monotone fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => c) := by
  intro σ τ hστ
  refine h.tilt_mono hz _ fun x _ => ?_
  by_cases hx : x ∈ P
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hx]; exact hστ x
  · simp [hx]

/-- The mixture mean of the posterior difference times the indicator of the sign `c` on `b`. -/
theorem mix_tilt_indicator (h : FKGLaw μ) {P b : Finset S} (hP : Disjoint P M) (hb : Disjoint b M)
    (c : Bool) :
    mix μ M z z' (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => c) *
        (cyl b fun _ => c).indicator (fun _ => 1) σ) =
      tilt μ M z z' b (fun _ => c) *
        mix μ M z z' ((cyl b fun _ => c).indicator fun _ => 1) := by
  have hi : ∀ w : S → Bool, cex μ M w ((cyl b fun _ => c).indicator fun _ => 1) =
      cpr μ M w b fun _ => c := by
    intro w
    rw [h.cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hb]
  have e : (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => c) *
      (cyl b fun _ => c).indicator (fun _ => (1 : ℝ)) σ) =
      fun σ => tilt μ M z z' (P ∪ b) σ * (cyl b fun _ => c).indicator (fun _ => (1 : ℝ)) σ := by
    funext σ
    by_cases hσ : σ ∈ cyl b fun _ => c
    · congr 1
      refine dependsOn_tilt μ M z z' (P ∪ b) fun x hx => ?_
      by_cases hxP : x ∈ P
      · simp [hxP]
      · have hxb : x ∈ b := (Finset.mem_union.1 (Finset.mem_coe.1 hx)).resolve_left hxP
        simp [hxP, hσ x hxb]
    · simp [Set.indicator_of_notMem hσ]
  rw [e, h.mix_tilt_mul (Finset.disjoint_union_left.2 ⟨hP, hb⟩)
    (dependsOn_mono Finset.subset_union_right (dependsOn_indicator_cyl b fun _ => c)), mix,
    hi, hi, tilt]
  have h1 := h.cpr_pos M z b fun _ => c
  have h2 := h.cpr_pos M z' b fun _ => c
  have h3 : cpr μ M z' b (fun _ => c) + cpr μ M z b (fun _ => c) ≠ 0 := (add_pos h2 h1).ne'
  field_simp
  ring

theorem mix_indicator_pos (h : FKGLaw μ) {b : Finset S} (hb : Disjoint b M) (c : Bool) :
    0 < mix μ M z z' ((cyl b fun _ => c).indicator fun _ => 1) := by
  have hi : ∀ w : S → Bool, cex μ M w ((cyl b fun _ => c).indicator fun _ => 1) =
      cpr μ M w b fun _ => c := by
    intro w
    rw [h.cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hb]
  rw [mix, hi, hi]
  have h1 := h.cpr_pos M z b fun _ => c
  have h2 := h.cpr_pos M z' b fun _ => c
  positivity

theorem mix_tilt_true_le (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) {P b : Finset S}
    (hP : Disjoint P M) (hb : Disjoint b M) :
    mix μ M z z' (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true)) ≤
      tilt μ M z z' b fun _ => true := by
  refine le_of_mul_le_mul_right ?_ (h.mix_indicator_pos (z := z) (z' := z') hb true)
  rw [← h.mix_tilt_indicator hP hb]
  exact h.mix_association hz (h.monotone_tilt_const hz P b true) (monotone_indicator_true b)
    (dependsOn_tilt_const μ M z z' P b true) (dependsOn_indicator_cyl b _)

theorem le_mix_tilt_false (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) {P b : Finset S}
    (hP : Disjoint P M) (hb : Disjoint b M) :
    tilt μ M z z' b (fun _ => false) ≤
      mix μ M z z' (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false)) := by
  refine le_of_mul_le_mul_right ?_ (h.mix_indicator_pos (z := z) (z' := z') hb false)
  rw [← h.mix_tilt_indicator hP hb]
  have hm : Monotone fun σ => -(cyl b fun _ => false).indicator (fun _ => (1 : ℝ)) σ :=
    fun _ _ hσ => neg_le_neg (antitone_indicator_false b hσ)
  have key := h.mix_association hz (h.monotone_tilt_const hz P b false) hm
    (dependsOn_tilt_const μ M z z' P b false)
    (dependsOn_op (fun t => -t) (dependsOn_indicator_cyl b fun _ => false))
  simp only [mix, mul_neg, h.cex_neg] at key ⊢
  linarith

/-- The mean absolute posterior difference grows by at most the pinned difference on `b`, when the
spins on `b` are revealed after those on `P`. -/
theorem mix_abs_tilt_union_le (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) {P b : Finset S}
    (hP : Disjoint P M) (hb : Disjoint b M) :
    mix μ M z z' (fun σ => |tilt μ M z z' (P ∪ b) σ|) ≤ mix μ M z z' (fun σ => |tilt μ M z z' P σ|) +
      (tilt μ M z z' b (fun _ => true) - tilt μ M z z' b fun _ => false) := by
  have hpt : ∀ σ, |tilt μ M z z' (P ∪ b) σ| ≤ |tilt μ M z z' P σ| +
      (tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true) -
        tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false)) := by
    intro σ
    have h1 := h.tilt_le_true hz P b σ
    have h2 := h.tilt_false_le hz P b σ
    have h3 : tilt μ M z z' (P ∪ b) σ ≤ tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true) :=
      h.tilt_mono hz _ fun x _ => by by_cases hx : x ∈ P <;> simp [hx]
    have h4 : tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false) ≤ tilt μ M z z' (P ∪ b) σ :=
      h.tilt_mono hz _ fun x _ => by by_cases hx : x ∈ P <;> simp [hx]
    have h5 : |tilt μ M z z' (P ∪ b) σ - tilt μ M z z' P σ| ≤
        tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true) -
        tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false) := by
      rw [abs_le]; constructor <;> linarith
    have h6 := abs_sub_abs_le_abs_sub (tilt μ M z z' (P ∪ b) σ) (tilt μ M z z' P σ)
    linarith
  have hsub : P ⊆ P ∪ b := Finset.subset_union_left
  have d1 := dependsOn_op (fun t => |t|) (dependsOn_tilt μ M z z' (P ∪ b))
  have d2 := dependsOn_op (fun t => |t|) (dependsOn_tilt μ M z z' P)
  have dT := dependsOn_tilt_const μ M z z' P b true
  have dF := dependsOn_tilt_const μ M z z' P b false
  have d3 := dependsOn_op₂ (fun s t => s - t) dT dF
  have hc : ∀ w, cex μ M w (fun σ => |tilt μ M z z' (P ∪ b) σ|) ≤
      cex μ M w (fun σ => |tilt μ M z z' P σ|) +
      (cex μ M w (fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => true)) -
        cex μ M w fun σ => tilt μ M z z' (P ∪ b) (P.piecewise σ fun _ => false)) := by
    intro w
    rw [← h.cex_sub M w dT dF, ← h.cex_add M w d2 d3]
    exact h.cex_le_cex d1 (dependsOn_mono hsub (dependsOn_op₂ (fun s t => s + t) d2 d3))
      fun σ _ => hpt σ
  have h1 := h.mix_tilt_true_le hz hP hb
  have h2 := h.le_mix_tilt_false hz hP hb
  have h3 := hc z
  have h4 := hc z'
  simp only [mix] at h1 h2 ⊢
  linarith

theorem tilt_empty (h : FKGLaw μ) (σ : S → Bool) : tilt μ M z z' ∅ σ = 0 := by
  have e : ∀ w, cpr μ M w ∅ σ = 1 := by
    intro w
    rw [cpr, Finset.union_empty, pr_congr μ (η := w) fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx,
      div_self (h.pr_ne_zero _ _)]
  simp [tilt, e]

/-- Reveal finitely many sets one after the other. -/
theorem mix_abs_tilt_biUnion_le (h : FKGLaw μ) (hz : ∀ x ∈ M, z x ≤ z' x) {ι : Type*}
    (J : Finset ι) (b : ι → Finset S) (hb : ∀ j ∈ J, Disjoint (b j) M) :
    mix μ M z z' (fun σ => |tilt μ M z z' (J.biUnion b) σ|) ≤
      ∑ j ∈ J, (tilt μ M z z' (b j) (fun _ => true) - tilt μ M z z' (b j) fun _ => false) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [h.tilt_empty, mix, h.cex_const]
  | insert j J hj ih =>
    have hP : Disjoint (J.biUnion b) M :=
      (Finset.disjoint_biUnion_left _ _ _).2 fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have h1 := h.mix_abs_tilt_union_le hz hP (hb j (Finset.mem_insert_self _ _))
    have h2 := ih fun i hi => hb i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert, Finset.union_comm, Finset.sum_insert hj]
    linarith

/-- The change of the conditional mean of a function with values in `[0, 1]` is at most the mean
absolute posterior difference. -/
theorem abs_cex_sub_le_mix (h : FKGLaw μ) {C : Finset S} (hC : Disjoint C M)
    {f : (S → Bool) → ℝ} (hf : DependsOn f (C : Set S)) (h0 : ∀ σ, 0 ≤ f σ) (h1 : ∀ σ, f σ ≤ 1) :
    |cex μ M z' f - cex μ M z f| ≤ mix μ M z z' fun σ => |tilt μ M z z' C σ| := by
  have hG := dependsOn_op (fun t => t - 1 / 2) hf
  have key := h.mix_tilt_mul (z := z) (z' := z') hC hG
  have hs : ∀ w, cex μ M w (fun σ => f σ - 1 / 2) = cex μ M w f - 1 / 2 := by
    intro w
    rw [h.cex_sub M w hf (g := fun _ => 1 / 2) fun _ _ _ => rfl, h.cex_const]
  rw [hs, hs] at key
  have hb : ∀ w, |cex μ M w fun σ => tilt μ M z z' C σ * (f σ - 1 / 2)| ≤
      1 / 2 * cex μ M w fun σ => |tilt μ M z z' C σ| := by
    intro w
    refine (h.abs_cex_le M w _).trans ?_
    rw [← h.cex_const_mul]
    refine h.cex_le_cex (A := C) (dependsOn_op (fun t => |t|)
      (dependsOn_op₂ (fun s t => s * t) (dependsOn_tilt μ M z z' C) hG))
      (dependsOn_op (fun t => 1 / 2 * |t|) (dependsOn_tilt μ M z z' C)) fun σ _ => ?_
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [h0 σ, h1 σ]
  have hz1 := abs_le.1 (hb z)
  have hz2 := abs_le.1 (hb z')
  simp only [mix] at key ⊢
  rw [abs_le]
  constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]

/-! ### The bound by cross ratios -/

/-- The pinned posterior difference on `b` for two assignments on `V` is at most half of the cross
ratio of `b` and `V`. -/
theorem tilt_sub_le_Gam (h : FKGLaw μ) (N : Finset S) (n : S → Bool) {b V : Finset S}
    (hbV : Disjoint b V) {ζ ζ' : S → Bool} (hζ : ∀ x ∈ V, ζ x ≤ ζ' x) :
    tilt μ (N ∪ V) (N.piecewise n ζ) (N.piecewise n ζ') b (fun _ => true) -
      tilt μ (N ∪ V) (N.piecewise n ζ) (N.piecewise n ζ') b (fun _ => false) ≤
      Gam μ N n b V / 2 := by
  have hz : ∀ x ∈ N ∪ V, N.piecewise n ζ x ≤ N.piecewise n ζ' x := by
    intro x hx
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      exact hζ x ((Finset.mem_union.1 hx).resolve_left hN)
  have hp := fun w ξ => h.cpr_pos (N ∪ V) w b ξ
  have hq := fun ζ => h.cpr_pos N n V ζ
  have e : ∀ ξ ζ : S → Bool, Real.log (cpr μ N n (b ∪ V) (b.piecewise ξ ζ)) =
      Real.log (cpr μ N n V ζ) + Real.log (cpr μ (N ∪ V) (N.piecewise n ζ) b ξ) := by
    intro ξ ζ
    rw [← Real.log_mul (hq _).ne' (hp _ _).ne', Finset.union_comm, h.cpr_union]
    have hV : ∀ x ∈ V, b.piecewise ξ ζ x = ζ x := fun x hx =>
      Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hbV hx)
    rw [cpr_congr μ (fun _ _ => rfl) fun x hx _ => hV x hx]
    congr 2
    refine cpr_congr μ (fun x hx => ?_) fun x hx _ => Finset.piecewise_eq_of_mem _ _ _ hx
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      exact hV x ((Finset.mem_union.1 hx).resolve_left hN)
  have h1 := sub_div_add_sub_le (hp (N.piecewise n ζ') fun _ => true)
    (hp (N.piecewise n ζ) fun _ => true) (hp (N.piecewise n ζ') fun _ => false)
    (hp (N.piecewise n ζ) fun _ => false) (h.cpr_cross hz b fun _ _ => Bool.false_le _)
  have h2 := h.log_cross_le N n b V (fun _ => true) (fun _ => false) ζ' ζ
  simp only [e] at h2
  simp only [tilt]
  linarith

end FKGLaw

theorem Gam_sdiff (μ : Measure (S → Bool)) (N : Finset S) (n : S → Bool) (B V : Finset S) :
    Gam μ N n (B \ N) V = Gam μ N n B V := by
  have e : ∀ b c, cpr μ N n (B \ N ∪ V) (two (B \ N) b c) = cpr μ N n (B ∪ V) (two B b c) := by
    intro b c
    rw [← cpr_sdiff μ N n (B \ N ∪ V), ← cpr_sdiff μ N n (B ∪ V)]
    have hs : (B \ N ∪ V) \ N = (B ∪ V) \ N := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hs]
    refine cpr_congr μ (fun _ _ => rfl) fun x _ hx => ?_
    by_cases hB : x ∈ B <;> simp [two, hB, hx]
  simp only [Gam, e]

namespace FKGLaw

variable {μ : Measure (S → Bool)}

/-- Total variation for two comparable assignments on `V`, with half of the sum. -/
theorem tv_le_sum_of_le (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (V : Finset S) {ι : Type*}
    (J : Finset ι) (b : ι → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V) {T : Finset S}
    (hT : T ⊆ J.biUnion b) {f : (S → Bool) → ℝ} (hf : DependsOn f (T : Set S))
    (h0 : ∀ σ, 0 ≤ f σ) (h1 : ∀ σ, f σ ≤ 1) {ζ ζ' : S → Bool} (hζ : ∀ x ∈ V, ζ x ≤ ζ' x) :
    |cex μ (N ∪ V) (N.piecewise n ζ') f - cex μ (N ∪ V) (N.piecewise n ζ) f| ≤
      (∑ j ∈ J, Gam μ N n (b j) V) / 2 := by
  -- put the given spins on `N` into `f`, and remove `N` from the sets `b j`
  have hg : ∀ w : S → Bool, cex μ (N ∪ V) (N.piecewise n w) f =
      cex μ (N ∪ V) (N.piecewise n w) fun σ => f (N.piecewise n σ) := by
    intro w
    refine h.cex_congr_fun fun σ hσ => congrArg f (funext fun x => ?_)
    by_cases hN : x ∈ N
    · rw [hσ x (Finset.mem_union_left _ hN)]; simp [hN]
    · simp [hN]
  have hd : DependsOn (fun σ => f (N.piecewise n σ))
      ((J.biUnion fun j => b j \ N : Finset S) : Set S) := by
    intro σ τ hστ
    refine hf fun x hx => ?_
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 (hT hx)
      exact hστ x (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_sdiff.2 ⟨hxj, hN⟩⟩)
  have hdis : ∀ j ∈ J, Disjoint (b j \ N) (N ∪ V) := fun j hj =>
    Finset.disjoint_union_right.2 ⟨Finset.sdiff_disjoint,
      Finset.disjoint_of_subset_left Finset.sdiff_subset (hbV j hj)⟩
  have hz : ∀ x ∈ N ∪ V, N.piecewise n ζ x ≤ N.piecewise n ζ' x := by
    intro x hx
    by_cases hN : x ∈ N
    · simp [hN]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hN]
      exact hζ x ((Finset.mem_union.1 hx).resolve_left hN)
  rw [hg, hg]
  refine (h.abs_cex_sub_le_mix ((Finset.disjoint_biUnion_left _ _ _).2 hdis) hd
    (fun _ => h0 _) fun _ => h1 _).trans ?_
  refine (h.mix_abs_tilt_biUnion_le hz J (fun j => b j \ N) hdis).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Gam_sdiff μ N n (b j) V]
  exact h.tilt_sub_le_Gam N n (Finset.disjoint_of_subset_left Finset.sdiff_subset (hbV j hj)) hζ

/-- **Total variation**, for a finite set `J` of indices: if `f` depends on the spins in the union of
the sets `b j` only and has values in `[0, 1]`, then two assignments on `V` change its conditional
mean by at most the sum of the cross ratios of the `b j` and `V`. -/
theorem tv_le_sum_finset (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (V : Finset S) {ι : Type*}
    (J : Finset ι) (b : ι → Finset S) (hbV : ∀ j ∈ J, Disjoint (b j) V) {T : Finset S}
    (hT : T ⊆ J.biUnion b) {f : (S → Bool) → ℝ} (hf : DependsOn f (T : Set S))
    (h0 : ∀ σ, 0 ≤ f σ) (h1 : ∀ σ, f σ ≤ 1) (ζ ζ' : S → Bool) :
    |cex μ (N ∪ V) (N.piecewise n ζ) f - cex μ (N ∪ V) (N.piecewise n ζ') f| ≤
      ∑ j ∈ J, Gam μ N n (b j) V := by
  have key := fun ζ : S → Bool => abs_le.1 (h.tv_le_sum_of_le N n V J b hbV hT hf h0 h1
    (ζ := ζ) (ζ' := fun _ => true) fun x _ => Bool.le_true _)
  have k1 := key ζ
  have k2 := key ζ'
  rw [abs_le]
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

/-- **Total variation**, for a finite family of sets. -/
theorem tv_le_sum (h : FKGLaw μ) (N : Finset S) (n : S → Bool) (V : Finset S) {ι : Type*}
    [Fintype ι] (b : ι → Finset S) (hbV : ∀ j, Disjoint (b j) V) {T : Finset S}
    (hT : T ⊆ (Finset.univ : Finset ι).biUnion b) {f : (S → Bool) → ℝ}
    (hf : DependsOn f (T : Set S)) (h0 : ∀ σ, 0 ≤ f σ) (h1 : ∀ σ, f σ ≤ 1) (ζ ζ' : S → Bool) :
    |cex μ (N ∪ V) (N.piecewise n ζ) f - cex μ (N ∪ V) (N.piecewise n ζ') f| ≤
      ∑ j, Gam μ N n (b j) V :=
  h.tv_le_sum_finset N n V Finset.univ b (fun j _ => hbV j) hT hf h0 h1 ζ ζ'

end FKGLaw

end IsingParticleCounting
