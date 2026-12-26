-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PlusBoundary
public import IsingParticleCounting.Proofs.FKGPin

@[expose] public section

/-!
# The Markov property for infinite separating sets

A law that is the largest one among the laws with given boundary values has the Markov property also for an infinite set `S` that
separates a region `D` from its complement. The statement is a limit over finite boxes: the mean of `F G` is the limit of the means of
the products of the conditional means of `F` and `G`, given the spins on `S ∩ Λ`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology

variable {μ : Measure Config}

/-- The mean of an increasing function of finitely many spins, given plus spins around a box, tends to its mean. -/
def PlusState (μ : Measure Config) : Prop :=
  ∀ (F : Config → ℝ) (A : Finset Site), Monotone F → DependsOn F (A : Set Site) →
    Tendsto (fun Λ : Finset Site => cex μ (outerBdry Λ) (fun _ => true) F) atTop (𝓝 (∫ σ, F σ ∂μ))

theorem plusState_of_isLimit {β h : ℝ} {μ : ProbabilityMeasure Config} (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hμ : LatticeGibbs.IsLimit (nnCoupling β) .plus (fun _ => h) μ) : PlusState (μ : Measure Config) := by
  intro F A _ hA
  refine (hμ F ⟨A, fun σ τ hs => hA fun x hx => hs x hx⟩).congr' ?_
  filter_upwards [eventually_ge_atTop A] with Λ hΛ
  exact (cex_outerBdry hβ hh hμ Λ (dependsOn_mono hΛ hA)).symm

/-- Finite sets: the spins on `V`, on the other side of `S`, do not change the conditional mean. -/
theorem cex_markov (h : FKGLaw μ) (hM : MarkovLaw μ) {D : Set Site} {S U V : Finset Site} (hU : ∀ x ∈ U, x ∈ D)
    (hV : ∀ x ∈ V, x ∉ D) (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) {F : Config → ℝ}
    (hF : DependsOn F (U : Set Site)) (σ : Config) : cex μ (S ∪ V) σ F = cex μ S σ F := by
  have hUV : ∀ x ∈ U, x ∉ V := fun x hx hv => hV x hv (hU x hx)
  rw [h.cex_eq_sum (S ∪ V) σ U (dependsOn_mono Finset.subset_union_right hF),
    h.cex_eq_sum S σ U (dependsOn_mono Finset.subset_union_right hF)]
  have hidx : U \ (S ∪ V) = U \ S := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, hUV x hx.1⟩⟩
  rw [hidx]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have hFeq : F ((S ∪ V).piecewise σ ξ) = F (S.piecewise σ ξ) := hF fun x hx => by
    by_cases hxS : x ∈ S <;> simp [hxS, hUV x hx]
  rw [hFeq]
  congr 1
  have key := hM D S U V hU hV hS ((S ∪ V).piecewise σ ξ)
  have e1 : pr μ S ((S ∪ V).piecewise σ ξ) = pr μ S σ := pr_congr μ fun x hx => by simp [hx]
  have e2 : pr μ (S ∪ V) ((S ∪ V).piecewise σ ξ) = pr μ (S ∪ V) σ := pr_congr μ fun x hx => by
    rw [Finset.piecewise_eq_of_mem _ _ _ hx]
  have e3 : pr μ (S ∪ U) ((S ∪ V).piecewise σ ξ) = pr μ (S ∪ U) (S.piecewise σ ξ) := pr_congr μ fun x hx => by
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, hUV x ((Finset.mem_union.1 hx).resolve_left hxS)]
  rw [e1, e2, e3] at key
  have e4 : S ∪ V ∪ U = S ∪ U ∪ V := by rw [Finset.union_assoc, Finset.union_comm V U, ← Finset.union_assoc]
  rw [cpr, cpr, e4, div_eq_div_iff (h.pr_ne_zero _ _) (h.pr_ne_zero _ _), key]

/-- Taking the conditional mean, given the spins on `N`, does not change the mean against a function of these spins. -/
theorem integral_cex_mul (h : FKGLaw μ) (N : Finset Site) {A : Finset Site} {F G : Config → ℝ} (hF : DependsOn F (A : Set Site))
    (hG : DependsOn G (N : Set Site)) : ∫ σ, cex μ N σ F * G σ ∂μ = ∫ σ, F σ * G σ ∂μ := by
  have := h.prob
  have hFG : DependsOn (fun σ => F σ * G σ) ((A ∪ N : Finset Site) : Set Site) :=
    dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hF) (dependsOn_mono Finset.subset_union_right hG)
  have h1 := h.cex_tower ∅ (fun _ => true) N (integrable_of_dependsOn μ hFG)
  rw [h.cex_empty, h.cex_empty, Finset.empty_union] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  change cex μ N σ F * G σ = cex μ N σ fun τ => F τ * G τ
  have h2 : cex μ N σ (fun τ => F τ * G τ) = cex μ N σ fun τ => G σ * F τ := h.cex_congr_fun fun τ hτ => by
    have h3 : G τ = G σ := hG fun x hx => hτ x hx
    rw [h3, mul_comm]
  rw [h2, h.cex_const_mul N σ (G σ), mul_comm]

open Classical in
/-- The part of the separating set in the box. -/
noncomputable def sep (S : Set Site) (Λ : Finset Site) : Finset Site := Λ.filter (· ∈ S)

theorem mem_sep {S : Set Site} {Λ : Finset Site} {x : Site} : x ∈ sep S Λ ↔ x ∈ Λ ∧ x ∈ S := by
  classical
  exact Finset.mem_filter

/-- The conditional mean of `F`, given the spins on `S ∩ Λ` and plus spins around the box. -/
noncomputable def topMean (μ : Measure Config) (S : Set Site) (Λ : Finset Site) (F : Config → ℝ) (σ : Config) : ℝ :=
  cex μ (sep S Λ ∪ outerBdry Λ) ((sep S Λ).piecewise σ fun _ => true) F

theorem dependsOn_topMean (S : Set Site) (Λ : Finset Site) (F : Config → ℝ) :
    DependsOn (topMean μ S Λ F) (sep S Λ : Set Site) := fun σ τ hs =>
  cex_congr_left μ (fun x _ => by
    by_cases hxS : x ∈ sep S Λ
    · simp [hxS, hs x hxS]
    · simp [hxS]) F

theorem outerBdry_disjoint {Λ : Finset Site} {x : Site} (hx : x ∈ outerBdry Λ) : x ∉ Λ := (mem_outerBdry.1 hx).1

section
variable {D S : Set Site} {F : Config → ℝ} {U : Finset Site}

theorem cex_le_topMean (h : FKGLaw μ) (hM : MarkovLaw μ) (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S)
    (hF : Monotone F) (hFU : DependsOn F (U : Set Site)) (hU : ∀ x ∈ U, x ∈ D) {Λ V : Finset Site} (hUΛ : U ⊆ Λ) (hVΛ : V ⊆ Λ)
    (hV : ∀ x ∈ V, x ∉ D) (σ : Config) : cex μ (sep S Λ ∪ V) σ F ≤ topMean μ S Λ F σ := by
  refine (h.cex_le_cex_true hF hFU (sep S Λ ∪ V) σ (outerBdry Λ)).trans (le_of_eq ?_)
  have e : sep S Λ ∪ V ∪ outerBdry Λ = sep S Λ ∪ outerBdry Λ ∪ V := by
    rw [Finset.union_assoc, Finset.union_comm V, ← Finset.union_assoc]
  rw [e, cex_markov h hM (D := D ∩ Λ) (U := U) (fun x hx => ⟨hU x hx, hUΛ hx⟩) (fun x hx hh => hV x hx hh.1) ?_ hFU]
  · refine cex_congr_left μ (fun x hx => ?_) F
    rcases Finset.mem_union.1 hx with hxS | hxB
    · simp [hxS]
    · have hxΛ := outerBdry_disjoint hxB
      have h1 : x ∉ sep S Λ := fun hh => hxΛ (mem_sep.1 hh).1
      have h2 : x ∉ V := fun hh => hxΛ (hVΛ hh)
      simp [h1, h2]
  · rintro x y hadj ⟨hxD, hxΛ⟩ hy
    by_cases hyΛ : y ∈ Λ
    · have hyD : y ∉ D := fun hh => hy ⟨hh, hyΛ⟩
      rcases hS x y hadj hxD hyD with hh | hh
      · exact Or.inl (Finset.mem_union_left _ (mem_sep.2 ⟨hxΛ, hh⟩))
      · exact Or.inr (Finset.mem_union_left _ (mem_sep.2 ⟨hyΛ, hh⟩))
    · exact Or.inr (Finset.mem_union_right _ (mem_outerBdry.2 ⟨hyΛ, x, hxΛ, hadj⟩))

theorem integral_topMean_le (h : FKGLaw μ) (hF : Monotone F) (hFU : DependsOn F (U : Set Site)) (S : Set Site) (Λ : Finset Site) :
    ∫ σ, topMean μ S Λ F σ ∂μ ≤ cex μ (outerBdry Λ) (fun _ => true) F := by
  have := h.prob
  have hmono : Monotone (topMean μ S Λ F) := fun σ τ hs => h.cex_mono_left hF hFU fun x _ => by
    by_cases hxS : x ∈ sep S Λ
    · simpa [hxS] using hs x
    · simp [hxS]
  have h1 := h.cex_le_cex_true hmono (dependsOn_topMean S Λ F) ∅ (fun _ => true) (outerBdry Λ)
  rw [h.cex_empty, Finset.empty_union, Finset.piecewise_empty] at h1
  refine h1.trans (le_of_eq ?_)
  rw [← h.cex_tower (outerBdry Λ) (fun _ => true) (sep S Λ) (integrable_of_dependsOn μ hFU)]
  refine h.cex_congr_fun fun σ hσ => ?_
  rw [topMean, Finset.union_comm]
  refine cex_congr_left μ (fun x hx => ?_) F
  by_cases hxS : x ∈ sep S Λ
  · simp [hxS]
  · rcases Finset.mem_union.1 hx with hh | hh
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hxS]
      exact (hσ x hh).symm
    · exact absurd hh hxS

/-- Against functions with values in `[0, 1]` of spins outside `D`, the function `topMean` is close to `F`. -/
theorem abs_integral_topMean_sub_le (h : FKGLaw μ) (hM : MarkovLaw μ)
    (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) (hF : Monotone F) (hFU : DependsOn F (U : Set Site))
    (hU : ∀ x ∈ U, x ∈ D) {Λ V : Finset Site} (hUΛ : U ⊆ Λ) (hVΛ : V ⊆ Λ) (hV : ∀ x ∈ V, x ∉ D) {G : Config → ℝ}
    (hG : DependsOn G (V : Set Site)) (h0 : ∀ σ, 0 ≤ G σ) (h1 : ∀ σ, G σ ≤ 1) :
    |∫ σ, topMean μ S Λ F σ * G σ ∂μ - ∫ σ, F σ * G σ ∂μ| ≤ cex μ (outerBdry Λ) (fun _ => true) F - ∫ σ, F σ ∂μ := by
  have := h.prob
  have key : ∀ G : Config → ℝ, DependsOn G (V : Set Site) → (∀ σ, 0 ≤ G σ) →
      ∫ σ, F σ * G σ ∂μ ≤ ∫ σ, topMean μ S Λ F σ * G σ ∂μ := by
    intro G hG h0
    rw [← integral_cex_mul h (sep S Λ ∪ V) hFU (dependsOn_mono Finset.subset_union_right hG)]
    refine integral_mono (integrable_of_dependsOn μ (A := sep S Λ ∪ V)
      (dependsOn_op₂ (· * ·) (dependsOn_cex μ _ F) (dependsOn_mono Finset.subset_union_right hG)))
      (integrable_of_dependsOn μ (A := sep S Λ ∪ V) (dependsOn_op₂ (· * ·)
        (dependsOn_mono Finset.subset_union_left (dependsOn_topMean S Λ F)) (dependsOn_mono Finset.subset_union_right hG)))
      fun σ => mul_le_mul_of_nonneg_right (cex_le_topMean h hM hS hF hFU hU hUΛ hVΛ hV σ) (h0 σ)
  have k1 := key G hG h0
  have k2 := key (fun σ => 1 - G σ) (dependsOn_op (1 - ·) hG) fun σ => sub_nonneg.2 (h1 σ)
  have hiF := integrable_of_dependsOn μ hFU
  have hiT := integrable_of_dependsOn μ (dependsOn_topMean (μ := μ) S Λ F)
  have hiFG : Integrable (fun σ => F σ * G σ) μ := integrable_of_dependsOn μ (A := U ∪ V) (dependsOn_op₂ (· * ·)
    (dependsOn_mono Finset.subset_union_left hFU) (dependsOn_mono Finset.subset_union_right hG))
  have hiTG : Integrable (fun σ => topMean μ S Λ F σ * G σ) μ := integrable_of_dependsOn μ (A := sep S Λ ∪ V)
    (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left (dependsOn_topMean S Λ F))
      (dependsOn_mono Finset.subset_union_right hG))
  simp only [mul_sub, mul_one] at k2
  rw [integral_sub hiF hiFG, integral_sub hiT hiTG] at k2
  have k3 := integral_topMean_le h hF hFU S Λ
  rw [abs_of_nonneg (sub_nonneg.2 k1)]
  linarith

/-- The Markov property for an infinite separating set `S`, disjoint from `D`: increasing `F`, and `G` with values in `[0, 1]`. -/
theorem tendsto_integral_cex_mul_cex (h : FKGLaw μ) (hM : MarkovLaw μ) (hP : PlusState μ)
    (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) (hSD : ∀ x ∈ S, x ∉ D) (hF : Monotone F)
    (hFU : DependsOn F (U : Set Site)) (hU : ∀ x ∈ U, x ∈ D) {V : Finset Site} (hV : ∀ x ∈ V, x ∉ D) {G : Config → ℝ}
    (hG : DependsOn G (V : Set Site)) (h0 : ∀ σ, 0 ≤ G σ) (h1 : ∀ σ, G σ ≤ 1) :
    Tendsto (fun Λ => ∫ σ, cex μ (sep S Λ) σ F * cex μ (sep S Λ) σ G ∂μ) atTop (𝓝 (∫ σ, F σ * G σ ∂μ)) := by
  have := h.prob
  have hε : Tendsto (fun Λ => 2 * (cex μ (outerBdry Λ) (fun _ => true) F - ∫ σ, F σ ∂μ)) atTop (𝓝 0) := by
    simpa using ((hP F U hF hFU).sub_const (∫ σ, F σ ∂μ)).const_mul 2
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε)
  filter_upwards [eventually_ge_atTop (U ∪ V)] with Λ hΛ
  have hUΛ : U ⊆ Λ := Finset.subset_union_left.trans hΛ
  have hVΛ : V ⊆ Λ := Finset.subset_union_right.trans hΛ
  have hGc0 : ∀ σ, 0 ≤ cex μ (sep S Λ) σ G := fun σ => by
    rw [← h.cex_const (sep S Λ) σ 0]
    exact h.cex_le_cex (A := V) (fun _ _ _ => rfl) hG fun τ _ => h0 τ
  have hGc1 : ∀ σ, cex μ (sep S Λ) σ G ≤ 1 := fun σ => by
    rw [← h.cex_const (sep S Λ) σ 1]
    exact h.cex_le_cex (A := V) hG (fun _ _ _ => rfl) fun τ _ => h1 τ
  have a1 := abs_integral_topMean_sub_le h hM hS hF hFU hU hUΛ hVΛ hV hG h0 h1
  have a2 := abs_integral_topMean_sub_le h hM hS hF hFU hU hUΛ (V := sep S Λ) (fun x hx => (mem_sep.1 hx).1)
    (fun x hx => hSD x (mem_sep.1 hx).2) (dependsOn_cex μ (sep S Λ) G) hGc0 hGc1
  have a3 : ∫ σ, topMean μ S Λ F σ * cex μ (sep S Λ) σ G ∂μ = ∫ σ, topMean μ S Λ F σ * G σ ∂μ := by
    have := integral_cex_mul h (sep S Λ) hG (dependsOn_topMean (μ := μ) S Λ F)
    simpa only [mul_comm] using this
  have a4 : ∫ σ, cex μ (sep S Λ) σ F * cex μ (sep S Λ) σ G ∂μ = ∫ σ, F σ * cex μ (sep S Λ) σ G ∂μ :=
    integral_cex_mul h (sep S Λ) hFU (dependsOn_cex μ (sep S Λ) G)
  rw [a3] at a2
  rw [a4, Real.dist_eq]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- Every function of finitely many spins is a difference of two increasing ones. -/
theorem exists_monotone_sub {F : Config → ℝ} (hFU : DependsOn F (U : Set Site)) :
    ∃ F₁ F₂ : Config → ℝ, Monotone F₁ ∧ Monotone F₂ ∧ DependsOn F₁ (U : Set Site) ∧ DependsOn F₂ (U : Set Site) ∧
      ∀ σ, F σ = F₁ σ - F₂ σ := by
  classical
  obtain ⟨b, hb⟩ := LatticeGibbs.Local.exists_bound ⟨U, fun σ τ hs => hFU fun x hx => hs x hx⟩
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb fun _ => true)
  let n : Config → ℝ := fun σ => ∑ x ∈ U, if σ x then (1 : ℝ) else 0
  have hstep : ∀ σ τ : Config, σ ≤ τ → ∀ x, (if σ x then (1 : ℝ) else 0) ≤ if τ x then 1 else 0 := fun σ τ hs x => by
    have h1 := hs x
    revert h1
    cases σ x <;> cases τ x <;> intro h1
    · exact le_rfl
    · simp
    · exact absurd (Bool.eq_true_of_true_le h1) (by simp)
    · exact le_rfl
  have hn : Monotone n := fun σ τ hs => Finset.sum_le_sum fun x _ => hstep σ τ hs x
  have hnU : DependsOn n (U : Set Site) := fun σ τ hs => Finset.sum_congr rfl fun x hx => by rw [hs x hx]
  refine ⟨fun σ => F σ + 2 * b * n σ, fun σ => 2 * b * n σ, fun σ τ hs => ?_,
    fun σ τ hs => mul_le_mul_of_nonneg_left (hn hs) (by positivity),
    dependsOn_op₂ (· + ·) hFU (dependsOn_op (2 * b * ·) hnU), dependsOn_op (2 * b * ·) hnU, fun σ => by ring⟩
  change F σ + 2 * b * n σ ≤ F τ + 2 * b * n τ
  by_cases heq : ∀ x ∈ U, σ x = τ x
  · rw [hFU fun x hx => heq x hx, hnU fun x hx => heq x hx]
  · push Not at heq
    obtain ⟨x, hx, hne⟩ := heq
    have h1 : n σ + 1 ≤ n τ := by
      have h2 : ∑ y ∈ U, ((if σ y then (1 : ℝ) else 0) + if y = x then 1 else 0) ≤ n τ := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx
          have h3 := hs y
          revert h3 hne
          cases σ y <;> cases τ y <;> intro hne h3
          · exact absurd rfl hne
          · simp
          · exact absurd (Bool.eq_true_of_true_le h3) (by simp)
          · exact absurd rfl hne
        · simpa [hyx] using hstep σ τ hs y
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' U x, ite_eq_left hx] at h2
      exact h2
    have h2 := abs_le.1 (hb σ)
    have h3 := abs_le.1 (hb τ)
    nlinarith [h2.2, h3.1]

/-- The Markov property for an infinite separating set `S`, disjoint from `D`, for all functions of finitely many spins. -/
theorem tendsto_integral_cex_mul_cex_of_local (h : FKGLaw μ) (hM : MarkovLaw μ) (hP : PlusState μ)
    (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) (hSD : ∀ x ∈ S, x ∉ D)
    (hFU : DependsOn F (U : Set Site)) (hU : ∀ x ∈ U, x ∈ D) {V : Finset Site} (hV : ∀ x ∈ V, x ∉ D) {G : Config → ℝ}
    (hG : DependsOn G (V : Set Site)) (h0 : ∀ σ, 0 ≤ G σ) (h1 : ∀ σ, G σ ≤ 1) :
    Tendsto (fun Λ => ∫ σ, cex μ (sep S Λ) σ F * cex μ (sep S Λ) σ G ∂μ) atTop (𝓝 (∫ σ, F σ * G σ ∂μ)) := by
  have := h.prob
  obtain ⟨F₁, F₂, hm₁, hm₂, hd₁, hd₂, hF⟩ := exists_monotone_sub hFU
  have hF' : F = fun σ => F₁ σ - F₂ σ := funext hF
  have hi : ∀ {F : Config → ℝ}, DependsOn F (U : Set Site) → Integrable (fun σ => F σ * G σ) μ := fun hd =>
    integrable_of_dependsOn μ (A := U ∪ V) (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hd)
      (dependsOn_mono Finset.subset_union_right hG))
  have hic : ∀ (F : Config → ℝ) (Λ : Finset Site), Integrable (fun σ => cex μ (sep S Λ) σ F * cex μ (sep S Λ) σ G) μ := fun F Λ =>
    integrable_of_dependsOn μ (A := sep S Λ) (dependsOn_op₂ (· * ·) (dependsOn_cex μ _ F) (dependsOn_cex μ _ G))
  have h3 : ∫ σ, F σ * G σ ∂μ = ∫ σ, F₁ σ * G σ ∂μ - ∫ σ, F₂ σ * G σ ∂μ := by
    rw [← integral_sub (hi hd₁) (hi hd₂)]
    exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [hF σ, sub_mul])
  rw [h3]
  refine ((tendsto_integral_cex_mul_cex h hM hP hS hSD hm₁ hd₁ hU hV hG h0 h1).sub
    (tendsto_integral_cex_mul_cex h hM hP hS hSD hm₂ hd₂ hU hV hG h0 h1)).congr fun Λ => ?_
  rw [← integral_sub (hic _ _) (hic _ _)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  rw [hF', h.cex_sub _ _ hd₁ hd₂, sub_mul]

end

end IsingParticleCounting
