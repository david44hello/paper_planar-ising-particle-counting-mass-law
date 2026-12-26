-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.DistantReveal
public import IsingParticleCounting.Proofs.SeparatorMany
public import IsingParticleCounting.Proofs.FKGPin
public import IsingParticleCounting.Proofs.GlobalMarkov

@[expose] public section

/-!
# A distant set and a unit patch: one step

`FKGLaw.patchRatio_step`: if the relative error is `κ` for two unit patches at distance `r`, and `Y(s)` is the relative error for a unit
patch and any set at distance `s`, then `Y(s) ≤ C (r e^r κ + Y(r) Y(s - r - 2))`. There is no factor `r` in the second term. The spins
on a square around the patch are revealed patch by patch.
-/

open MeasureTheory

namespace IsingParticleCounting

section General

variable {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)}

/-- Given any spins on `P`, the conditional probability of a constant assignment lies between the values for constant spins on `P`. -/
theorem FKGLaw.abs_cpr_sub_le (h : FKGLaw μ) {P U : Finset S} (e : Bool) {p E : ℝ}
    (hc : ∀ c : Bool, |cpr μ P (fun _ => c) U (fun _ => e) - p| ≤ E) (σ : S → Bool) :
    |cpr μ P σ U (fun _ => e) - p| ≤ E := by
  have h1 := abs_le.1 (hc true)
  have h2 := abs_le.1 (hc false)
  rw [abs_le]
  cases e with
  | true =>
    have h3 := h.cpr_true_mono (N := P) (n := σ) (n' := fun _ => true) (fun _ _ => Bool.le_true _) U
    have h4 := h.cpr_true_mono (N := P) (n := fun _ => false) (n' := σ) (fun _ _ => Bool.false_le _) U
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  | false =>
    have h3 := h.cpr_false_anti (N := P) (n := σ) (n' := fun _ => true) (fun _ _ => Bool.le_true _) U
    have h4 := h.cpr_false_anti (N := P) (n := fun _ => false) (n' := σ) (fun _ _ => Bool.false_le _) U
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Revealing the spins on `b` changes the conditional probability of an assignment on `V` at most by the factor `e^Γ`. -/
theorem FKGLaw.cpr_union_le (h : FKGLaw μ) (N : Finset S) (σ : S → Bool) {b V : Finset S} (hbV : Disjoint b V) (ζ : S → Bool) :
    cpr μ (N ∪ b) σ V ζ ≤ Real.exp (Gam μ N σ b V) * cpr μ N σ V ζ := by
  have h1 := (h.density_bounds N σ hbV σ ζ).2
  rw [h.cpr_union] at h1
  have e1 : cpr μ N σ b (b.piecewise σ ζ) = cpr μ N σ b σ :=
    cpr_congr μ (fun _ _ => rfl) fun x hx _ => by simp [hx]
  have e2 : cpr μ (N ∪ b) (N.piecewise σ (b.piecewise σ ζ)) V (b.piecewise σ ζ) = cpr μ (N ∪ b) σ V ζ := by
    refine cpr_congr μ (fun x hx => ?_) fun x hx _ => ?_
    · by_cases hN : x ∈ N
      · simp [hN]
      · have hb : x ∈ b := (Finset.mem_union.1 hx).resolve_left hN
        simp [hN, hb]
    · simp [Finset.disjoint_right.1 hbV hx]
  rw [e1, e2] at h1
  have hp := h.cpr_pos N σ b σ
  refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hp
  ring

end General

section Planar

variable {μ : Measure Config}

/-- The mean of a function of the spins on `N` times a conditional probability given these spins. -/
theorem FKGLaw.integral_mul_cpr (h : FKGLaw μ) {N V : Finset Site} (hV : Disjoint V N) (ζ : Config) {G : Config → ℝ}
    (hG : DependsOn G (N : Set Site)) : ∫ σ, G σ * cpr μ N σ V ζ ∂μ = ∫ σ in cyl V ζ, G σ ∂μ := by
  have h1 := integral_cex_mul h N (dependsOn_indicator_cyl V ζ) hG
  have e1 : ∀ σ, G σ * cpr μ N σ V ζ = cex μ N σ ((cyl V ζ).indicator fun _ => 1) * G σ := fun σ => by
    rw [h.cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hV, mul_comm]
  rw [← integral_indicator (measurableSet_cyl V ζ), integral_congr_ae (Filter.Eventually.of_forall e1), h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  by_cases hσ : σ ∈ cyl V ζ <;> simp [hσ]

/-- The sets `b j`, `j ∈ J`, in a sequence. -/
theorem exists_sequence {ι S : Type*} [DecidableEq S] (J : Finset ι) (b : ι → Finset S) :
    ∃ b' : ℕ → Finset S, (∀ i < J.card, ∃ j ∈ J, b' i = b j) ∧ (Finset.range J.card).biUnion b' = J.biUnion b := by
  classical
  refine ⟨fun i => if hi : i < J.card then b (J.equivFin.symm ⟨i, hi⟩) else ∅, fun i hi => ?_, ?_⟩
  · exact ⟨_, (J.equivFin.symm ⟨i, hi⟩).2, by simp [hi]⟩
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, hx⟩
      rw [dite_eq_left hi] at hx
      exact ⟨_, (J.equivFin.symm ⟨i, hi⟩).2, hx⟩
    · rintro ⟨j, hj, hx⟩
      refine ⟨J.equivFin ⟨j, hj⟩, (J.equivFin ⟨j, hj⟩).2, ?_⟩
      rw [dite_eq_left (J.equivFin ⟨j, hj⟩).2]
      simpa using hx

/-- A set covered by one unit square lies in a square of radius one. -/
theorem exists_center {R : ℕ} (hR : 1 ≤ R) {U : Finset Site} (hU : CoveredBy R 1 (U : Set Site)) :
    ∃ x : Site, ∀ y ∈ U, siteDist R x y ≤ 1 := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨(0, 0), by simp⟩
  · obtain ⟨c, hc⟩ := hU
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    refine ⟨x, fun y hy => ?_⟩
    obtain ⟨i, h1, h2⟩ := hc x hx
    obtain ⟨j, h3, h4⟩ := hc y hy
    have hij : j = i := Subsingleton.elim _ _
    subst hij
    rw [siteDist, div_le_one hR0]
    push_cast
    have e1 : ∀ s t c : ℝ, |s / R - c| ≤ 1 / 2 → |t / R - c| ≤ 1 / 2 → |s - t| ≤ R := by
      intro s t c hs ht
      have h5 : |s / R - t / R| ≤ 1 := by
        rw [abs_le] at hs ht ⊢
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rwa [← sub_div, abs_div, abs_of_pos hR0, div_le_one hR0] at h5
    exact max_le (e1 _ _ _ h1 h3) (e1 _ _ _ h2 h4)

theorem LocalBound.nonneg {R : ℕ} {C₀ : ℝ} (hL : LocalBound C₀ R μ) (h : FKGLaw μ) (hR : 1 ≤ R) : 0 ≤ C₀ := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  exact (h.Gam_nonneg ∅ (fun _ => true) ∅ ∅).trans
    (hL 1 (0, 0) ∅ ∅ ∅ _ (inv_le_one_of_one_le₀ hR1) le_rfl (by simp) fun x hx => by simp at hx)

/-- The cross ratio of a unit patch and a set at distance at least one half is bounded. -/
theorem LocalBound.patch {R : ℕ} {C₀ : ℝ} (hL : LocalBound C₀ R μ) (hR : 1 ≤ R) (N : Finset Site) (n : Config) {U V : Finset Site}
    (hU : CoveredBy R 1 (U : Set Site)) {d : ℝ} (hd : 1 / 2 ≤ d) (hUV : FarApart R d (U : Set Site) V) : Gam μ N n U V ≤ C₀ := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨x, hx⟩ := exists_center hR hU
  exact hL 1 x N U V n (inv_le_one_of_one_le₀ hR1) le_rfl hx fun a ha b hb => hd.trans (hUV a ha b hb)

theorem TwoPatchRatio.nonneg {R : ℕ} {s κ : ℝ} (hK : TwoPatchRatio R μ s κ) (h : FKGLaw μ) : 0 ≤ κ := by
  have := h.prob
  have key := hK ∅ ∅ ⟨fun _ => (0, 0), fun x hx => by simp at hx⟩ ⟨fun _ => (0, 0), fun x hx => by simp at hx⟩
    (fun x hx => by simp at hx) true true
  simpa [pr_empty] using key

end Planar

end IsingParticleCounting
