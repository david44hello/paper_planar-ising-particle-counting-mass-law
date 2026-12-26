-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FKGTotalVariation
public import IsingParticleCounting.Proofs.DistantStep

@[expose] public section

/-!
# From the influence on plus spins to both signs

Let `M` be a set that surrounds a region, and `T` a set in the region that separates a unit patch `U` from `M`. If the logarithm of the
quotient of the probabilities of plus spins on `T`, given plus or minus spins on `M`, is at most `y`, then the total variation distance of
the two laws on `T` is at most `y` (`FKGLaw.abs_cex_sub_le_log`). So the probability of either constant sign on `U` changes at most by a
constant times `y`, relative to its value, if spins outside the region are fixed (`patchRatio_of_ring`).
-/

open MeasureTheory

namespace IsingParticleCounting

section General

variable {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)}

/-- The laws on `C`, given plus or minus spins on `M`, differ in total variation at most by the logarithm of the quotient of the
probabilities of plus spins on `C`. -/
theorem FKGLaw.abs_cex_sub_le_log (h : FKGLaw μ) {M C : Finset S} (hC : Disjoint C M) {f : (S → Bool) → ℝ}
    (hf : DependsOn f (C : Set S)) (h0 : ∀ σ, 0 ≤ f σ) (h1 : ∀ σ, f σ ≤ 1) :
    |cex μ M (fun _ => true) f - cex μ M (fun _ => false) f| ≤
      Real.log (cpr μ M (fun _ => true) C (fun _ => true) / cpr μ M (fun _ => false) C fun _ => true) := by
  have := h.prob
  have hz : ∀ x ∈ M, (fun _ : S => false) x ≤ (fun _ : S => true) x := fun _ _ => Bool.false_le _
  set p := cpr μ M (fun _ => true) C fun _ => true
  set q := cpr μ M (fun _ => false) C fun _ => true
  have hp : 0 < p := h.cpr_pos _ _ _ _
  have hq : 0 < q := h.cpr_pos _ _ _ _
  have hqp : q ≤ p := h.cpr_true_mono (fun _ _ => Bool.false_le _) C
  set θ := tilt μ M (fun _ => false) (fun _ => true) C with hθ
  have hmax : ∀ σ, θ σ ≤ (p - q) / (p + q) := by
    intro σ
    have := h.tilt_mono hz C (σ := σ) (τ := fun _ => true) fun _ _ => Bool.le_true _
    simpa [hθ, tilt] using this
  have hm0 : 0 ≤ (p - q) / (p + q) := div_nonneg (by linarith) (by linarith)
  -- the mean of the tilt vanishes
  have hmean : mix μ M (fun _ => false) (fun _ => true) θ = 0 := by
    have := h.mix_tilt_mul (z := fun _ => false) (z' := fun _ => true) hC (G := fun _ => 1) fun _ _ _ => rfl
    simpa [h.cex_const] using this
  have hθd : DependsOn θ (C : Set S) := dependsOn_tilt μ M _ _ C
  have hlin : mix μ M (fun _ => false) (fun _ => true) (fun σ => |θ σ|) ≤
      mix μ M (fun _ => false) (fun _ => true) fun σ => 2 * ((p - q) / (p + q)) - θ σ := by
    unfold mix
    have hd1 : DependsOn (fun σ => |θ σ|) (C : Set S) := dependsOn_op (fun t => |t|) hθd
    have hd2 : DependsOn (fun σ => 2 * ((p - q) / (p + q)) - θ σ) (C : Set S) := dependsOn_op (fun t => 2 * ((p - q) / (p + q)) - t) hθd
    have hpt : ∀ σ, |θ σ| ≤ 2 * ((p - q) / (p + q)) - θ σ := fun σ => by
      have := hmax σ
      rw [abs_le]
      constructor <;> linarith
    have h2 := h.cex_le_cex (N := M) (n := fun _ => false) hd1 hd2 fun σ _ => hpt σ
    have h3 := h.cex_le_cex (N := M) (n := fun _ => true) hd1 hd2 fun σ _ => hpt σ
    linarith
  have hsub : mix μ M (fun _ => false) (fun _ => true) (fun σ => 2 * ((p - q) / (p + q)) - θ σ) =
      2 * ((p - q) / (p + q)) - mix μ M (fun _ => false) (fun _ => true) θ := by
    unfold mix
    have hc : DependsOn (fun _ : S → Bool => 2 * ((p - q) / (p + q))) (C : Set S) := fun _ _ _ => rfl
    rw [h.cex_sub M _ hc hθd, h.cex_sub M _ hc hθd, h.cex_const, h.cex_const]
    ring
  have hlog : 2 * ((p - q) / (p + q)) ≤ Real.log (p / q) := by
    have h2 := monotoneOn_half_log_sub (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (div_pos hp hq)) ((one_le_div hq).2 hqp)
    simp only [Real.log_one, sub_self, zero_div] at h2
    have h3 : (p / q - 1) / (p / q + 1) = (p - q) / (p + q) := by field_simp
    rw [h3] at h2
    linarith
  refine (h.abs_cex_sub_le_mix hC hf h0 h1).trans (hlin.trans ?_)
  rw [hsub, hmean, sub_zero]
  exact hlog

end General

variable {μ : Measure Config}

/-- **Both signs.** Let the region `D` contain the unit patch `U`, let `M` contain the ends of all bonds between `D` and its complement, and
let `T ⊆ D` separate `U` from the complement of a smaller region `D'`. Then the relative error for `U` and a set `V` outside `D` is at
most `e^{C₀}` times the influence of `M` on plus spins on `T`. -/
theorem patchRatio_of_ring {R : ℕ} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} (hL : LocalBound C₀ R μ) (hR : 1 ≤ R)
    {U V T M : Finset Site} {D D' : Set Site} (hU : CoveredBy R 1 (U : Set Site)) (hUT : FarApart R (1 / 2) (U : Set Site) T)
    (hUD' : ∀ x ∈ U, x ∈ D') (hDD : D' ⊆ D) (hMD : ∀ x ∈ M, x ∉ D) (hVD : ∀ x ∈ V, x ∉ D) (hTD : ∀ x ∈ T, x ∈ D)
    (hedge : ∀ x y, Adj x y → x ∈ D → y ∉ D → y ∈ M) (hedge' : ∀ x y, Adj x y → x ∈ D' → y ∉ D' → y ∈ T) (b c : Bool) :
    |pr μ (U ∪ V) (two U b c) - pr μ U (fun _ => b) * pr μ V (fun _ => c)| ≤
      Real.exp C₀ * Real.log (cpr μ M (fun _ => true) T (fun _ => true) / cpr μ M (fun _ => false) T fun _ => true) *
        (pr μ U (fun _ => b) * pr μ V (fun _ => c)) := by
  have := h.prob
  set y := Real.log (cpr μ M (fun _ => true) T (fun _ => true) / cpr μ M (fun _ => false) T fun _ => true)
  have hUD : ∀ x ∈ U, x ∈ D := fun x hx => hDD (hUD' x hx)
  have hUV : Disjoint U V := Finset.disjoint_left.2 fun x hx hxV => hVD x hxV (hUD x hx)
  have hUM : Disjoint U M := Finset.disjoint_left.2 fun x hx hxM => hMD x hxM (hUD x hx)
  have hTM : Disjoint T M := Finset.disjoint_left.2 fun x hx hxM => hMD x hxM (hTD x hx)
  have hUTd : Disjoint U T := hUT.disjoint (by norm_num)
  rw [h.ratio_iff hUV]
  have hpU := h.pos U fun _ => b
  have hE := Real.exp_pos C₀
  -- the conditional probability given the spins on `T`
  let φ : Config → ℝ := fun σ => cpr μ T σ U fun _ => b
  have hφd : DependsOn φ (T : Set Site) := dependsOn_cpr_left μ T U _
  have hφ1 : ∀ σ, φ σ ≤ Real.exp C₀ * pr μ U fun _ => b := by
    intro σ
    have h1 := h.cpr_union_le ∅ σ hUTd.symm fun _ => b
    rw [Finset.empty_union, h.cpr_empty] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hpU.le)
    rw [Gam_comm μ ∅ σ hUTd.symm]
    exact hL.patch hR ∅ σ hU le_rfl hUT
  have hmark : ∀ e : Bool, cpr μ M (fun _ => e) U (fun _ => b) = cex μ M (fun _ => e) φ := by
    intro e
    have hsep : ∀ σ, pr μ (T ∪ U ∪ M) σ * pr μ T σ = pr μ (T ∪ U) σ * pr μ (T ∪ M) σ :=
      hM D' T U M hUD' (fun x hx hxD => hMD x hx (hDD hxD)) fun x z hxz hx hz => Or.inr (hedge' x z hxz hx hz)
    rw [← h.cex_cpr M (fun _ => e) hUTd fun _ => b]
    refine h.cex_congr_fun fun σ _ => ?_
    rw [Finset.union_comm M T, h.cpr_eq_of_sep hUM hsep]
  have hdiff : |cpr μ M (fun _ => true) U (fun _ => b) - cpr μ M (fun _ => false) U (fun _ => b)| ≤
      Real.exp C₀ * y * pr μ U fun _ => b := by
    set K := Real.exp C₀ * pr μ U fun _ => b with hK
    have hK0 : 0 < K := mul_pos hE hpU
    have h1 := h.abs_cex_sub_le_log hTM (f := fun σ => K⁻¹ * φ σ) (dependsOn_op (fun t => K⁻¹ * t) hφd)
      (fun σ => mul_nonneg (inv_pos.2 hK0).le (cpr_nonneg _ _ _ _ _)) fun σ => by
        rw [inv_mul_le_iff₀ hK0, mul_one]; exact hφ1 σ
    rw [h.cex_const_mul, h.cex_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hK0), inv_mul_le_iff₀ hK0] at h1
    rw [hmark, hmark]
    refine h1.trans (le_of_eq ?_)
    rw [hK]; ring
  -- given spins on `V`, or without any condition, the probability lies between the two values
  have hbetween : ∀ (V' : Finset Site) (n : Config), (∀ x ∈ V', x ∉ D) →
      cpr μ V' n U (fun _ => b) ∈ Set.uIcc (cpr μ M (fun _ => false) U fun _ => b) (cpr μ M (fun _ => true) U fun _ => b) := by
    intro V' n hV'
    have hUV' : Disjoint U V' := Finset.disjoint_left.2 fun x hx hxV => hV' x hxV (hUD x hx)
    have hsep : ∀ σ, pr μ (M ∪ U ∪ V') σ * pr μ M σ = pr μ (M ∪ U) σ * pr μ (M ∪ V') σ :=
      hM D M U V' hUD hV' fun x z hxz hx hz => Or.inr (hedge x z hxz hx hz)
    have h1 : ∀ e : Bool, cpr μ (V' ∪ M) (V'.piecewise n fun _ => e) U (fun _ => b) = cpr μ M (V'.piecewise n fun _ => e) U fun _ => b := by
      intro e
      rw [Finset.union_comm, h.cpr_eq_of_sep hUV' hsep]
    have h2 : ∀ σ, cpr μ V' σ U (fun _ => b) = cex μ V' σ ((cyl (U \ V') fun _ => b).indicator fun _ => 1) := fun σ => h.cpr_eq_cex _ _ _ _
    have h3 : ∀ σ, cpr μ (V' ∪ M) σ U (fun _ => b) = cex μ (V' ∪ M) σ ((cyl (U \ V') fun _ => b).indicator fun _ => 1) := fun σ => by
      rw [h.cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hUV',
        Finset.sdiff_eq_self_of_disjoint ((Finset.disjoint_union_right).2 ⟨hUV', hUM⟩)]
    rw [Set.mem_uIcc]
    cases b with
    | true =>
      left
      have h4 := h.cex_false_le_cex (FKGLaw.monotone_indicator_true _) (dependsOn_indicator_cyl (U \ V') _) V' n M
      have h5 := h.cex_le_cex_true (FKGLaw.monotone_indicator_true _) (dependsOn_indicator_cyl (U \ V') _) V' n M
      rw [← h2, ← h3, h1] at h4 h5
      exact ⟨(h.cpr_true_mono (fun _ _ => Bool.false_le _) U).trans h4, h5.trans (h.cpr_true_mono (fun _ _ => Bool.le_true _) U)⟩
    | false =>
      right
      have hmon : Monotone fun σ => -(cyl (U \ V') fun _ => false).indicator (fun _ => (1 : ℝ)) σ :=
        fun σ τ hστ => neg_le_neg (FKGLaw.antitone_indicator_false _ hστ)
      have hdep : DependsOn (fun σ => -(cyl (U \ V') fun _ => false).indicator (fun _ => (1 : ℝ)) σ) ((U \ V' : Finset Site) : Set Site) :=
        dependsOn_op (fun t => -t) (dependsOn_indicator_cyl _ _)
      have h4 := h.cex_false_le_cex hmon hdep V' n M
      have h5 := h.cex_le_cex_true hmon hdep V' n M
      rw [h.cex_neg, h.cex_neg, neg_le_neg_iff, ← h2, ← h3, h1] at h4 h5
      exact ⟨(h.cpr_false_anti (fun _ _ => Bool.le_true _) U).trans h5, h4.trans (h.cpr_false_anti (fun _ _ => Bool.false_le _) U)⟩
  have h1 := hbetween V (fun _ => c) hVD
  have h2 := hbetween ∅ (fun _ => c) (by simp)
  rw [h.cpr_empty] at h2
  refine le_trans ?_ hdiff
  rw [Set.mem_uIcc] at h1 h2
  rw [abs_le]
  rcases abs_cases (cpr μ M (fun _ => true) U (fun _ => b) - cpr μ M (fun _ => false) U (fun _ => b)) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end IsingParticleCounting
