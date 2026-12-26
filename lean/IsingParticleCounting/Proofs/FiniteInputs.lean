-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.FiniteRegion
public import IsingParticleCounting.Proofs.SeparatorShell
public import IsingParticleCounting.Proofs.RowSpace

@[expose] public section

/-!
# Bounded cross ratios in infinite volume, and the law given a constant boundary

The bound for the cross ratios in finite sets passes to the infinite-volume law with any pins (`localBound_of_cross`). In a finite set it
bounds the influence of the boundary on sets away from it (`pinInfl_le_of_cross`). The spins in a finite set `Λ`, given constant spins on
its outer boundary, have the law in `Λ` (`cex_outerBdry_const`).
-/

open LatticeGibbs MeasureTheory Filter Topology

namespace IsingParticleCounting

theorem finMean_true_eq (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (F : Config → ℝ) :
    finMean β h Λ (fun _ => true) F = boxMean (nnCoupling β) .plus h Λ F := by
  have e1 : bdField β h Λ (fun _ => true) = boxField (nnCoupling β) .plus h Λ := by
    funext x
    have h1 : ∑' y, nnCoupling β (x : Site) y = ∑ y ∈ nbrs x, β := by
      rw [tsum_eq_sum (s := nbrs x) fun y hy => nnCoupling_eq_zero fun hh => hy (mem_nbrs.2 hh)]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left (mem_nbrs.1 hy)
    have h2 : ∑ y ∈ Λ, nnCoupling β (x : Site) y = ∑ y ∈ nbrs x ∩ Λ, β := by
      symm
      refine Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun y hy => ?_) fun y hy =>
        (ite_eq_left (mem_nbrs.1 (Finset.mem_inter.1 hy).1)).symm
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hy
      exact nnCoupling_eq_zero fun hh => h4 (Finset.mem_inter.2 ⟨mem_nbrs.2 hh, h3⟩)
    have h3 : ∑ y ∈ nbrs (x : Site) ∩ Λ, β + ∑ y ∈ nbrs (x : Site) \ Λ, β = ∑ y ∈ nbrs (x : Site), β := by
      rw [add_comm, ← Finset.sdiff_inter_self_left, Finset.sum_sdiff Finset.inter_subset_left]
    change h x + ∑ y ∈ nbrs x \ Λ, β * spin true = h x + (∑' y, nnCoupling β (x : Site) y - ∑ y ∈ Λ, nnCoupling β (x : Site) y)
    rw [h1, h2, ← h3]
    simp [spin]
  unfold finMean boxMean
  rw [e1]
  rfl

variable {β : ℝ} {h : Site → ℝ}

theorem finPr_pos (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) {A : Finset Site} (hA : A ⊆ Λ) (ξ : Config) :
    0 < finPr β h Λ τ A ξ := by
  refine div_pos (Finset.sum_pos' (fun σ _ => mul_nonneg (weight_pos _ _ σ).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    ⟨fun x => ξ x, Finset.mem_univ _, mul_pos (weight_pos _ _ _) ?_⟩) (partitionFn_pos _ _)
  change 0 < (cyl A ξ).indicator (fun _ => (1 : ℝ)) (extendBy Λ τ fun x => ξ x)
  rw [Set.indicator_of_mem fun x hx => extendBy_mem _ (hA hx)]
  exact one_pos

/-- A conditional probability in a finite set. -/
theorem finPr_region (β : ℝ) (h : Site → ℝ) {Λ Δ : Finset Site} (hΛ : Λ ⊆ Δ) (τ n : Config) {N : Finset Site} (hN : N ⊆ Δ)
    (hNΛ : Disjoint N Λ) (hnb : ∀ x ∈ Λ, ∀ y, Adj x y → y ∉ Λ → y ∈ Δ → y ∈ N) {A : Finset Site} (hA : A ⊆ Λ) (ξ : Config) :
    finPr β h Δ τ (N ∪ A) (N.piecewise n ξ) = finPr β h Δ τ N n * finPr β h Λ (N.piecewise n τ) A ξ := by
  have hAN : A \ N = A := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2 fun x hx hxN => Finset.disjoint_left.1 hNΛ hxN (hA hx))
  have := finMean_region β h hΛ τ n hN hNΛ hnb (F := (cyl A ξ).indicator fun _ => 1)
    (dependsOn_mono hA (dependsOn_indicator_cyl A ξ))
  have e1 : finPr β h Λ (N.piecewise n τ) A ξ = finMean β h Λ (N.piecewise n τ) ((cyl A ξ).indicator fun _ => 1) := rfl
  rw [e1, ← this, finPr]
  congr 1
  funext σ
  rw [cyl_union, hAN]
  by_cases h1 : σ ∈ cyl N n <;> by_cases h2 : σ ∈ cyl A ξ <;> simp [h1, h2]

/-- The law in `Λ` depends on the values at the outer boundary of `Λ` only. -/
theorem finMean_congr_bd (β : ℝ) (h : Site → ℝ) {Λ : Finset Site} {τ τ' : Config} (hτ : ∀ y ∈ outerBdry Λ, τ y = τ' y) {F : Config → ℝ}
    (hF : DependsOn F (Λ : Set Site)) : finMean β h Λ τ F = finMean β h Λ τ' F := by
  have e1 : bdField β h Λ τ = bdField β h Λ τ' :=
    funext fun x => bdField_congr β h x fun y hxy hy => hτ y (mem_outerBdry.2 ⟨hy, x, x.2, hxy⟩)
  unfold finMean
  rw [e1]
  congr 1
  funext σ
  refine hF fun x hx => ?_
  rw [extendBy_mem σ hx, extendBy_mem σ hx]

theorem finPr_congr_bd (β : ℝ) (h : Site → ℝ) {Λ : Finset Site} {τ τ' : Config} (hτ : ∀ y ∈ outerBdry Λ, τ y = τ' y) {A : Finset Site}
    (hA : A ⊆ Λ) (ξ : Config) : finPr β h Λ τ A ξ = finPr β h Λ τ' A ξ :=
  finMean_congr_bd β h hτ (dependsOn_mono hA (dependsOn_indicator_cyl A ξ))

theorem sum_finPr (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) (A : Finset Site) : ∑ ξ ∈ asg A, finPr β h Λ τ A ξ = 1 := by
  have h1 : (fun _ : Config => (1 : ℝ)) = fun σ => ∑ ξ ∈ asg A, (cyl A ξ).indicator (fun _ => (1 : ℝ)) σ :=
    eq_sum_indicator (A := A) fun _ _ _ => rfl
  have h2 : finMean β h Λ τ (fun _ => 1) = 1 := gibbsMean_const _ _ _
  rw [← h2, h1]
  exact (gibbsMean_sum _ _ (asg A) fun ξ σ => (cyl A ξ).indicator (fun _ => (1 : ℝ)) (extendBy Λ τ σ)).symm

/-- The influence of the boundary on plus spins in a set `B` away from it is bounded. -/
theorem pinInfl_le_of_cross {C₀ : ℝ} {R : ℕ} (hC : CrossBound C₀ R) {r : ℝ} (hr : (R : ℝ)⁻¹ ≤ r) (hr1 : r ≤ 1) (x : Site)
    (h : Site → ℝ) {Λ B : Finset Site} (hB : B ⊆ Λ) (hBx : B ⊆ Qr R r x) (hd : FarApart R (r / 2) (B : Set Site) (outerBdry Λ)) :
    pinInfl (betaR R) h Λ B ≤ C₀ := by
  classical
  set N := outerBdry Λ with hN
  set β := betaR R with hβ
  have hNΛ : Disjoint N Λ := Finset.disjoint_left.2 fun y hy => (mem_outerBdry.1 hy).1
  have hBN : Disjoint B N := Finset.disjoint_left.2 fun y hy hyN => Finset.disjoint_left.1 hNΛ hyN (hB hy)
  let τ : Config := fun _ => true
  have key : ∀ (e : Bool) (ξ : Config), finPr β h (Λ ∪ N) τ (B ∪ N) (B.piecewise ξ fun _ => e) =
      finPr β h (Λ ∪ N) τ N (fun _ => e) * finPr β h Λ (fun _ => e) B ξ := by
    intro e ξ
    have h1 := finPr_region β h (Finset.subset_union_left : Λ ⊆ Λ ∪ N) τ (fun _ => e) (Finset.subset_union_right) hNΛ
      (fun y hy z hyz hz _ => mem_outerBdry.2 ⟨hz, y, hy, hyz⟩) hB ξ
    rw [finPr_congr_bd β h (τ' := fun _ => e) (fun y hy => Finset.piecewise_eq_of_mem _ _ _ hy) hB] at h1
    rw [← h1, finPr, finPr, Finset.union_comm B N]
    congr 2
    refine cyl_congr fun y hy => ?_
    by_cases hyB : y ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hyB, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hBN hyB)]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hyB, Finset.piecewise_eq_of_mem _ _ _ ((Finset.mem_union.1 hy).resolve_right hyB)]
  have hq : ∀ e : Bool, 0 < finPr β h (Λ ∪ N) τ N fun _ => e := fun e => finPr_pos β h _ _ Finset.subset_union_right _
  have hp : ∀ e : Bool, 0 < finPr β h Λ (fun _ => e) B fun _ => true := fun e => finPr_pos β h _ _ hB _
  have hstep : ∀ ξ : Config, finPr β h Λ (fun _ => true) B (fun _ => true) * finPr β h Λ (fun _ => false) B ξ ≤
      Real.exp C₀ * finPr β h Λ (fun _ => false) B (fun _ => true) * finPr β h Λ (fun _ => true) B ξ := by
    intro ξ
    have h1 := hC r x h (Λ ∪ N) B N τ hr hr1 (hB.trans Finset.subset_union_left) Finset.subset_union_right hBx hd (fun _ => true) ξ
      (fun _ => true) fun _ => false
    rw [key, key, key, key] at h1
    refine le_of_mul_le_mul_left ?_ (mul_pos (hq true) (hq false))
    calc _ = _ := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun ξ (_ : ξ ∈ asg B) => hstep ξ
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_finPr, sum_finPr, mul_one, mul_one] at hsum
  rw [pinInfl, Real.log_le_iff_le_exp (div_pos (hp true) (hp false)), div_le_iff₀ (hp false)]
  exact hsum

/-- **Bounded cross ratios in infinite volume**, for all pins. -/
theorem localBound_of_cross {C₀ : ℝ} {R : ℕ} (hC : CrossBound C₀ R) (hR : 1 ≤ R) {u : ℝ} (hu : 0 ≤ u) : LocalBound C₀ R (law u R) := by
  classical
  obtain ⟨μ, hμ, hlaw⟩ := exists_law hu R
  have hfkg := law_fkg hu R
  rw [hlaw] at hfkg ⊢
  intro r x N U V n hr hr1 hUx hUV
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hr0 : 0 < r := (inv_pos.2 hR0).trans_le hr
  have hUVd : Disjoint U V := hUV.disjoint (by linarith)
  set β := betaR R
  set t := u * (R : ℝ) ^ (-(15 / 8 : ℝ))
  have hlim : ∀ b c : Bool, Tendsto (fun Δ => finPr β (fun _ => t) Δ (fun _ => true) (N ∪ (U ∪ V)) (N.piecewise n (two U b c))) atTop
      (𝓝 (pr (μ : Measure Config) (N ∪ (U ∪ V)) (N.piecewise n (two U b c)))) := fun b c =>
    (tendsto_boxPr hμ _ _).congr fun Δ => (finMean_true_eq β _ Δ _).symm
  have hle : pr (μ : Measure Config) (N ∪ (U ∪ V)) (N.piecewise n (two U true true)) *
      pr (μ : Measure Config) (N ∪ (U ∪ V)) (N.piecewise n (two U false false)) ≤
      Real.exp C₀ * (pr (μ : Measure Config) (N ∪ (U ∪ V)) (N.piecewise n (two U true false)) *
        pr (μ : Measure Config) (N ∪ (U ∪ V)) (N.piecewise n (two U false true))) := by
    refine le_of_tendsto_of_tendsto ((hlim true true).mul (hlim false false)) (((hlim true false).mul (hlim false true)).const_mul _) ?_
    filter_upwards [eventually_ge_atTop (N ∪ (U ∪ V))] with Δ hΔ
    have hNΔ : N ⊆ Δ := Finset.subset_union_left.trans hΔ
    have hsub : (U \ N) ∪ (V \ N) ⊆ Δ \ N := by
      rw [← Finset.union_sdiff_distrib]
      exact Finset.sdiff_subset_sdiff (Finset.subset_union_right.trans hΔ) le_rfl
    have hf : ∀ b c : Bool, finPr β (fun _ => t) Δ (fun _ => true) (N ∪ (U ∪ V)) (N.piecewise n (two U b c)) =
        finPr β (fun _ => t) Δ (fun _ => true) N n * finPr β (fun _ => t) (Δ \ N) (N.piecewise n fun _ => true) ((U \ N) ∪ (V \ N))
          ((U \ N).piecewise (fun _ => b) fun _ => c) := by
      intro b c
      have h1 := finPr_region β (fun _ => t) (Finset.sdiff_subset : Δ \ N ⊆ Δ) (fun _ => true) n hNΔ Finset.disjoint_sdiff
        (fun y _ z _ hz hzΔ => by
          by_contra hzN
          exact hz (Finset.mem_sdiff.2 ⟨hzΔ, hzN⟩)) hsub ((U \ N).piecewise (fun _ => b) fun _ => c)
      rw [← h1, ← Finset.union_sdiff_distrib, Finset.union_sdiff_self_eq_union, finPr, finPr]
      congr 2
      refine cyl_congr fun y _ => ?_
      by_cases hyN : y ∈ N
      · simp [hyN]
      · by_cases hyU : y ∈ U <;> simp [hyN, hyU, two]
    have h2 := hC r x (fun _ => t) (Δ \ N) (U \ N) (V \ N) (N.piecewise n fun _ => true) hr hr1
      (Finset.subset_union_left.trans hsub) (Finset.subset_union_right.trans hsub)
      (fun y hy => (mem_Qr hR hr0.le).2 (hUx y (Finset.mem_sdiff.1 hy).1))
      (fun y hy z hz => hUV y (Finset.mem_sdiff.1 hy).1 z (Finset.mem_sdiff.1 hz).1) (fun _ => true) (fun _ => false) (fun _ => true)
      fun _ => false
    simp only [hf]
    have h3 := finPr_pos β (fun _ => t) Δ (fun _ => true) hNΔ n
    calc _ = finPr β (fun _ => t) Δ (fun _ => true) N n ^ 2 * _ := by rw [sq]; ring
      _ ≤ finPr β (fun _ => t) Δ (fun _ => true) N n ^ 2 * _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have hpN := hfkg.pos N n
  have hc := fun b c => hfkg.cpr_pos N n (U ∪ V) (two U b c)
  rw [Gam, Real.log_le_iff_le_exp (div_pos (mul_pos (hc _ _) (hc _ _)) (mul_pos (hc _ _) (hc _ _))),
    div_le_iff₀ (mul_pos (hc _ _) (hc _ _))]
  unfold cpr
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hle (mul_pos hpN hpN).le

/-- Given constant spins on the outer boundary of `Λ`, the spins in `Λ` have the law in `Λ` with these spins outside. -/
theorem cex_outerBdry_const {β t : ℝ} {μ : ProbabilityMeasure Config} (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (hμ : IsLimit (nnCoupling β) .plus (fun _ => t) μ) (Λ : Finset Site) (e : Bool) {F : Config → ℝ} (hF : DependsOn F (Λ : Set Site)) :
    cex (μ : Measure Config) (outerBdry Λ) (fun _ => e) F = finMean β (fun _ => t) Λ (fun _ => e) F := by
  classical
  have hloc : Local F := ⟨Λ, fun σ τ hs => hF fun x hx => hs x hx⟩
  have hprod : Local fun σ => (cyl (outerBdry Λ) fun _ => e).indicator (fun _ => (1 : ℝ)) σ * F σ :=
    (local_indicator_cyl (outerBdry Λ) fun _ => e).prod hloc
  have h1 := hμ _ hprod
  have h2 := (tendsto_boxPr hμ (outerBdry Λ) fun _ => e).mul_const (finMean β (fun _ => t) Λ (fun _ => e) F)
  have h3 := tendsto_nhds_unique_of_eventuallyEq h1 h2 ((eventually_ge_atTop (Λ ∪ outerBdry Λ)).mono fun Δ hΔ => by
    have h4 := finMean_region β (fun _ => t) (Finset.subset_union_left.trans hΔ) (fun _ => true) (fun _ => e)
      (Finset.subset_union_right.trans hΔ) (Finset.disjoint_left.2 fun y hy => (mem_outerBdry.1 hy).1)
      (fun y hy z hyz hz _ => mem_outerBdry.2 ⟨hz, y, hy, hyz⟩) hF
    rw [finMean_true_eq, finPr, finMean_true_eq,
      finMean_congr_bd β _ (τ' := fun _ => e) (fun y hy => Finset.piecewise_eq_of_mem _ _ _ hy) hF] at h4
    exact h4)
  have h4 : ∫ σ in cyl (outerBdry Λ) fun _ => e, F σ ∂(μ : Measure Config) =
      ∫ σ, (cyl (outerBdry Λ) fun _ => e).indicator (fun _ => (1 : ℝ)) σ * F σ ∂(μ : Measure Config) := by
    rw [← integral_indicator (measurableSet_cyl _ _)]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    by_cases hσ : σ ∈ cyl (outerBdry Λ) fun _ => e <;> simp [hσ]
  rw [cex, h4, h3, mul_comm, mul_div_assoc, div_self (pr_pos hβ ht hμ _ _).ne', mul_one]

end IsingParticleCounting
