-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.LocalMix
public import IsingParticleCounting.Proofs.FKGAssociation

@[expose] public section

/-!
# The law of the planar model as a limit of laws in finite boxes

`law u R` is a probability measure, it gives positive probabilities to all finite assignments, and it has the lattice condition and
the Markov property.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs

theorem nnCoupling_comm (β : ℝ) (x y : Site) : nnCoupling β x y = nnCoupling β y x := by
  unfold nnCoupling
  rw [abs_sub_comm x.1, abs_sub_comm x.2]

theorem nnCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : Site) : 0 ≤ nnCoupling β x y := by
  unfold nnCoupling
  split_ifs
  exacts [hβ, le_rfl]

theorem mem_nbrs {x y : Site} : y ∈ nbrs x ↔ Adj x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [nbrs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Adj]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · intro h
    rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (b - d) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega

theorem nnCoupling_eq_zero {β : ℝ} {x y : Site} (h : ¬ Adj x y) : nnCoupling β x y = 0 := ite_eq_right h

theorem ferro_nnCoupling {β : ℝ} (hβ : 0 ≤ β) : Ferro (nnCoupling β) where
  symm := nnCoupling_comm β
  nonneg := nnCoupling_nonneg hβ
  summable x := summable_of_ne_finset_zero (s := nbrs x) fun _ hy => nnCoupling_eq_zero fun h => hy (mem_nbrs.2 h)

theorem isLimit_plusLaw {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    ∃ μ : ProbabilityMeasure Config, IsLimit (nnCoupling β) .plus (fun _ => h) μ ∧ plusLaw β h = (μ : Measure Config) := by
  have H := exists_limit_law (ferro_nnCoupling hβ) (fun _ : Site => hh) .plus
  refine ⟨H.choose, H.choose_spec, ?_⟩
  unfold plusLaw
  rw [dite_eq_left H]

/-- The indicator of an assignment is a local function. -/
theorem local_indicator_cyl (A : Finset Site) (ξ : Config) : Local ((cyl A ξ).indicator fun _ => (1 : ℝ)) := by
  classical
  refine ⟨A, fun σ τ h => ?_⟩
  have : σ ∈ cyl A ξ ↔ τ ∈ cyl A ξ :=
    ⟨fun hs x hx => (h x hx).symm.trans (hs x hx), fun hs x hx => (h x hx).trans (hs x hx)⟩
  by_cases hs : σ ∈ cyl A ξ
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (this.1 hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem fun ht => hs (this.2 ht)]

section Limit
variable {β h : ℝ} {μ : ProbabilityMeasure Config}

/-- The probability of an assignment in the box `Λ`. -/
noncomputable def boxPr (β h : ℝ) (Λ A : Finset Site) (ξ : Config) : ℝ :=
  boxMean (nnCoupling β) .plus (fun _ => h) Λ ((cyl A ξ).indicator fun _ => 1)

theorem tendsto_boxPr (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) (A : Finset Site) (ξ : Config) :
    Tendsto (fun Λ => boxPr β h Λ A ξ) atTop (𝓝 (pr (μ : Measure Config) A ξ)) := by
  have := hμ _ (local_indicator_cyl A ξ)
  rwa [integral_indicator_const (1 : ℝ) (measurableSet_cyl A ξ), smul_eq_mul, mul_one] at this

/-- The unnormalized probability of an assignment in the box. -/
noncomputable def boxSum (β h : ℝ) (Λ A : Finset Site) (ξ : Config) : ℝ :=
  ∑ σ : Λ → Bool, weight (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) σ *
    (cyl A ξ).indicator (fun _ => (1 : ℝ)) (extend Λ σ)

/-- The partition function of the box. -/
noncomputable def boxZ (β h : ℝ) (Λ : Finset Site) : ℝ :=
  partitionFn (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ)

theorem boxZ_pos (β h : ℝ) (Λ : Finset Site) : 0 < boxZ β h Λ := partitionFn_pos _ _

theorem boxPr_eq (β h : ℝ) (Λ A : Finset Site) (ξ : Config) : boxPr β h Λ A ξ = boxSum β h Λ A ξ / boxZ β h Λ := rfl

theorem boxSum_nonneg (β h : ℝ) (Λ A : Finset Site) (ξ : Config) : 0 ≤ boxSum β h Λ A ξ :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (weight_pos _ _ σ).le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem extend_of_mem {Λ : Finset Site} (σ : Λ → Bool) {x : Site} (hx : x ∈ Λ) : extend Λ σ x = σ ⟨x, hx⟩ := dite_eq_left hx

theorem extend_inf {Λ : Finset Site} (σ τ : Λ → Bool) :
    LatticeGibbs.extend Λ (σ ⊓ τ) = LatticeGibbs.extend Λ σ ⊓ LatticeGibbs.extend Λ τ := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [LatticeGibbs.extend, hx]

theorem extend_sup {Λ : Finset Site} (σ τ : Λ → Bool) :
    LatticeGibbs.extend Λ (σ ⊔ τ) = LatticeGibbs.extend Λ σ ⊔ LatticeGibbs.extend Λ τ := by
  funext x
  by_cases hx : x ∈ Λ <;> simp [LatticeGibbs.extend, hx]

/-! ### The lattice condition -/

theorem boxSum_super (hβ : 0 ≤ β) (h : ℝ) (Λ A : Finset Site) (ξ η : Config) :
    boxSum β h Λ A ξ * boxSum β h Λ A η ≤ boxSum β h Λ A (ξ ⊓ η) * boxSum β h Λ A (ξ ⊔ η) := by
  classical
  have hw : ∀ σ, 0 ≤ weight (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) σ :=
    fun σ => (weight_pos _ _ σ).le
  have hi : ∀ (B : Set Config) (σ : Config), 0 ≤ B.indicator (fun _ => (1 : ℝ)) σ :=
    fun B σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ
  refine four_functions_theorem_univ _ _ _ _ (fun σ => mul_nonneg (hw σ) (hi _ _)) (fun σ => mul_nonneg (hw σ) (hi _ _))
    (fun σ => mul_nonneg (hw σ) (hi _ _)) (fun σ => mul_nonneg (hw σ) (hi _ _)) fun σ τ => ?_
  by_cases hσ : extend Λ σ ∈ cyl A ξ
  · by_cases hτ : extend Λ τ ∈ cyl A η
    · have h1 : LatticeGibbs.extend Λ (σ ⊓ τ) ∈ cyl A (ξ ⊓ η) := fun x hx => by
        rw [extend_inf, Pi.inf_apply, Pi.inf_apply, hσ x hx, hτ x hx]
      have h1' : LatticeGibbs.extend Λ (σ ⊔ τ) ∈ cyl A (ξ ⊔ η) := fun x hx => by
        rw [extend_sup, Pi.sup_apply, Pi.sup_apply, hσ x hx, hτ x hx]
      rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hτ, Set.indicator_of_mem h1, Set.indicator_of_mem h1']
      simp only [mul_one, weight, ← Real.exp_add]
      exact Real.exp_le_exp.2 (interaction_add_le (boxJ (nnCoupling β) Λ) (fun x y => nnCoupling_nonneg hβ x y) _ σ τ)
    · rw [Set.indicator_of_notMem hτ, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (hw _) (hi _ _)) (mul_nonneg (hw _) (hi _ _))
  · rw [Set.indicator_of_notMem hσ, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (hw _) (hi _ _)) (mul_nonneg (hw _) (hi _ _))

theorem pr_super (hβ : 0 ≤ β) (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) (A : Finset Site) (ξ η : Config) :
    pr (μ : Measure Config) A ξ * pr (μ : Measure Config) A η ≤
      pr (μ : Measure Config) A (ξ ⊓ η) * pr (μ : Measure Config) A (ξ ⊔ η) := by
  refine le_of_tendsto_of_tendsto' ((tendsto_boxPr hμ A ξ).mul (tendsto_boxPr hμ A η))
    ((tendsto_boxPr hμ A _).mul (tendsto_boxPr hμ A _)) fun Λ => ?_
  simp only [boxPr_eq, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (boxSum_super hβ h Λ A ξ η) (mul_pos (boxZ_pos β h Λ) (boxZ_pos β h Λ)).le

/-! ### The Markov property -/

/-- Two configurations of a box, with their spins outside `D` exchanged. -/
noncomputable def cross (D : Set Site) (Λ : Finset Site) (p : (Λ → Bool) × (Λ → Bool)) : (Λ → Bool) × (Λ → Bool) := by
  classical
  exact (fun x => if (x : Site) ∈ D then p.1 x else p.2 x, fun x => if (x : Site) ∈ D then p.2 x else p.1 x)

theorem cross_involutive (D : Set Site) (Λ : Finset Site) : Function.Involutive (cross D Λ) := by
  classical
  intro p
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases hx : (x : Site) ∈ D <;> simp [cross, hx]

theorem interaction_cross {D : Set Site} {S Λ : Finset Site} (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S)
    (g : Λ → ℝ) (p : (Λ → Bool) × (Λ → Bool)) (hp : ∀ x : Λ, (x : Site) ∈ S → p.1 x = p.2 x) :
    interaction (boxJ (nnCoupling β) Λ) g (cross D Λ p).1 + interaction (boxJ (nnCoupling β) Λ) g (cross D Λ p).2 =
      interaction (boxJ (nnCoupling β) Λ) g p.1 + interaction (boxJ (nnCoupling β) Λ) g p.2 := by
  classical
  have hfield : ∀ x : Λ, g x * spin ((cross D Λ p).1 x) + g x * spin ((cross D Λ p).2 x) =
      g x * spin (p.1 x) + g x * spin (p.2 x) := fun x => by
    by_cases hx : (x : Site) ∈ D <;> simp [cross, hx, add_comm]
  have hpair : ∀ x y : Λ, boxJ (nnCoupling β) Λ x y * (spin ((cross D Λ p).1 x) * spin ((cross D Λ p).1 y)) +
      boxJ (nnCoupling β) Λ x y * (spin ((cross D Λ p).2 x) * spin ((cross D Λ p).2 y)) =
      boxJ (nnCoupling β) Λ x y * (spin (p.1 x) * spin (p.1 y)) + boxJ (nnCoupling β) Λ x y * (spin (p.2 x) * spin (p.2 y)) := by
    intro x y
    by_cases hadj : Adj (x : Site) y
    · by_cases hx : (x : Site) ∈ D <;> by_cases hy : (y : Site) ∈ D
      · simp [cross, hx, hy]
      · rcases hS x y hadj hx hy with hm | hm
        · simp only [cross, hx, hy, ite_true, ite_false, hp x hm]
          ring
        · simp only [cross, hx, hy, ite_true, ite_false, hp y hm]
      · have hadj' : Adj (y : Site) x := by
          unfold Adj at hadj ⊢
          rwa [abs_sub_comm (y : Site).1, abs_sub_comm (y : Site).2]
        rcases hS y x hadj' hy hx with hm | hm
        · simp only [cross, hx, hy, ite_true, ite_false, hp y hm]
          ring
        · simp only [cross, hx, hy, ite_true, ite_false, hp x hm]
      · simp [cross, hx, hy, add_comm]
    · simp only [boxJ, nnCoupling_eq_zero hadj, zero_mul]
  simp only [interaction]
  have h1 := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset Λ)) =>
    Finset.sum_congr rfl fun y (_ : y ∈ (Finset.univ : Finset Λ)) => hpair x y
  have h2 := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset Λ)) => hfield x
  simp only [Finset.sum_add_distrib] at h1 h2
  linarith

theorem boxSum_markov {D : Set Site} {S U V Λ : Finset Site} (hU : ∀ x ∈ U, x ∈ D) (hV : ∀ x ∈ V, x ∉ D)
    (hS : ∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) (hΛ : S ∪ U ∪ V ⊆ Λ) (ξ : Config) :
    boxSum β h Λ (S ∪ U ∪ V) ξ * boxSum β h Λ S ξ = boxSum β h Λ (S ∪ U) ξ * boxSum β h Λ (S ∪ V) ξ := by
  classical
  simp only [boxSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (cross_involutive D Λ).toPerm (fun _ => by simp) fun p _ => ?_
  have hmem : ∀ x ∈ S ∪ U ∪ V, x ∈ Λ := fun x hx => hΛ hx
  have hiff : (extend Λ p.1 ∈ cyl (S ∪ U ∪ V) ξ ∧ extend Λ p.2 ∈ cyl S ξ) ↔
      (extend Λ (cross D Λ p).1 ∈ cyl (S ∪ U) ξ ∧ extend Λ (cross D Λ p).2 ∈ cyl (S ∪ V) ξ) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hxΛ : x ∈ Λ := hmem x (Finset.mem_union_left _ hx)
        have h3 := h1 x (Finset.mem_union_left _ hx)
        rw [extend_of_mem _ hxΛ] at h3 ⊢
        by_cases hD : x ∈ D
        · simpa [cross, hD] using h3
        · have hxS : x ∈ S := (Finset.mem_union.1 hx).resolve_right fun hu => hD (hU x hu)
          have h4 := h2 x hxS
          rw [extend_of_mem _ hxΛ] at h4
          simpa [cross, hD] using h4
      · have hxΛ : x ∈ Λ := hmem x (by
          rcases Finset.mem_union.1 hx with hh | hh
          exacts [Finset.mem_union_left _ (Finset.mem_union_left _ hh), Finset.mem_union_right _ hh])
        rw [extend_of_mem _ hxΛ]
        by_cases hD : x ∈ D
        · have hxS : x ∈ S := (Finset.mem_union.1 hx).resolve_right fun hv => hV x hv hD
          have h4 := h2 x hxS
          rw [extend_of_mem _ hxΛ] at h4
          simpa [cross, hD] using h4
        · have h3 := h1 x (by
            rcases Finset.mem_union.1 hx with hh | hh
            exacts [Finset.mem_union_left _ (Finset.mem_union_left _ hh), Finset.mem_union_right _ hh])
          rw [extend_of_mem _ hxΛ] at h3
          simpa [cross, hD] using h3
    · rintro ⟨h1, h2⟩
      have key : ∀ x ∈ S, ∀ hxΛ : x ∈ Λ, p.1 ⟨x, hxΛ⟩ = ξ x ∧ p.2 ⟨x, hxΛ⟩ = ξ x := fun x hx hxΛ => by
        have h3 := h1 x (Finset.mem_union_left _ hx)
        have h4 := h2 x (Finset.mem_union_left _ hx)
        rw [extend_of_mem _ hxΛ] at h3 h4
        by_cases hD : x ∈ D
        · simp only [cross, hD, ite_true] at h3 h4
          exact ⟨h3, h4⟩
        · simp only [cross, hD, ite_false] at h3 h4
          exact ⟨h4, h3⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hxΛ : x ∈ Λ := hmem x hx
        rw [extend_of_mem _ hxΛ]
        rcases Finset.mem_union.1 hx with hSU | hxV
        · rcases Finset.mem_union.1 hSU with hxS | hxU
          · exact (key x hxS hxΛ).1
          · have h3 := h1 x hSU
            rw [extend_of_mem _ hxΛ] at h3
            simpa [cross, hU x hxU] using h3
        · have h4 := h2 x (Finset.mem_union_right _ hxV)
          rw [extend_of_mem _ hxΛ] at h4
          simpa [cross, hV x hxV] using h4
      · have hxΛ : x ∈ Λ := hmem x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        rw [extend_of_mem _ hxΛ]
        exact (key x hx hxΛ).2
  have hcross : Function.Involutive.toPerm _ (cross_involutive D Λ) p = cross D Λ p := rfl
  simp only [hcross]
  by_cases hp : extend Λ p.1 ∈ cyl (S ∪ U ∪ V) ξ ∧ extend Λ p.2 ∈ cyl S ξ
  · have hq := hiff.1 hp
    rw [Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2, Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2]
    simp only [mul_one, weight, ← Real.exp_add]
    congr 1
    refine (interaction_cross hS _ p fun x hx => ?_).symm
    have h3 := hp.1 x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have h4 := hp.2 x hx
    rw [extend_of_mem _ x.2] at h3 h4
    exact h3.trans h4.symm
  · have hq := fun hh => hp (hiff.2 hh)
    have hzero : ∀ (a b : ℝ) (B B' : Set Config) (σ τ : Config), ¬(σ ∈ B ∧ τ ∈ B') →
        a * B.indicator (fun _ => (1 : ℝ)) σ * (b * B'.indicator (fun _ => (1 : ℝ)) τ) = 0 := fun a b B B' σ τ hh => by
      by_cases hσ : σ ∈ B
      · rw [Set.indicator_of_notMem fun hτ => hh ⟨hσ, hτ⟩]
        simp
      · rw [Set.indicator_of_notMem hσ]
        simp
    rw [hzero _ _ _ _ _ _ hp, hzero _ _ _ _ _ _ hq]

theorem markovLaw_of_isLimit (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) : MarkovLaw (μ : Measure Config) := by
  intro D S U V hU hV hS ξ
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_boxPr hμ _ ξ).mul (tendsto_boxPr hμ _ ξ))
    ((tendsto_boxPr hμ _ ξ).mul (tendsto_boxPr hμ _ ξ)) ?_
  filter_upwards [eventually_ge_atTop (S ∪ U ∪ V)] with Λ hΛ
  simp only [boxPr_eq, div_mul_div_comm]
  rw [boxSum_markov hU hV hS hΛ ξ]

/-! ### Every finite assignment has a positive probability -/

theorem interaction_flip_le (hβ : 0 ≤ β) (hh : 0 ≤ h) {Λ : Finset Site} (x : Λ) (σ : Λ → Bool) :
    interaction (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) (Function.update σ x (!σ x)) ≤
      interaction (boxJ (nnCoupling β) Λ) (boxField (nnCoupling β) .plus (fun _ => h) Λ) σ +
        2 * (h + ∑' y, nnCoupling β x y) := by
  classical
  set J := boxJ (nnCoupling β) Λ with hJ
  set g := boxField (nnCoupling β) .plus (fun _ => h) Λ with hg
  set τ := Function.update σ x (!σ x) with hτ
  have hJ0 : ∀ y z, 0 ≤ J y z := fun y z => nnCoupling_nonneg hβ _ _
  have hg0 : ∀ y, 0 ≤ g y := (ferro_nnCoupling hβ).field_nonneg (fun _ => hh) .plus Λ
  have hoff : ∀ y, y ≠ x → τ y = σ y := fun y hy => Function.update_of_ne hy _ _
  have hs : ∀ y : Bool, spin y = 1 ∨ spin y = -1 := fun y => by cases y <;> simp [spin]
  have hpair : ∀ y z, J y z * (spin (τ y) * spin (τ z)) ≤
      J y z * (spin (σ y) * spin (σ z)) + (if y = x then 2 * J y z else 0) + (if z = x then 2 * J y z else 0) := by
    intro y z
    have h0 := hJ0 y z
    by_cases hy : y = x
    · rw [ite_eq_left hy]
      have : (0 : ℝ) ≤ if z = x then 2 * J y z else 0 := by split_ifs <;> positivity
      rcases hs (τ y) with h1 | h1 <;> rcases hs (τ z) with h2 | h2 <;> rcases hs (σ y) with h3 | h3 <;>
        rcases hs (σ z) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> linarith
    · by_cases hz : z = x
      · rw [ite_eq_right hy, ite_eq_left hz]
        rcases hs (τ y) with h1 | h1 <;> rcases hs (τ z) with h2 | h2 <;> rcases hs (σ y) with h3 | h3 <;>
          rcases hs (σ z) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> linarith
      · rw [hoff y hy, hoff z hz, ite_eq_right hy, ite_eq_right hz]
        linarith
  have hfield : ∀ y, g y * spin (τ y) ≤ g y * spin (σ y) + if y = x then 2 * g y else 0 := by
    intro y
    have h0 := hg0 y
    by_cases hy : y = x
    · rw [ite_eq_left hy]
      rcases hs (τ y) with h1 | h1 <;> rcases hs (σ y) with h3 | h3 <;> rw [h1, h3] <;> linarith
    · rw [hoff y hy, ite_eq_right hy]
      linarith
  have h1 : ∑ y, ∑ z, J y z * (spin (τ y) * spin (τ z)) ≤
      ∑ y, ∑ z, J y z * (spin (σ y) * spin (σ z)) + 4 * ∑ z, J x z := by
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hpair y z).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    have e1 : ∑ y, ∑ z, (if y = x then 2 * J y z else 0) = 2 * ∑ z, J x z := by
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp), Finset.mul_sum]
      simp
    have e2 : ∑ y, ∑ z, (if z = x then 2 * J y z else 0) = 2 * ∑ z, J x z := by
      rw [Finset.sum_comm, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp), Finset.mul_sum]
      simp only [ite_true]
      exact Finset.sum_congr rfl fun y _ => by rw [hJ]; simp only [boxJ]; rw [nnCoupling_comm]
    rw [e1, e2]
    ring
  have h2 : ∑ y, g y * spin (τ y) ≤ ∑ y, g y * spin (σ y) + 2 * g x := by
    refine (Finset.sum_le_sum fun y _ => hfield y).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    simp
  have h3 : g x + ∑ z, J x z = h + ∑' y, nnCoupling β x y := by
    simp only [hg, hJ, boxField, boxJ]
    rw [Finset.sum_coe_sort Λ fun z => nnCoupling β x z]
    ring
  simp only [interaction]
  linarith

theorem boxSum_flip_le (hβ : 0 ≤ β) (hh : 0 ≤ h) {Λ A : Finset Site} {x : Site} (hx : x ∈ A) (hA : A ⊆ Λ) (ξ : Config) :
    boxSum β h Λ A (Function.update ξ x (!ξ x)) ≤ Real.exp (2 * (h + ∑' y, nnCoupling β x y)) * boxSum β h Λ A ξ := by
  classical
  have hinv : Function.Involutive fun σ : Λ → Bool => Function.update σ ⟨x, hA hx⟩ (!σ ⟨x, hA hx⟩) := fun σ => by
    funext y
    by_cases hy : y = ⟨x, hA hx⟩
    · subst hy; simp
    · simp [hy]
  unfold boxSum
  rw [← Equiv.sum_comp hinv.toPerm, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hperm : Function.Involutive.toPerm _ hinv σ = Function.update σ ⟨x, hA hx⟩ (!σ ⟨x, hA hx⟩) := rfl
  rw [hperm]
  have hiff : LatticeGibbs.extend Λ (Function.update σ ⟨x, hA hx⟩ (!σ ⟨x, hA hx⟩)) ∈ cyl A (Function.update ξ x (!ξ x)) ↔
      LatticeGibbs.extend Λ σ ∈ cyl A ξ := by
    refine forall₂_congr fun y hy => ?_
    rw [extend_of_mem _ (hA hy), extend_of_mem _ (hA hy)]
    by_cases hyx : y = x
    · subst hyx; simp
    · have : (⟨y, hA hy⟩ : Λ) ≠ ⟨x, hA hx⟩ := fun hh => hyx (congrArg Subtype.val hh)
      simp [hyx, this]
  by_cases hσ : LatticeGibbs.extend Λ σ ∈ cyl A ξ
  · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem (hiff.2 hσ), mul_one, mul_one, weight, weight, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := interaction_flip_le hβ hh ⟨x, hA hx⟩ σ
    linarith
  · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem fun hh => hσ (hiff.1 hh)]
    simp

theorem pr_flip_le (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) {A : Finset Site} {x : Site}
    (hx : x ∈ A) (ξ : Config) :
    pr (μ : Measure Config) A (Function.update ξ x (!ξ x)) ≤
      Real.exp (2 * (h + ∑' y, nnCoupling β x y)) * pr (μ : Measure Config) A ξ := by
  refine le_of_tendsto_of_tendsto (tendsto_boxPr hμ A _) ((tendsto_boxPr hμ A ξ).const_mul _) ?_
  filter_upwards [eventually_ge_atTop A] with Λ hΛ
  simp only [boxPr_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (boxSum_flip_le hβ hh hx hΛ ξ) (boxZ_pos β h Λ).le

theorem pr_pos (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) (A : Finset Site) :
    ∀ ξ : Config, 0 < pr (μ : Measure Config) A ξ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact fun ξ => by rw [pr_empty]; exact one_pos
  | @insert x A hx ih =>
    intro ξ
    have hsplit := pr_split (μ : Measure Config) hx ξ
    have hform : ∀ b : Bool, pr (μ : Measure Config) (A ∪ {x}) (A.piecewise ξ fun _ => b) =
        pr (μ : Measure Config) (insert x A) (Function.update ξ x b) := fun b => by
      rw [Finset.union_comm, ← Finset.insert_eq]
      refine pr_congr _ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [hx]
      · simp [hyx, (Finset.mem_insert.1 hy).resolve_left hyx]
    rw [hform, hform] at hsplit
    have hb : ∀ b : Bool, pr (μ : Measure Config) (insert x A) (Function.update ξ x b) ≤
        max 1 (Real.exp (2 * (h + ∑' y, nnCoupling β x y))) * pr (μ : Measure Config) (insert x A) ξ := by
      intro b
      by_cases hbx : b = ξ x
      · subst hbx
        rw [Function.update_eq_self]
        exact le_mul_of_one_le_left (pr_nonneg _ _ _) (le_max_left _ _)
      · have : b = !ξ x := by revert hbx; cases b <;> cases ξ x <;> simp
        rw [this]
        exact (pr_flip_le hβ hh hμ (Finset.mem_insert_self x A) ξ).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (pr_nonneg _ _ _))
    by_contra hneg
    have h0 : pr (μ : Measure Config) (insert x A) ξ = 0 := le_antisymm (not_lt.1 hneg) (pr_nonneg _ _ _)
    have h1 := hb true
    have h2 := hb false
    rw [h0, mul_zero] at h1 h2
    have := ih ξ
    linarith

/-- The infinite-volume law gives positive probabilities to all finite assignments and has the lattice condition. -/
theorem fkgLaw_of_isLimit (hβ : 0 ≤ β) (hh : 0 ≤ h) (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) :
    FKGLaw (μ : Measure Config) where
  prob := μ.2
  pos := pr_pos hβ hh hμ
  super := pr_super hβ hμ

/-! ### Symmetries of the lattice -/

theorem boxMean_relabel (e : Site ≃ Site) (he : ∀ x y, Adj (e x) (e y) ↔ Adj x y) (Λ : Finset Site) (F : Config → ℝ) :
    boxMean (nnCoupling β) .plus (fun _ => h) (Λ.map e.toEmbedding) F =
      boxMean (nnCoupling β) .plus (fun _ => h) Λ fun σ => F fun x => σ (e.symm x) := by
  classical
  have hJ : ∀ x y, nnCoupling β (e x) (e y) = nnCoupling β x y := fun x y => by
    have := he x y
    unfold Adj at this
    unfold nnCoupling
    simp only [this]
  let f : Λ ≃ Λ.map e.toEmbedding :=
    { toFun := fun x => ⟨e x, Finset.mem_map_of_mem _ x.2⟩
      invFun := fun y => ⟨e.symm y, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
        rw [← hxy]
        simpa using hx⟩
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  have hsum : ∀ x, ∑' y, nnCoupling β (e x) y = ∑' y, nnCoupling β x y := fun x => by
    rw [← e.tsum_eq]
    exact tsum_congr fun y => hJ x y
  unfold boxMean
  refine (gibbsMean_relabel f (boxJ (nnCoupling β) Λ) (boxJ (nnCoupling β) (Λ.map e.toEmbedding))
    (boxField (nnCoupling β) .plus (fun _ => h) Λ) (boxField (nnCoupling β) .plus (fun _ => h) (Λ.map e.toEmbedding))
    (fun x y => (hJ x y).symm) (fun x => ?_) _).symm.trans ?_
  · change h + (_ - _) = h + (_ - _)
    rw [show ((f x : Site)) = e x from rfl, hsum, Finset.sum_map]
    simp only [Equiv.coe_toEmbedding, hJ]
  · congr 1
    funext σ
    congr 1
    funext y
    by_cases hy : e.symm y ∈ Λ
    · have hy' : y ∈ Λ.map e.toEmbedding := Finset.mem_map.2 ⟨e.symm y, hy, by simp⟩
      simp only [LatticeGibbs.extend, dite_eq_left hy, dite_eq_left hy']
      rfl
    · have hy' : y ∉ Λ.map e.toEmbedding := fun hh => by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 hh
        exact hy (by rw [← hxy]; simpa using hx)
      simp only [LatticeGibbs.extend, dite_eq_right hy, dite_eq_right hy']

/-- The infinite-volume law is invariant under every symmetry of the lattice. -/
theorem measurePreserving_of_isLimit (hμ : IsLimit (nnCoupling β) .plus (fun _ => h) μ) (e : Site ≃ Site)
    (he : ∀ x y, Adj (e x) (e y) ↔ Adj x y) :
    MeasurePreserving (fun (σ : Config) x => σ (e x)) (μ : Measure Config) (μ : Measure Config) := by
  classical
  have hmeas : Measurable fun (σ : Config) x => σ (e x) := measurable_pi_iff.2 fun x => measurable_pi_apply (e x)
  refine ⟨hmeas, ?_⟩
  let ν : ProbabilityMeasure Config := ⟨(μ : Measure Config).map fun σ x => σ (e x), ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ]; simp⟩⟩
  have hν : IsLimit (nnCoupling β) .plus (fun _ => h) ν := by
    intro F hF
    have hF' : Local fun σ : Config => F fun x => σ (e x) := by
      obtain ⟨A, hA⟩ := hF
      refine ⟨A.map e.toEmbedding, fun σ τ hστ => hA _ _ fun x hx => hστ _ (Finset.mem_map_of_mem _ hx)⟩
    have hint : ∫ σ, F σ ∂(ν : Measure Config) = ∫ σ, F (fun x => σ (e x)) ∂(μ : Measure Config) :=
      integral_map hmeas.aemeasurable hF.continuous.aestronglyMeasurable
    rw [hint]
    have ht : Tendsto (fun Λ : Finset Site => Λ.map e.toEmbedding) atTop atTop :=
      tendsto_atTop.2 fun A => (eventually_ge_atTop (A.map e.symm.toEmbedding)).mono fun Λ hΛ x hx =>
        Finset.mem_map.2 ⟨e.symm x, hΛ (Finset.mem_map_of_mem _ hx), by simp⟩
    refine ((hμ _ hF').comp ht).congr fun Λ => ?_
    simp only [Function.comp_apply]
    rw [boxMean_relabel e he]
    simp
  exact congrArg Subtype.val (hν.unique hμ)

end Limit

end IsingParticleCounting
