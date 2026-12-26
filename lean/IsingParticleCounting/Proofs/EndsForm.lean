-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.EndsAlgebra
public import IsingParticleCounting.Proofs.EndsPair

@[expose] public section

/-!
# The product of two end projections, tested with a vector of low energy

The two rows of an interval `X ∪ F ∪ Z` satisfy the assumptions of the finite sums for two separated ends. So a vector that is orthogonal to
the functions of the spins on `X ∪ F` and on `F ∪ Z` has a very small quadratic form of the semigroup, up to a part that is small against
vectors of low energy.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {u : ℝ} {R : ℕ}

/-! ### Conditional independence of the ends -/

theorem exp_Gam_sub_one_le {G γ : ℝ} (h0 : 0 ≤ G) (h : G ≤ γ) (h1 : γ ≤ 1) : Real.exp G - 1 ≤ 2 * γ := by
  have h2 := Real.abs_exp_sub_one_le (x := G) (by rw [abs_of_nonneg h0]; linarith)
  rw [abs_of_nonneg h0] at h2
  linarith [le_abs_self (Real.exp G - 1)]

theorem mem_iff_of_dependsOn {B : Set Config} {N : Finset Site} (hB : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site))
    {σ τ : Config} (h : ∀ x ∈ N, σ x = τ x) : σ ∈ B ↔ τ ∈ B := by
  classical
  have h1 : B.indicator (fun _ => (1 : ℝ)) σ = B.indicator (fun _ => (1 : ℝ)) τ := hB h
  by_cases hσ : σ ∈ B <;> by_cases hτ : τ ∈ B <;> simp [Set.indicator, hσ, hτ] at h1 ⊢

section
variable {X F Z : Finset ℤ}

theorem union_three (X F Z : Finset ℤ) : F ∪ Z ∪ X = X ∪ F ∪ Z := by
  ext i
  simp only [Finset.mem_union]
  tauto

/-- One row: off the exceptional set the ends are nearly independent given the middle. -/
theorem abs_cellPr_mul_sub_le (hu : 0 ≤ u) (R : ℕ) (hXZ : Disjoint X Z) (t : ℤ) (σ : Config) {γ : ℝ} (hγ : γ ≤ 1)
    (hG : Gam (law u R) (rowSites t F) σ (rowSites t X) (rowSites t Z) ≤ γ) :
    |cellPr u R (X ∪ F ∪ Z) (rowAt t σ) * cellPr u R F (rowAt t σ) - cellPr u R (X ∪ F) (rowAt t σ) * cellPr u R (F ∪ Z) (rowAt t σ)| ≤
      2 * γ * (cellPr u R (X ∪ F) (rowAt t σ) * cellPr u R (F ∪ Z) (rowAt t σ)) := by
  have hfkg := law_fkg hu R
  have hd : Disjoint (rowSites t X) (rowSites t Z) := Finset.disjoint_left.2 fun x h1 h2 =>
    Finset.disjoint_left.1 hXZ (mem_rowSites.1 h1).1 (mem_rowSites.1 h2).1
  have h1 := abs_pr_mul_sub_le hfkg (rowSites t F) σ hd
  rw [← rowSites_union, ← rowSites_union, ← rowSites_union, pr_rowSites hu, pr_rowSites hu, pr_rowSites hu, pr_rowSites hu, union_three,
    Finset.union_comm F X] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (exp_Gam_sub_one_le (hfkg.Gam_nonneg _ _ _ _) hG hγ)
    (mul_pos (cellPr_pos hu R _ _) (cellPr_pos hu R _ _)).le)

theorem pairSites_union (n : ℕ) (S T : Finset ℤ) : pairSites n S ∪ pairSites n T = pairSites n (S ∪ T) := by
  ext x
  simp only [pairSites, Finset.mem_union, mem_rowSites]
  tauto

theorem mem_pairSites {n : ℕ} {S : Finset ℤ} {x : Site} : x ∈ pairSites n S ↔ x.1 ∈ S ∧ (x.2 = 0 ∨ x.2 = n) := by
  simp only [pairSites, Finset.mem_union, mem_rowSites]
  tauto

/-- Two rows: off the exceptional set the ends are nearly independent given the middle. -/
theorem abs_pairPr_mul_sub_le (hu : 0 ≤ u) (R : ℕ) (hXZ : Disjoint X Z) (n : ℕ) (σ : Config) {γ : ℝ} (hγ : γ ≤ 1)
    (hG : Gam (law u R) (pairSites n F) σ (pairSites n X) (pairSites n Z) ≤ γ) :
    |pairPr u R n (X ∪ F ∪ Z) (rowAt 0 σ) (rowAt n σ) * pairPr u R n F (rowAt 0 σ) (rowAt n σ) -
        pairPr u R n (X ∪ F) (rowAt 0 σ) (rowAt n σ) * pairPr u R n (F ∪ Z) (rowAt 0 σ) (rowAt n σ)| ≤
      2 * γ * (pairPr u R n (X ∪ F) (rowAt 0 σ) (rowAt n σ) * pairPr u R n (F ∪ Z) (rowAt 0 σ) (rowAt n σ)) := by
  have hfkg := law_fkg hu R
  have hd : Disjoint (pairSites n X) (pairSites n Z) := Finset.disjoint_left.2 fun x h1 h2 =>
    Finset.disjoint_left.1 hXZ (mem_pairSites.1 h1).1 (mem_pairSites.1 h2).1
  have h1 := abs_pr_mul_sub_le hfkg (pairSites n F) σ hd
  have hpr : ∀ S : Finset ℤ, pr (law u R) (pairSites n S) σ = pairPr u R n S (rowAt 0 σ) (rowAt n σ) := fun S => pr_rowSites_two R n S σ
  rw [pairSites_union, pairSites_union, pairSites_union, hpr, hpr, hpr, hpr, union_three, Finset.union_comm F X] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (exp_Gam_sub_one_le (hfkg.Gam_nonneg _ _ _ _) hG hγ)
    (mul_nonneg measureReal_nonneg measureReal_nonneg))

/-- The exceptional pairs of assignments on the middle. -/
def badPair (F : Finset ℤ) (B : Set Config) (f f' : F → Bool) : Prop := twoRows (extendOff F f) (extendOff F f') ∈ B

/-- The two rows of the interval satisfy the assumptions of the finite sums. -/
theorem twoEnds_rows (hu : 0 ≤ u) (hgap : RowGap u R) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) {n a b : ℕ}
    (hn : n = 2 * a + b) (hn0 : n ≠ 0) (hJ : PairBound u R a (X ∪ F ∪ Z)) (hA : PairBound u R a (X ∪ F)) (hB : PairBound u R a (F ∪ Z))
    (hF : PairBound u R a F) {B₁ B₂ B₃ : Set Config} {γ : ℝ} (hγ : γ ≤ 1)
    (hB₁ : DependsOn (fun σ => B₁.indicator (fun _ => (1 : ℝ)) σ) (rowSites 0 F : Set Site))
    (hB₂ : DependsOn (fun σ => B₂.indicator (fun _ => (1 : ℝ)) σ) (rowSites n F : Set Site))
    (hB₃ : DependsOn (fun σ => B₃.indicator (fun _ => (1 : ℝ)) σ) (pairSites n F : Set Site))
    (hG₁ : ∀ σ, σ ∉ B₁ → Gam (law u R) (rowSites 0 F) σ (rowSites 0 X) (rowSites 0 Z) ≤ γ)
    (hG₂ : ∀ σ, σ ∉ B₂ → Gam (law u R) (rowSites n F) σ (rowSites n X) (rowSites n Z) ≤ γ)
    (hG₃ : ∀ σ, σ ∉ B₃ → Gam (law u R) (pairSites n F) σ (pairSites n X) (pairSites n Z) ≤ γ) :
    TwoEnds (fun ω : Trip X F Z => cellPr u R (X ∪ F ∪ Z) (glue X F Z ω)) (fun a f => cellPr u R (X ∪ F) (glue X F Z (a, f, fun _ => false)))
      (fun f z => cellPr u R (F ∪ Z) (glue X F Z (fun _ => false, f, z))) (fun f => cellPr u R F (extendOff F f))
      (fun ω ω' => pairPr u R n (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω'))
      (fun a f a' f' => pairPr u R n (X ∪ F) (glue X F Z (a, f, fun _ => false)) (glue X F Z (a', f', fun _ => false)))
      (fun f z f' z' => pairPr u R n (F ∪ Z) (glue X F Z (fun _ => false, f, z)) (glue X F Z (fun _ => false, f', z')))
      (fun f f' => pairPr u R n F (extendOff F f) (extendOff F f')) (badPair F (B₁ ∪ B₂ ∪ B₃)) (Real.exp (-(7 * (b / R)))) (2 * γ) := by
  have hn0' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0
  -- the values of the parts
  have eA : ∀ a f z, ∀ i ∈ X ∪ F, glue X F Z (a, f, z) i = glue X F Z (a, f, fun _ => false) i := fun a f z i hi => by
    rcases Finset.mem_union.1 hi with h | h
    · rw [glue_left _ h, glue_left _ h]
    · rw [glue_mid hXF _ h, glue_mid hXF _ h]
  have eB : ∀ a f z, ∀ i ∈ F ∪ Z, glue X F Z (a, f, z) i = glue X F Z (fun _ => false, f, z) i := fun a f z i hi => by
    rcases Finset.mem_union.1 hi with h | h
    · rw [glue_mid hXF _ h, glue_mid hXF _ h]
    · rw [glue_right hXZ hFZ _ h, glue_right hXZ hFZ _ h]
  have eF : ∀ a f z, ∀ i ∈ F, glue X F Z (a, f, z) i = extendOff F f i := fun a f z i hi => glue_mid hXF _ hi
  -- the exceptional events
  have hbad : ∀ a f z a' f' z', ¬ badPair F (B₁ ∪ B₂ ∪ B₃) f f' →
      twoRows (glue X F Z (a, f, z)) (glue X F Z (a', f', z')) ∉ B₁ ∧ twoRows (glue X F Z (a, f, z)) (glue X F Z (a', f', z')) ∉ B₂ ∧
        twoRows (glue X F Z (a, f, z)) (glue X F Z (a', f', z')) ∉ B₃ := by
    intro a f z a' f' z' h
    unfold badPair at h
    simp only [Set.mem_union, not_or] at h
    have hag : ∀ s ∈ pairSites n F, twoRows (glue X F Z (a, f, z)) (glue X F Z (a', f', z')) s = twoRows (extendOff F f) (extendOff F f') s :=
      twoRows_congr hn0 (fun i hi => (congrFun (rowAt_zero_twoRows _ _) i).trans (eF a f z i hi))
        fun i hi => (congrFun (rowAt_twoRows hn0' _ _) i).trans (eF a' f' z' i hi)
    refine ⟨fun hc => h.1.1 ?_, fun hc => h.1.2 ?_, fun hc => h.2 ?_⟩
    · exact (mem_iff_of_dependsOn hB₁ fun s hs => hag s (Finset.mem_union_left _ hs)).1 hc
    · exact (mem_iff_of_dependsOn hB₂ fun s hs => hag s (Finset.mem_union_right _ hs)).1 hc
    · exact (mem_iff_of_dependsOn hB₃ hag).1 hc
  subst hn
  refine ⟨fun ω => cellPr_pos hu R _ _, fun a f => cellPr_pos hu R _ _, fun f z => cellPr_pos hu R _ _, fun f => cellPr_pos hu R _ _,
    fun a f => sum_cellPr_right hu R hXF hXZ hFZ a f _, fun f z => sum_cellPr_left hu R hXF hXZ hFZ _ f z,
    fun f => sum_cellPr_mid hu R hXF f _, sum_cellPr hu R F, fun ω ω' => abs_pairPr_sub_le hu hgap hJ b _ _,
    fun a f a' f' => abs_pairPr_sub_le hu hgap hA b _ _, fun f z f' z' => abs_pairPr_sub_le hu hgap hB b _ _,
    fun f f' => abs_pairPr_sub_le hu hgap hF b _ _, fun f f' h a z => ?_, fun f f' h a z => ?_, fun f f' h a z a' z' => ?_⟩
  · have h1 := abs_cellPr_mul_sub_le hu R (F := F) hXZ 0 _ hγ (hG₁ _ (hbad a f z a f' z h).1)
    rwa [rowAt_zero_twoRows, cellPr_congr (eA a f z), cellPr_congr (eB a f z), cellPr_congr (eF a f z)] at h1
  · have h1 := abs_cellPr_mul_sub_le hu R (F := F) hXZ _ _ hγ (hG₂ _ (hbad a f z a f' z h).2.1)
    rwa [rowAt_twoRows hn0', cellPr_congr (eA a f' z), cellPr_congr (eB a f' z), cellPr_congr (eF a f' z)] at h1
  · have h1 := abs_pairPr_mul_sub_le hu R (F := F) hXZ _ _ hγ (hG₃ _ (hbad a f z a' f' z' h).2.2)
    rwa [rowAt_twoRows hn0', rowAt_zero_twoRows, pairPr_congr (eA a f z) (eA a' f' z'), pairPr_congr (eB a f z) (eB a' f' z'),
      pairPr_congr (eF a f z) (eF a' f' z')] at h1

/-! ### Rare events as finite sums -/

open Classical in
/-- The squares of a function of low energy over the exceptional pairs of assignments. -/
theorem sum_badPair_le (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) {n m : ℕ} (hn : n ≠ 0)
    {B₁ B₂ B₃ : Set Config} {s γ : ℝ} (hγ : 0 ≤ γ)
    (hB₁ : DependsOn (fun σ => B₁.indicator (fun _ => (1 : ℝ)) σ) (rowSites 0 F : Set Site))
    (hB₂ : DependsOn (fun σ => B₂.indicator (fun _ => (1 : ℝ)) σ) (rowSites n F : Set Site))
    (hB₃ : DependsOn (fun σ => B₃.indicator (fun _ => (1 : ℝ)) σ) (pairSites n F : Set Site))
    (hR₁ : RareFor u R B₁ (rowSites 0 F) s γ) (hR₂ : RareFor u R B₂ (rowSites n F) s γ) (hR₃ : RareFor u R B₃ (pairSites n F) s γ)
    (hs : s ≤ (m : ℝ) / R) {a : ℝ} {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    (∑ ω, ∑ ω', (if badPair F (B₁ ∪ B₂ ∪ B₃) ω.2.1 ω'.2.1 then pairPr u R n (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω') else 0) *
        ‖cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) f‖ ^ 2 ≤ 3 * (γ * (Real.exp (a * (m / R)) * ‖f‖) ^ 2)) ∧
      (∑ ω, ∑ ω', (if badPair F (B₁ ∪ B₂ ∪ B₃) ω.2.1 ω'.2.1 then pairPr u R n (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω') else 0) *
        ‖cellVal u R (X ∪ F ∪ Z) (glue X F Z ω') f‖ ^ 2 ≤ 3 * (γ * (Real.exp (a * (m / R)) * ‖f‖) ^ 2)) := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  set J := X ∪ F ∪ Z with hJ
  have hFJ : F ⊆ J := fun i hi => by simp [hJ, hi]
  have hsub : pairSites n F ⊆ pairSites n J := fun x hx => by
    rw [mem_pairSites] at hx ⊢
    exact ⟨hFJ hx.1, hx.2⟩
  have key : ∀ {t t' : ℤ}, OuterTimes n m t t' → ∑ ω : Trip X F Z, ∑ ω' : Trip X F Z,
      (if badPair F (B₁ ∪ B₂ ∪ B₃) ω.2.1 ω'.2.1 then pairPr u R n J (glue X F Z ω) (glue X F Z ω') else 0) *
        ‖cellVal u R J (rowAt t (twoRows (glue X F Z ω) (glue X F Z ω'))) f‖ ^ 2 ≤ 3 * (γ * (Real.exp (a * (m / R)) * ‖f‖) ^ 2) := by
    intro t t' ht
    have htS : rowSites t J ⊆ pairSites n J := by
      rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.subset_union_left
      · exact Finset.subset_union_right
    have hone : ∀ {B : Set Config} {N : Finset Site}, N ⊆ pairSites n F → DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site) →
        RareFor u R B N s γ → ∑ ω : Trip X F Z, ∑ ω' : Trip X F Z, pairPr u R n J (glue X F Z ω) (glue X F Z ω') *
          (B.indicator (fun _ => (1 : ℝ)) (twoRows (glue X F Z ω) (glue X F Z ω')) *
            ‖cellVal u R J (rowAt t (twoRows (glue X F Z ω) (glue X F Z ω'))) f‖ ^ 2) ≤ γ * (Real.exp (a * (m / R)) * ‖f‖) ^ 2 := by
      intro B N hN hBd hB
      have h1 := integral_rare_low hu R hn hB hBd hγ (hN.trans hsub) hs ht hf
      let Φ : Config → ℝ := fun σ => B.indicator (fun _ => (1 : ℝ)) σ * ‖cellVal u R J (rowAt t σ) f‖ ^ 2
      have hΦ : DependsOn Φ (pairSites n J : Set Site) :=
        dependsOn_op₂ (fun a b => a * b) (dependsOn_mono (hN.trans hsub) hBd) (dependsOn_mono htS (dependsOn_cellVal hu R t J f fun c => ‖c‖ ^ 2))
      have hΦc : ∀ x x' y y' : ℤ → Bool, (∀ i ∈ J, x i = x' i) → (∀ i ∈ J, y i = y' i) → Φ (twoRows x y) = Φ (twoRows x' y') :=
        fun x x' y y' hx hy => hΦ (twoRows_congr hn (fun i hi => (congrFun (rowAt_zero_twoRows _ _) i).trans (hx i hi))
          fun i hi => (congrFun (rowAt_twoRows hn' _ _) i).trans (hy i hi))
      change ∫ σ, Φ σ ∂(law u R) ≤ _ at h1
      rw [integral_eq_sum_pairs hu R hn J hΦ, sum_glue hXF hXZ hFZ (fun x => ∑ η' : J → Bool, pairPr u R n J x (extendOff J η') *
        Φ (twoRows x (extendOff J η'))) fun x y h => Finset.sum_congr rfl fun η' _ => by
          rw [pairPr_congr h fun _ _ => rfl, hΦc x y _ _ h fun _ _ => rfl]] at h1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)) h1
      exact (sum_glue hXF hXZ hFZ (fun y => pairPr u R n J (glue X F Z ω) y * Φ (twoRows (glue X F Z ω) y)) fun x y h => by
        rw [pairPr_congr (fun _ _ => rfl) h, hΦc _ _ x y (fun _ _ => rfl) h]).symm
    have a1 := hone (N := rowSites 0 F) Finset.subset_union_left hB₁ hR₁
    have a2 := hone (N := rowSites n F) Finset.subset_union_right hB₂ hR₂
    have a3 := hone (N := pairSites n F) (Finset.Subset.refl _) hB₃ hR₃
    refine le_trans (b := ∑ ω : Trip X F Z, ∑ ω' : Trip X F Z, pairPr u R n J (glue X F Z ω) (glue X F Z ω') *
          ((B₁.indicator (fun _ => (1 : ℝ)) (twoRows (glue X F Z ω) (glue X F Z ω')) +
            B₂.indicator (fun _ => (1 : ℝ)) (twoRows (glue X F Z ω) (glue X F Z ω')) +
            B₃.indicator (fun _ => (1 : ℝ)) (twoRows (glue X F Z ω) (glue X F Z ω'))) *
              ‖cellVal u R J (rowAt t (twoRows (glue X F Z ω) (glue X F Z ω'))) f‖ ^ 2)) ?_ ?_
    · refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hP0 : 0 ≤ pairPr u R n J (glue X F Z ω) (glue X F Z ω') := measureReal_nonneg
      have hi : ∀ B : Set Config, 0 ≤ B.indicator (fun _ => (1 : ℝ)) (twoRows (glue X F Z ω) (glue X F Z ω')) := fun B =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      split_ifs with hb
      · refine le_mul_of_one_le_right hP0 ?_
        have hag : ∀ x ∈ pairSites n F, twoRows (glue X F Z ω) (glue X F Z ω') x = twoRows (extendOff F ω.2.1) (extendOff F ω'.2.1) x :=
          twoRows_congr hn (fun i hi => (congrFun (rowAt_zero_twoRows _ _) i).trans (glue_mid hXF ω hi))
            fun i hi => (congrFun (rowAt_twoRows hn' _ _) i).trans (glue_mid hXF ω' hi)
        rcases hb with (hb | hb) | hb
        · have h1 := (mem_iff_of_dependsOn hB₁ fun x hx => hag x (Finset.mem_union_left _ hx)).2 hb
          rw [Set.indicator_of_mem h1]
          linarith [hi B₂, hi B₃]
        · have h1 := (mem_iff_of_dependsOn hB₂ fun x hx => hag x (Finset.mem_union_right _ hx)).2 hb
          rw [Set.indicator_of_mem h1]
          linarith [hi B₁, hi B₃]
        · have h1 := (mem_iff_of_dependsOn hB₃ hag).2 hb
          rw [Set.indicator_of_mem h1]
          linarith [hi B₁, hi B₂]
      · exact mul_nonneg hP0 (add_nonneg (add_nonneg (hi _) (hi _)) (hi _))
    · simp only [add_mul, mul_add, Finset.sum_add_distrib] at a1 a2 a3 ⊢
      linarith
  constructor
  · have h1 := key (t := 0) (t' := -m) (Or.inl ⟨rfl, rfl⟩)
    simpa only [rowAt_zero_twoRows] using h1
  · have h1 := key (t := n) (t' := n + m) (Or.inr ⟨rfl, rfl⟩)
    simpa only [rowAt_twoRows hn'] using h1

end

end IsingParticleCounting
