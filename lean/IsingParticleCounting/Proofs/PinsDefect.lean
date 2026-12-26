-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.GlobalMarkov

@[expose] public section

/-!
# Differences of increasing functions in disjoint boxes

`IsDefect μ bd X s Φ Ψ`: the functions `Φ ≥ Ψ` of the spins on `X` are increasing, and the mean of `Φ`, given plus spins on `bd`, minus the
mean of `Ψ`, given minus spins on `bd`, is at most `s`. Here `bd` is the outer boundary of a box that contains `X`, and `s` bounds the
size of the difference `Φ - Ψ`.

For boxes that are not adjacent, the conditional mean of a product of such differences, given any finite set of spins, is at most a
product of such differences of the same boxes with the same sizes, that depend on the given spins only (`FKGLaw.cex_prod_defect_le`).
So the product does not see the square of a conditional mean of a function of spins outside of the boxes
(`FKGLaw.integral_prod_defect_mul_sq_le`).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config}

/-- `Φ - Ψ` is a nonnegative difference of increasing functions of the spins on `X`, with a size at most `s` for the boundary `bd`. -/
structure IsDefect (μ : Measure Config) (bd X : Finset Site) (s : ℝ) (Φ Ψ : Config → ℝ) : Prop where
  mono_hi : Monotone Φ
  mono_lo : Monotone Ψ
  dep_hi : DependsOn Φ (X : Set Site)
  dep_lo : DependsOn Ψ (X : Set Site)
  le : ∀ σ, Ψ σ ≤ Φ σ
  size : cex μ bd (fun _ => true) Φ - cex μ bd (fun _ => false) Ψ ≤ s

namespace IsDefect

theorem const (h : FKGLaw μ) (bd X : Finset Site) {s : ℝ} (hs : 0 ≤ s) : IsDefect μ bd X s (fun _ => s) fun _ => 0 where
  mono_hi := fun _ _ _ => le_rfl
  mono_lo := fun _ _ _ => le_rfl
  dep_hi := fun _ _ _ => rfl
  dep_lo := fun _ _ _ => rfl
  le := fun _ => hs
  size := by rw [h.cex_const, h.cex_const, sub_zero]

theorem add (h : FKGLaw μ) {bd X : Finset Site} {s s' : ℝ} {Φ Ψ Φ' Ψ' : Config → ℝ} (h1 : IsDefect μ bd X s Φ Ψ)
    (h2 : IsDefect μ bd X s' Φ' Ψ') : IsDefect μ bd X (s + s') (fun σ => Φ σ + Φ' σ) fun σ => Ψ σ + Ψ' σ where
  mono_hi := fun _ _ hσ => add_le_add (h1.mono_hi hσ) (h2.mono_hi hσ)
  mono_lo := fun _ _ hσ => add_le_add (h1.mono_lo hσ) (h2.mono_lo hσ)
  dep_hi := dependsOn_op₂ (· + ·) h1.dep_hi h2.dep_hi
  dep_lo := dependsOn_op₂ (· + ·) h1.dep_lo h2.dep_lo
  le := fun σ => add_le_add (h1.le σ) (h2.le σ)
  size := by
    rw [h.cex_add _ _ h1.dep_hi h2.dep_hi, h.cex_add _ _ h1.dep_lo h2.dep_lo]
    linarith [h1.size, h2.size]

theorem const_mul (h : FKGLaw μ) {bd X : Finset Site} {s : ℝ} {Φ Ψ : Config → ℝ} (h1 : IsDefect μ bd X s Φ Ψ) {c : ℝ} (hc : 0 ≤ c) :
    IsDefect μ bd X (c * s) (fun σ => c * Φ σ) fun σ => c * Ψ σ where
  mono_hi := fun _ _ hσ => mul_le_mul_of_nonneg_left (h1.mono_hi hσ) hc
  mono_lo := fun _ _ hσ => mul_le_mul_of_nonneg_left (h1.mono_lo hσ) hc
  dep_hi := dependsOn_op (c * ·) h1.dep_hi
  dep_lo := dependsOn_op (c * ·) h1.dep_lo
  le := fun σ => mul_le_mul_of_nonneg_left (h1.le σ) hc
  size := by
    rw [h.cex_const_mul, h.cex_const_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left h1.size hc

theorem sum (h : FKGLaw μ) {bd X : Finset Site} {ι : Type*} (J : Finset ι) {s : ι → ℝ} {Φ Ψ : ι → Config → ℝ}
    (hd : ∀ j ∈ J, IsDefect μ bd X (s j) (Φ j) (Ψ j)) :
    IsDefect μ bd X (∑ j ∈ J, s j) (fun σ => ∑ j ∈ J, Φ j σ) fun σ => ∑ j ∈ J, Ψ j σ := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using const h bd X le_rfl
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hd j (Finset.mem_insert_self _ _)).add h (ih fun i hi => hd i (Finset.mem_insert_of_mem hi))

theorem mono_size {bd X : Finset Site} {s s' : ℝ} {Φ Ψ : Config → ℝ} (h1 : IsDefect μ bd X s Φ Ψ) (hs : s ≤ s') :
    IsDefect μ bd X s' Φ Ψ := { h1 with size := h1.size.trans hs }

/-- Without spins the difference is a number, at most the size. -/
theorem sub_le_of_empty (h : FKGLaw μ) {bd X : Finset Site} {s : ℝ} {Φ Ψ : Config → ℝ} (h1 : IsDefect μ bd X s Φ Ψ) (hX : X = ∅)
    (σ : Config) : Φ σ - Ψ σ ≤ s := by
  have e : ∀ {F : Config → ℝ}, DependsOn F (X : Set Site) → F = fun _ => F σ := fun hF => funext fun τ => hF fun x hx => by
    simp [hX] at hx
  have h2 := h1.size
  rw [e h1.dep_hi, e h1.dep_lo, h.cex_const, h.cex_const] at h2
  exact h2

end IsDefect

/-- Finitely many boxes `Q i` with outer boundaries `bd i`. No box meets another box or the outer boundary of one of them. -/
structure SepBoxes {ι : Type*} (I : Finset ι) (Q bd : ι → Finset Site) : Prop where
  edge : ∀ i ∈ I, ∀ x y, Adj x y → x ∈ Q i → y ∉ Q i → y ∈ bd i
  bd_off : ∀ i ∈ I, ∀ j ∈ I, Disjoint (bd i) (Q j)
  disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)

theorem SepBoxes.subset {ι : Type*} {I I' : Finset ι} {Q bd : ι → Finset Site} (hQ : SepBoxes I Q bd) (hI : I' ⊆ I) :
    SepBoxes I' Q bd where
  edge := fun i hi => hQ.edge i (hI hi)
  bd_off := fun i hi j hj => hQ.bd_off i (hI hi) j (hI hj)
  disj := fun i hi j hj => hQ.disj i (hI hi) j (hI hj)

theorem dependsOn_prod {ι : Type*} (I : Finset ι) {X : ι → Finset Site} {f : ι → Config → ℝ}
    (hf : ∀ i ∈ I, DependsOn (f i) (X i : Set Site)) {A : Finset Site} (hA : ∀ i ∈ I, X i ⊆ A) :
    DependsOn (fun σ => ∏ i ∈ I, f i σ) (A : Set Site) :=
  fun _ _ hs => Finset.prod_congr rfl fun i hi => hf i hi fun x hx => hs x (hA i hi hx)

/-- **Independence of the boxes**, given a finite set of spins that contains the outer boundaries. -/
theorem FKGLaw.cex_prod_boxes (h : FKGLaw μ) (hM : MarkovLaw μ) {ι : Type*} {I : Finset ι} {Q bd : ι → Finset Site}
    (hQ : SepBoxes I Q bd) {E : Finset Site} (hE : ∀ i ∈ I, bd i ⊆ E) {f : ι → Config → ℝ}
    (hf : ∀ i ∈ I, DependsOn (f i) (Q i : Set Site)) (τ : Config) :
    cex μ E τ (fun σ => ∏ i ∈ I, f i σ) = ∏ i ∈ I, cex μ E τ (f i) := by
  classical
  have := h.prob
  induction I using Finset.induction_on with
  | empty => simpa using h.cex_const E τ 1
  | insert i I hi ih =>
    have hsub : I ⊆ insert i I := Finset.subset_insert _ _
    have hiI : i ∈ insert i I := Finset.mem_insert_self _ _
    have hfi := hf i hiI
    set W := I.biUnion Q with hW
    have hG : DependsOn (fun σ => ∏ j ∈ I, f j σ) (W : Set Site) :=
      dependsOn_prod I (X := Q) (fun j hj => hf j (hsub hj)) fun j hj => Finset.subset_biUnion_of_mem Q hj
    have hWi : ∀ x ∈ W, x ∉ (Q i : Set Site) := by
      intro x hx hxi
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx
      exact Finset.disjoint_left.1 (hQ.disj i hiI j (hsub hj) fun hc => hi (hc ▸ hj)) hxi hxj
    simp only [Finset.prod_insert hi]
    rw [← ih (hQ.subset hsub) (fun j hj => hE j (hsub hj)) fun j hj => hf j (hsub hj)]
    have hdep : DependsOn (fun σ => f i σ * ∏ j ∈ I, f j σ) ((Q i ∪ W : Finset Site) : Set Site) :=
      dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hfi) (dependsOn_mono Finset.subset_union_right hG)
    rw [← h.cex_tower E τ W (integrable_of_dependsOn μ hdep), ← h.cex_const_mul]
    refine h.cex_congr_fun fun σ hσ => ?_
    have h1 : cex μ (E ∪ W) σ (fun σ' => f i σ' * ∏ j ∈ I, f j σ') = cex μ (E ∪ W) σ fun σ' => (∏ j ∈ I, f j σ) * f i σ' :=
      h.cex_congr_fun fun σ' hσ' => by
        have h2 : ∏ j ∈ I, f j σ' = ∏ j ∈ I, f j σ := hG fun x hx => hσ' x (Finset.mem_union_right _ hx)
        rw [h2, mul_comm]
    rw [h1, h.cex_const_mul, cex_markov h hM (D := (Q i : Set Site)) (U := Q i) (fun x hx => hx) hWi
      (fun x y hxy hx hy => Or.inr (hE i hiI (hQ.edge i hiI x y hxy hx hy))) hfi,
      cex_congr_left μ (n' := τ) (fun x hx => hσ x hx), mul_comm]

/-- **Product rule.** The conditional mean of a product of nonnegative differences of disjoint boxes, given the spins on any finite set
`Y`, is at most a product of nonnegative differences of the same boxes with the same sizes, that depend on the spins on `Y` only. -/
theorem FKGLaw.cex_prod_defect_le (h : FKGLaw μ) (hM : MarkovLaw μ) {ι : Type*} {I : Finset ι} {Q bd X : ι → Finset Site}
    (hQ : SepBoxes I Q bd) (hX : ∀ i ∈ I, X i ⊆ Q i) {s : ι → ℝ} {Φ Ψ : ι → Config → ℝ}
    (hd : ∀ i ∈ I, IsDefect μ (bd i) (X i) (s i) (Φ i) (Ψ i)) (Y : Finset Site) :
    ∃ Φ' Ψ' : ι → Config → ℝ, (∀ i ∈ I, IsDefect μ (bd i) (Y ∩ Q i) (s i) (Φ' i) (Ψ' i)) ∧
      ∀ σ, cex μ Y σ (fun τ => ∏ i ∈ I, (Φ i τ - Ψ i τ)) ≤ ∏ i ∈ I, (Φ' i σ - Ψ' i σ) := by
  classical
  have := h.prob
  -- the conditional means with the sign `c` on the outer boundary
  let m : Bool → (Config → ℝ) → ι → Config → ℝ := fun c F i σ =>
    cex μ (bd i ∪ Y ∩ Q i) ((bd i).piecewise (fun _ => c) σ) F
  have hmdep : ∀ c F i, DependsOn (m c F i) ((Y ∩ Q i : Finset Site) : Set Site) := by
    intro c F i σ τ hστ
    refine cex_congr_left μ (fun x hx => ?_) F
    by_cases hxb : x ∈ bd i
    · simp [hxb]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hxb]
      exact hστ x ((Finset.mem_union.1 hx).resolve_left hxb)
  have hmmono : ∀ c F i, Monotone F → DependsOn F (X i : Set Site) → Monotone (m c F i) := by
    intro c F i hF hFX σ τ hστ
    refine h.cex_mono_left hF hFX fun x _ => ?_
    by_cases hxb : x ∈ bd i
    · simp [hxb]
    · simp only [Finset.piecewise_eq_of_notMem _ _ _ hxb]
      exact hστ x
  have hmtower : ∀ c F i, DependsOn F (X i : Set Site) → cex μ (bd i) (fun _ => c) (m c F i) = cex μ (bd i) (fun _ => c) F := by
    intro c F i hFX
    rw [← h.cex_tower (bd i) (fun _ => c) (Y ∩ Q i) (integrable_of_dependsOn μ hFX)]
    refine h.cex_congr_fun fun σ hσ => cex_congr_left μ (fun x _ => ?_) F
    by_cases hxb : x ∈ bd i
    · rw [Finset.piecewise_eq_of_mem _ _ _ hxb, hσ x hxb]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hxb]
  have hbd : ∀ i (σ : Config), ∀ x ∈ bd i ∪ Y ∩ Q i,
      (bd i).piecewise (fun _ => false) σ x ≤ (bd i).piecewise (fun _ => true) σ x := by
    intro i σ x _
    by_cases hxb : x ∈ bd i <;> simp [hxb]
  refine ⟨fun i => m true (Φ i) i, fun i => m false (Ψ i) i, fun i hi => ?_, fun σ => ?_⟩
  · exact
      { mono_hi := hmmono _ _ _ (hd i hi).mono_hi (hd i hi).dep_hi
        mono_lo := hmmono _ _ _ (hd i hi).mono_lo (hd i hi).dep_lo
        dep_hi := hmdep _ _ _
        dep_lo := hmdep _ _ _
        le := fun σ => (h.cex_mono_left (hd i hi).mono_lo (hd i hi).dep_lo (hbd i σ)).trans
          (h.cex_le_cex (hd i hi).dep_lo (hd i hi).dep_hi fun τ _ => (hd i hi).le τ)
        size := by rw [hmtower _ _ _ (hd i hi).dep_hi, hmtower _ _ _ (hd i hi).dep_lo]; exact (hd i hi).size }
  · set E := Y ∪ I.biUnion bd with hE
    have hωdep : ∀ i ∈ I, DependsOn (fun τ => Φ i τ - Ψ i τ) (X i : Set Site) := fun i hi =>
      dependsOn_op₂ (· - ·) (hd i hi).dep_hi (hd i hi).dep_lo
    have hprod : DependsOn (fun τ => ∏ i ∈ I, (Φ i τ - Ψ i τ)) ((I.biUnion X : Finset Site) : Set Site) :=
      dependsOn_prod I (X := X) hωdep fun i hi => Finset.subset_biUnion_of_mem X hi
    have hm' : DependsOn (fun σ => ∏ i ∈ I, (m true (Φ i) i σ - m false (Ψ i) i σ)) (Y : Set Site) :=
      dependsOn_prod I (X := fun i => Y ∩ Q i) (fun i _ => dependsOn_op₂ (· - ·) (hmdep _ _ _) (hmdep _ _ _))
        fun i _ => Finset.inter_subset_left
    rw [← h.cex_tower Y σ (I.biUnion bd) (integrable_of_dependsOn μ hprod), ← hE]
    refine le_trans (h.cex_le_cex (A := E) (dependsOn_cex μ E _) (dependsOn_mono Finset.subset_union_left hm') fun τ _ => ?_)
      (le_of_eq (h.cex_of_dependsOn Y σ hm'))
    have hbE : ∀ i ∈ I, bd i ⊆ E := fun i hi =>
      (Finset.subset_biUnion_of_mem bd hi).trans Finset.subset_union_right
    rw [h.cex_prod_boxes hM hQ hbE fun i hi => dependsOn_mono (hX i hi) (hωdep i hi)]
    -- given the spins on `E`, a function of the spins in the box depends on those on its boundary and on `Y` in the box
    have hloc : ∀ i ∈ I, ∀ F : Config → ℝ, DependsOn F (X i : Set Site) → cex μ E τ F = cex μ (bd i ∪ Y ∩ Q i) τ F := by
      intro i hi F hF
      have hEeq : E = (bd i ∪ Y ∩ Q i) ∪ E \ Q i := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · intro hx
          by_cases hxQ : x ∈ Q i
          · refine Or.inl (Or.inr ⟨?_, hxQ⟩)
            rcases Finset.mem_union.1 hx with hY | hb
            · exact hY
            · obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hb
              exact absurd hxQ (Finset.disjoint_left.1 (hQ.bd_off j hj i hi) hxj)
          · exact Or.inr ⟨hx, hxQ⟩
        · rintro ((hx | hx) | hx)
          · exact hbE i hi hx
          · exact Finset.mem_union_left _ hx.1
          · exact hx.1
      conv_lhs => rw [hEeq]
      exact cex_markov h hM (D := (Q i : Set Site)) (U := X i) (fun x hx => hX i hi hx)
        (fun x hx => (Finset.mem_sdiff.1 hx).2)
        (fun x y hxy hx hy => Or.inr (Finset.mem_union_left _ (hQ.edge i hi x y hxy hx hy))) hF τ
    refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
    · rw [← h.cex_const E τ 0]
      exact h.cex_le_cex (A := X i) (fun _ _ _ => rfl) (hωdep i hi) fun τ' _ => sub_nonneg.2 ((hd i hi).le τ')
    · rw [h.cex_sub _ _ (hd i hi).dep_hi (hd i hi).dep_lo, hloc i hi _ (hd i hi).dep_hi, hloc i hi _ (hd i hi).dep_lo]
      refine sub_le_sub (h.cex_mono_left (hd i hi).mono_hi (hd i hi).dep_hi fun x _ => ?_)
        (h.cex_mono_left (hd i hi).mono_lo (hd i hi).dep_lo fun x _ => ?_)
      · by_cases hxb : x ∈ bd i <;> simp [hxb]
      · by_cases hxb : x ∈ bd i <;> simp [hxb]

/-- Jensen's inequality for a square. -/
theorem FKGLaw.cex_sq_le (h : FKGLaw μ) (N : Finset Site) (n : Config) {w : Config → ℝ} {A : Finset Site}
    (hw : DependsOn w (A : Set Site)) : cex μ N n w ^ 2 ≤ cex μ N n fun σ => w σ ^ 2 := by
  set a := cex μ N n w with ha
  have h1 : 0 ≤ cex μ N n fun σ => (w σ ^ 2 - 2 * a * w σ) + a ^ 2 := by
    rw [← h.cex_const N n 0]
    exact h.cex_le_cex (A := A) (fun _ _ _ => rfl) (dependsOn_op (fun t => (t ^ 2 - 2 * a * t) + a ^ 2) hw) fun σ _ => by
      nlinarith [sq_nonneg (w σ - a)]
  rw [h.cex_add N n (A := A) (dependsOn_op (fun t => t ^ 2 - 2 * a * t) hw) (g := fun _ => a ^ 2) (fun _ _ _ => rfl),
    h.cex_sub N n (A := A) (dependsOn_op (fun t => t ^ 2) hw) (dependsOn_op (fun t => 2 * a * t) hw), h.cex_const,
    h.cex_const_mul, ← ha] at h1
  nlinarith

/-- **The product does not see the square of a conditional mean** of a function `w` of spins outside of the boxes. -/
theorem FKGLaw.integral_prod_defect_mul_sq_le (h : FKGLaw μ) (hM : MarkovLaw μ) {ι : Type*} {I : Finset ι} {Q bd X : ι → Finset Site}
    (hQ : SepBoxes I Q bd) (hX : ∀ i ∈ I, X i ⊆ Q i) {s : ι → ℝ} {Φ Ψ : ι → Config → ℝ}
    (hd : ∀ i ∈ I, IsDefect μ (bd i) (X i) (s i) (Φ i) (Ψ i)) (A₂ A₀ : Finset Site) {w : Config → ℝ}
    (hw : DependsOn w (A₀ : Set Site)) (hA₀ : ∀ i ∈ I, Disjoint A₀ (Q i)) :
    ∫ σ, (∏ i ∈ I, (Φ i σ - Ψ i σ)) * cex μ A₂ σ w ^ 2 ∂μ ≤ (∏ i ∈ I, s i) * ∫ σ, w σ ^ 2 ∂μ := by
  classical
  have := h.prob
  have hpos : ∀ {X : ι → Finset Site} {Φ Ψ : ι → Config → ℝ}, (∀ i ∈ I, IsDefect μ (bd i) (X i) (s i) (Φ i) (Ψ i)) →
      ∀ σ, 0 ≤ ∏ i ∈ I, (Φ i σ - Ψ i σ) := fun hd σ => Finset.prod_nonneg fun i hi => sub_nonneg.2 ((hd i hi).le σ)
  have hdep : ∀ {X : ι → Finset Site} {Φ Ψ : ι → Config → ℝ}, (∀ i ∈ I, IsDefect μ (bd i) (X i) (s i) (Φ i) (Ψ i)) →
      DependsOn (fun σ => ∏ i ∈ I, (Φ i σ - Ψ i σ)) ((I.biUnion X : Finset Site) : Set Site) := fun {X} {Φ} {Ψ} hd =>
    dependsOn_prod I (X := X) (fun i hi => dependsOn_op₂ (· - ·) (hd i hi).dep_hi (hd i hi).dep_lo) fun i hi =>
      Finset.subset_biUnion_of_mem X hi
  have hw2 : DependsOn (fun σ => w σ ^ 2) (A₀ : Set Site) := dependsOn_op (· ^ 2) hw
  have hi2 : ∀ {f g : Config → ℝ} {A B : Finset Site}, DependsOn f (A : Set Site) → DependsOn g (B : Set Site) →
      Integrable (fun σ => f σ * g σ) μ := fun {f g A B} hf hg => integrable_of_dependsOn μ (A := A ∪ B)
    (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hf) (dependsOn_mono Finset.subset_union_right hg))
  obtain ⟨Φ₁, Ψ₁, hd₁, h₁⟩ := h.cex_prod_defect_le hM hQ hX hd A₂
  obtain ⟨Φ₂, Ψ₂, hd₂, h₂⟩ := h.cex_prod_defect_le hM hQ (fun i _ => Finset.inter_subset_right) hd₁ A₀
  have hdep₁ : DependsOn (fun σ => ∏ i ∈ I, (Φ₁ i σ - Ψ₁ i σ)) (A₂ : Set Site) :=
    dependsOn_prod I (X := fun i => A₂ ∩ Q i) (fun i hi => dependsOn_op₂ (· - ·) (hd₁ i hi).dep_hi (hd₁ i hi).dep_lo)
      fun i _ => Finset.inter_subset_left
  have hc2 : ∀ σ, 0 ≤ cex μ A₂ σ fun σ => w σ ^ 2 := fun σ => by
    rw [← h.cex_const A₂ σ 0]
    exact h.cex_le_cex (A := A₀) (fun _ _ _ => rfl) hw2 fun τ _ => sq_nonneg _
  calc ∫ σ, (∏ i ∈ I, (Φ i σ - Ψ i σ)) * cex μ A₂ σ w ^ 2 ∂μ
      ≤ ∫ σ, (∏ i ∈ I, (Φ i σ - Ψ i σ)) * cex μ A₂ σ (fun σ => w σ ^ 2) ∂μ :=
        integral_mono (hi2 (hdep hd) (dependsOn_op (· ^ 2) (dependsOn_cex μ A₂ w))) (hi2 (hdep hd) (dependsOn_cex μ A₂ _))
          fun σ => mul_le_mul_of_nonneg_left (h.cex_sq_le A₂ σ hw) (hpos hd σ)
    _ = ∫ σ, cex μ A₂ σ (fun σ => ∏ i ∈ I, (Φ i σ - Ψ i σ)) * cex μ A₂ σ (fun σ => w σ ^ 2) ∂μ :=
        (integral_cex_mul h A₂ (hdep hd) (dependsOn_cex μ A₂ _)).symm
    _ ≤ ∫ σ, (∏ i ∈ I, (Φ₁ i σ - Ψ₁ i σ)) * cex μ A₂ σ (fun σ => w σ ^ 2) ∂μ :=
        integral_mono (hi2 (dependsOn_cex μ A₂ _) (dependsOn_cex μ A₂ _)) (hi2 hdep₁ (dependsOn_cex μ A₂ _))
          fun σ => mul_le_mul_of_nonneg_right (h₁ σ) (hc2 σ)
    _ = ∫ σ, w σ ^ 2 * ∏ i ∈ I, (Φ₁ i σ - Ψ₁ i σ) ∂μ := by
        rw [← integral_cex_mul h A₂ hw2 hdep₁]
        simp only [mul_comm]
    _ = ∫ σ, cex μ A₀ σ (fun σ => ∏ i ∈ I, (Φ₁ i σ - Ψ₁ i σ)) * w σ ^ 2 ∂μ := by
        rw [integral_cex_mul h A₀ hdep₁ hw2]
        simp only [mul_comm]
    _ ≤ ∫ σ, (∏ i ∈ I, s i) * w σ ^ 2 ∂μ := by
        refine integral_mono (hi2 (dependsOn_cex μ A₀ _) hw2) ((integrable_of_dependsOn μ hw2).const_mul _) fun σ => ?_
        refine mul_le_mul_of_nonneg_right ((h₂ σ).trans ?_) (sq_nonneg _)
        exact Finset.prod_le_prod₀ (fun i hi => sub_nonneg.2 ((hd₂ i hi).le σ)) fun i hi =>
          (hd₂ i hi).sub_le_of_empty h (Finset.disjoint_iff_inter_eq_empty.1 (hA₀ i hi)) σ
    _ = (∏ i ∈ I, s i) * ∫ σ, w σ ^ 2 ∂μ := integral_const_mul _ _

end IsingParticleCounting
