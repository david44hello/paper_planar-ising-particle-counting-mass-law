-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.KernelTail

@[expose] public section

/-!
# An interval of a row in three parts

The assignments on the union of three disjoint finite sets `X`, `F`, `Z` of a row are triples. The conditional expectations given the spins
on `X ∪ F ∪ Z` and on the unions of two of the sets are finite sums over these triples.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {u : ℝ} {R : ℕ}

/-! ### Triples of assignments -/

/-- The triples of assignments on `X`, `F`, `Z`. -/
abbrev Trip (X F Z : Finset ℤ) : Type := (X → Bool) × (F → Bool) × (Z → Bool)

/-- The assignment on `X ∪ F ∪ Z` with the given parts. -/
def glue (X F Z : Finset ℤ) (ω : Trip X F Z) : ℤ → Bool :=
  X.piecewise (extendOff X ω.1) (F.piecewise (extendOff F ω.2.1) (extendOff Z ω.2.2))

/-- The three parts of an assignment. -/
def parts (X F Z : Finset ℤ) (x : ℤ → Bool) : Trip X F Z := (fun i => x i, fun i => x i, fun i => x i)

section Glue
variable {X F Z : Finset ℤ}

theorem glue_left (ω : Trip X F Z) {i : ℤ} (hi : i ∈ X) : glue X F Z ω i = extendOff X ω.1 i := Finset.piecewise_eq_of_mem _ _ _ hi

theorem glue_mid (hXF : Disjoint X F) (ω : Trip X F Z) {i : ℤ} (hi : i ∈ F) : glue X F Z ω i = extendOff F ω.2.1 i := by
  rw [glue, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hXF hi), Finset.piecewise_eq_of_mem _ _ _ hi]

theorem glue_right (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (ω : Trip X F Z) {i : ℤ} (hi : i ∈ Z) :
    glue X F Z ω i = extendOff Z ω.2.2 i := by
  rw [glue, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hXZ hi),
    Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hFZ hi)]

theorem extendOff_of_mem {S : Finset ℤ} (η : S → Bool) {i : ℤ} (hi : i ∈ S) : extendOff S η i = η ⟨i, hi⟩ := extendOff_apply S η ⟨i, hi⟩

theorem glue_parts (x : ℤ → Bool) {i : ℤ} (hi : i ∈ X ∪ F ∪ Z) : glue X F Z (parts X F Z x) i = x i := by
  unfold glue
  by_cases h1 : i ∈ X
  · rw [Finset.piecewise_eq_of_mem _ _ _ h1, extendOff_of_mem _ h1]; rfl
  by_cases h2 : i ∈ F
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h1, Finset.piecewise_eq_of_mem _ _ _ h2, extendOff_of_mem _ h2]; rfl
  have h3 : i ∈ Z := by
    simp only [Finset.mem_union] at hi
    tauto
  rw [Finset.piecewise_eq_of_notMem _ _ _ h1, Finset.piecewise_eq_of_notMem _ _ _ h2, extendOff_of_mem _ h3]
  rfl

theorem parts_glue (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (ω : Trip X F Z) : parts X F Z (glue X F Z ω) = ω := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact (glue_left ω i.2).trans (extendOff_apply X _ i)
  · exact (glue_mid hXF ω i.2).trans (extendOff_apply F _ i)
  · exact (glue_right hXZ hFZ ω i.2).trans (extendOff_apply Z _ i)

/-- Sums over the assignments on `X ∪ F ∪ Z` are sums over the triples. -/
theorem sum_glue {M : Type*} [AddCommMonoid M] (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (G : (ℤ → Bool) → M)
    (hG : ∀ x y, (∀ i ∈ X ∪ F ∪ Z, x i = y i) → G x = G y) :
    ∑ η : (X ∪ F ∪ Z : Finset ℤ) → Bool, G (extendOff (X ∪ F ∪ Z) η) = ∑ ω, G (glue X F Z ω) := by
  refine Fintype.sum_equiv ⟨fun η => parts X F Z (extendOff (X ∪ F ∪ Z) η), fun ω i => glue X F Z ω i, fun η => ?_, fun ω => ?_⟩ _ _ fun η => ?_
  · funext i
    exact (glue_parts _ i.2).trans (extendOff_apply _ η i)
  · refine Eq.trans ?_ (parts_glue hXF hXZ hFZ ω)
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact extendOff_of_mem (S := X ∪ F ∪ Z) (fun i => glue X F Z ω i) (i := i) (by simp [i.2])
    · exact extendOff_of_mem (S := X ∪ F ∪ Z) (fun i => glue X F Z ω i) (i := i) (by simp [i.2])
    · exact extendOff_of_mem (S := X ∪ F ∪ Z) (fun i => glue X F Z ω i) (i := i) (by simp [i.2])
  · exact hG _ _ fun i hi => (glue_parts _ hi).symm

theorem cyl_union_eq (S T : Finset ℤ) (x : ℤ → Bool) : cyl (S ∪ T) x = cyl S x ∩ cyl T x := by
  ext σ
  simp only [mem_cyl, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩, fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem cyl_glue_right (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a : X → Bool) (f : F → Bool) (z z' : Z → Bool) :
    cyl (X ∪ F ∪ Z) (glue X F Z (a, f, z)) = cyl (X ∪ F) (glue X F Z (a, f, z')) ∩ cyl Z (extendOff Z z) := by
  rw [cyl_union_eq]
  congr 1
  · refine cyl_congr fun i hi => ?_
    rcases Finset.mem_union.1 hi with h | h
    · rw [glue_left _ h, glue_left _ h]
    · rw [glue_mid hXF _ h, glue_mid hXF _ h]
  · exact cyl_congr fun i hi => glue_right hXZ hFZ _ hi

theorem cyl_glue_left (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a a' : X → Bool) (f : F → Bool) (z : Z → Bool) :
    cyl (X ∪ F ∪ Z) (glue X F Z (a, f, z)) = cyl (F ∪ Z) (glue X F Z (a', f, z)) ∩ cyl X (extendOff X a) := by
  rw [Finset.union_assoc, Finset.union_comm X, cyl_union_eq]
  congr 1
  · refine cyl_congr fun i hi => ?_
    rcases Finset.mem_union.1 hi with h | h
    · rw [glue_mid hXF _ h, glue_mid hXF _ h]
    · rw [glue_right hXZ hFZ _ h, glue_right hXZ hFZ _ h]
  · exact cyl_congr fun i hi => glue_left _ hi

theorem cyl_glue_mid_left (hXF : Disjoint X F) (a : X → Bool) (f : F → Bool) (z : Z → Bool) :
    cyl (X ∪ F) (glue X F Z (a, f, z)) = cyl F (extendOff F f) ∩ cyl X (extendOff X a) := by
  rw [Finset.union_comm X, cyl_union_eq]
  congr 1
  · exact cyl_congr fun i hi => glue_mid hXF _ hi
  · exact cyl_congr fun i hi => glue_left _ hi

end Glue

/-! ### Sums over the assignments on one part -/

theorem sum_setIntegral_inter_cyl {μ : Measure (ℤ → Bool)} {g : (ℤ → Bool) → ℂ} (hg : Integrable g μ) (W : Set (ℤ → Bool)) (S : Finset ℤ) :
    ∑ s : S → Bool, ∫ x in W ∩ cyl S (extendOff S s), g x ∂μ = ∫ x in W, g x ∂μ := by
  classical
  have h1 : ∀ s : S → Bool, ∫ x in W ∩ cyl S (extendOff S s), g x ∂μ = ∫ x in W, (cyl S (extendOff S s)).indicator g x ∂μ := fun s =>
    (setIntegral_indicator (measurableSet_cyl _ _)).symm
  simp only [h1]
  rw [← integral_finsetSum _ fun s _ => (hg.integrableOn).indicator (measurableSet_cyl _ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [Finset.sum_eq_single fun i : S => x i]
  · exact Set.indicator_of_mem (mem_cyl_extendOff.2 rfl) _
  · intro s _ hs
    exact Set.indicator_of_notMem (fun h => hs (mem_cyl_extendOff.1 h).symm) _
  · simp

theorem sum_measureReal_inter_cyl {μ : Measure (ℤ → Bool)} [IsFiniteMeasure μ] {W : Set (ℤ → Bool)} (S : Finset ℤ) :
    ∑ s : S → Bool, μ.real (W ∩ cyl S (extendOff S s)) = μ.real W := by
  have h1 := sum_setIntegral_inter_cyl (integrable_const (μ := μ) (1 : ℂ)) W S
  simp only [setIntegral_const, Complex.real_smul, mul_one] at h1
  exact_mod_cast h1

section Row
variable {X F Z : Finset ℤ}

theorem sum_cellPr_right (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a : X → Bool) (f : F → Bool)
    (z' : Z → Bool) : ∑ z, cellPr u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) = cellPr u R (X ∪ F) (glue X F Z (a, f, z')) := by
  have := isProbabilityMeasure_rowLaw hu R
  simp only [cellPr, cyl_glue_right hXF hXZ hFZ a f _ z']
  exact sum_measureReal_inter_cyl Z

theorem sum_cellPr_left (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a' : X → Bool) (f : F → Bool)
    (z : Z → Bool) : ∑ a, cellPr u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) = cellPr u R (F ∪ Z) (glue X F Z (a', f, z)) := by
  have := isProbabilityMeasure_rowLaw hu R
  simp only [cellPr, cyl_glue_left hXF hXZ hFZ _ a' f z]
  exact sum_measureReal_inter_cyl X

theorem sum_cellPr_mid (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (f : F → Bool) (z : Z → Bool) :
    ∑ a, cellPr u R (X ∪ F) (glue X F Z (a, f, z)) = cellPr u R F (extendOff F f) := by
  have := isProbabilityMeasure_rowLaw hu R
  simp only [cellPr, cyl_glue_mid_left hXF _ f z]
  exact sum_measureReal_inter_cyl X

/-! ### The value of a conditional expectation -/

/-- The value of `E_S f` at the assignment `x`. -/
noncomputable def cellVal (u : ℝ) (R : ℕ) (S : Finset ℤ) (x : ℤ → Bool) (f : RowSpace u R) : ℂ :=
  ⟪cellOne u R S x, f⟫_ℂ / (cellPr u R S x : ℂ)

theorem cellVal_congr (hu : 0 ≤ u) (R : ℕ) {S : Finset ℤ} {x y : ℤ → Bool} (h : ∀ i ∈ S, x i = y i) (f : RowSpace u R) :
    cellVal u R S x f = cellVal u R S y f := by
  rw [cellVal, cellVal, cellOne_congr hu R h, cellPr_congr h]

theorem cellPr_mul_cellVal (hu : 0 ≤ u) (R : ℕ) (S : Finset ℤ) (x : ℤ → Bool) (f : RowSpace u R) :
    (cellPr u R S x : ℂ) * cellVal u R S x f = ⟪cellOne u R S x, f⟫_ℂ :=
  mul_div_cancel₀ _ (by exact_mod_cast (cellPr_pos hu R S x).ne')

theorem cellVal_sub (S : Finset ℤ) (x : ℤ → Bool) (f g : RowSpace u R) : cellVal u R S x (f - g) = cellVal u R S x f - cellVal u R S x g := by
  rw [cellVal, inner_sub_right, sub_div]
  rfl

theorem cellOne_mem (hu : 0 ≤ u) (R : ℕ) {S : Finset ℤ} {A : Set ℤ} (hS : ∀ i ∈ S, i ∈ A) (x : ℤ → Bool) :
    cellOne u R S x ∈ lpMeas ℂ ℂ (spinAlg A) 2 (rowLaw u R) := Submodule.smul_mem _ _ (cellVec_mem hu R hS x)

theorem rowExp_cellOne (hu : 0 ≤ u) (R : ℕ) {S S' : Finset ℤ} (h : S ⊆ S') (x : ℤ → Bool) :
    rowExp u R S' (cellOne u R S x) = cellOne u R S x := rowExp_of_mem (cellOne_mem hu R (fun _ hi => h hi) x)

/-- The values of `E_S f` on the cells of a larger set. -/
theorem cellVal_rowExp (hu : 0 ≤ u) (R : ℕ) {S S' : Finset ℤ} (h : S ⊆ S') (x : ℤ → Bool) (f : RowSpace u R) :
    cellVal u R S' x (rowExp u R S f) = cellVal u R S x f := by
  classical
  have hp : (cellPr u R S' x : ℂ) ≠ 0 := by exact_mod_cast (cellPr_pos hu R S' x).ne'
  rw [cellVal, div_eq_iff hp, rowExp_eq_sum_cellOne hu, inner_sum, Finset.sum_eq_single fun i : S => x i]
  · have h1 : ∀ i ∈ S, extendOff S (fun i : S => x i) i = x i := fun i hi => extendOff_of_mem (fun i : S => x i) hi
    have h2 : cyl S' x ∩ cyl S x = cyl S' x := Set.inter_eq_left.2 (cyl_anti h x)
    rw [inner_smul_right, cellOne_congr hu R h1, cellPr_congr h1, inner_cellOne_cellOne hu, h2]
    rfl
  · intro η _ hη
    have h2 : cyl S' x ∩ cyl S (extendOff S η) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy => hη ?_
      rw [← mem_cyl_extendOff.1 hy.2]
      exact funext fun i => hy.1 i (h i.2)
    rw [inner_smul_right, inner_cellOne_cellOne hu, h2]
    simp
  · simp

/-- The conditional expectation given the spins on the three parts. -/
theorem rowExp_eq_sum_trip (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (f : RowSpace u R) :
    rowExp u R (X ∪ F ∪ Z : Finset ℤ) f =
      ∑ ω, cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) f • cellOne u R (X ∪ F ∪ Z) (glue X F Z ω) := by
  rw [rowExp_eq_sum_cellOne hu]
  exact sum_glue hXF hXZ hFZ (fun x => cellVal u R (X ∪ F ∪ Z) x f • cellOne u R (X ∪ F ∪ Z) x) fun x y h => by
    rw [cellVal_congr hu R h, cellOne_congr hu R h]

/-- Scalar products of functions of the spins on the three parts. -/
theorem inner_eq_sum_trip (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) {g : RowSpace u R}
    (hg : rowExp u R (X ∪ F ∪ Z : Finset ℤ) g = g) (f : RowSpace u R) :
    ⟪g, f⟫_ℂ = ∑ ω, (cellPr u R (X ∪ F ∪ Z) (glue X F Z ω) : ℂ) *
      (conj (cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) g) * cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) f) := by
  conv_lhs => rw [← hg, rowExp_eq_sum_trip hu R hXF hXZ hFZ, sum_inner]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [inner_smul_left, ← cellPr_mul_cellVal hu]
  ring

theorem norm_sq_eq_sum_trip (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) {g : RowSpace u R}
    (hg : rowExp u R (X ∪ F ∪ Z : Finset ℤ) g = g) :
    ∑ ω, cellPr u R (X ∪ F ∪ Z) (glue X F Z ω) * ‖cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) g‖ ^ 2 = ‖g‖ ^ 2 := by
  have h1 := inner_eq_sum_trip hu R hXF hXZ hFZ hg g
  have h2 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ⟪g, g⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp
  refine (Complex.ofReal_injective ?_).symm
  rw [h2, h1]
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Sums over the assignments on the right part give the values for the union of the other two. -/
theorem sum_cellVal_right (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a : X → Bool) (f : F → Bool)
    (z' : Z → Bool) (g : RowSpace u R) :
    ∑ z, (cellPr u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) : ℂ) * cellVal u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) g =
      ⟪cellOne u R (X ∪ F) (glue X F Z (a, f, z')), g⟫_ℂ := by
  have := isProbabilityMeasure_rowLaw hu R
  simp only [cellPr_mul_cellVal hu, inner_cellOne hu, cyl_glue_right hXF hXZ hFZ a f _ z']
  exact sum_setIntegral_inter_cyl ((Lp.memLp g).integrable one_le_two) _ Z

theorem sum_cellVal_left (hu : 0 ≤ u) (R : ℕ) (hXF : Disjoint X F) (hXZ : Disjoint X Z) (hFZ : Disjoint F Z) (a' : X → Bool) (f : F → Bool)
    (z : Z → Bool) (g : RowSpace u R) :
    ∑ a, (cellPr u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) : ℂ) * cellVal u R (X ∪ F ∪ Z) (glue X F Z (a, f, z)) g =
      ⟪cellOne u R (F ∪ Z) (glue X F Z (a', f, z)), g⟫_ℂ := by
  have := isProbabilityMeasure_rowLaw hu R
  simp only [cellPr_mul_cellVal hu, inner_cellOne hu, cyl_glue_left hXF hXZ hFZ _ a' f z]
  exact sum_setIntegral_inter_cyl ((Lp.memLp g).integrable one_le_two) _ X

/-! ### Pairs of rows -/

/-- The joint probability of the assignments `x` and `y` on `S` in the rows at the times `0` and `n`. -/
noncomputable def pairPr (u : ℝ) (R n : ℕ) (S : Finset ℤ) (x y : ℤ → Bool) : ℝ :=
  (law u R).real (rowAt 0 ⁻¹' cyl S x ∩ rowAt n ⁻¹' cyl S y)

theorem pairPr_congr {n : ℕ} {S : Finset ℤ} {x x' y y' : ℤ → Bool} (hx : ∀ i ∈ S, x i = x' i) (hy : ∀ i ∈ S, y i = y' i) :
    pairPr u R n S x y = pairPr u R n S x' y' := by rw [pairPr, pairPr, cyl_congr hx, cyl_congr hy]

theorem inner_transfer_cellOne (hu : 0 ≤ u) (R n : ℕ) (S : Finset ℤ) (x y : ℤ → Bool) :
    ⟪cellOne u R S x, transfer u R n (cellOne u R S y)⟫_ℂ = (pairPr u R n S x y : ℂ) := by
  rw [inner_transfer, inner_readRow_cellOne_cellOne hu]
  rfl

/-- The function with the values `v` on the cells of the three parts. -/
noncomputable def tripVec (u : ℝ) (R : ℕ) (X F Z : Finset ℤ) (v : Trip X F Z → ℂ) : RowSpace u R :=
  ∑ ω, v ω • cellOne u R (X ∪ F ∪ Z) (glue X F Z ω)

theorem inner_tripVec (hu : 0 ≤ u) (R : ℕ) (v : Trip X F Z → ℂ) (f : RowSpace u R) :
    ⟪tripVec u R X F Z v, f⟫_ℂ =
      ∑ ω, (cellPr u R (X ∪ F ∪ Z) (glue X F Z ω) : ℂ) * (conj (v ω) * cellVal u R (X ∪ F ∪ Z) (glue X F Z ω) f) := by
  rw [tripVec, sum_inner]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [inner_smul_left, ← cellPr_mul_cellVal hu]
  ring

theorem inner_transfer_tripVec (hu : 0 ≤ u) (R n : ℕ) (v : Trip X F Z → ℂ) :
    ⟪tripVec u R X F Z v, transfer u R n (tripVec u R X F Z v)⟫_ℂ =
      ∑ ω, ∑ ω', conj (v ω) * v ω' * (pairPr u R n (X ∪ F ∪ Z) (glue X F Z ω) (glue X F Z ω') : ℂ) := by
  rw [tripVec, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_transfer_cellOne hu]
  ring

end Row

end IsingParticleCounting
