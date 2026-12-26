-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.EndsCells

@[expose] public section

/-!
# The joint law of an interval in two rows

Two copies of an interval in rows at a large distance are independent up to a relative error that decays with the rate of the gap. Sums over
the pairs of assignments are means of functions of the two rows, and exceptional events of the two rows are rare also for the squares of the
functions of low energy.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {u : ℝ} {R : ℕ}

/-! ### The decay of the correlations of two rows -/

theorem inner_rowVac_transfer (hu : 0 ≤ u) (R n : ℕ) (f : RowSpace u R) : ⟪rowVac u R, transfer u R n f⟫_ℂ = ⟪rowVac u R, f⟫_ℂ := by
  rw [← inner_transfer_symm hu, transfer_rowVac hu]

theorem norm_transfer_le_gap (hu : 0 ≤ u) (hgap : RowGap u R) (n : ℕ) {f : RowSpace u R} (hf : ⟪rowVac u R, f⟫_ℂ = 0) :
    ‖transfer u R n f‖ ≤ Real.exp (-(7 * (n / R))) * ‖f‖ := by
  induction n with
  | zero => simp [transfer_zero hu]
  | succ n ih =>
    rw [add_comm n 1, transfer_add hu, ContinuousLinearMap.comp_apply]
    refine (hgap _ (by rw [inner_rowVac_transfer hu, hf])).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- The part of the density at a cell that is orthogonal to the constants. -/
theorem norm_transfer_cellOne_sub_le (hu : 0 ≤ u) (R n : ℕ) (S : Finset ℤ) (hP : PairBound u R n S) (x : ℤ → Bool) :
    ‖transfer u R n (cellOne u R S x) - (cellPr u R S x : ℂ) • rowVac u R‖ ≤ cellPr u R S x := by
  have := isProbabilityMeasure_rowLaw hu R
  obtain ⟨k, _, hk, hker⟩ := exists_cellKernel hu R n S hP x
  have hp := cellPr_pos hu R S x
  have h1 : ∀ᵐ z ∂(rowLaw u R), ‖(transfer u R n (cellOne u R S x) - (cellPr u R S x : ℂ) • rowVac u R : RowSpace u R) z‖ ≤ cellPr u R S x := by
    filter_upwards [hker, Lp.coeFn_sub (transfer u R n (cellOne u R S x)) ((cellPr u R S x : ℂ) • rowVac u R),
      Lp.coeFn_smul (cellPr u R S x : ℂ) (rowVac u R), coeFn_rowVac hu R] with z h1 h2 h3 h4
    rw [h2, Pi.sub_apply, h1, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [(hk z).1, (hk z).2]
  have h2 := Lp.norm_le_of_ae_bound (p := 2) hp.le h1
  simp only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one, Real.one_rpow, one_mul] at h2
  exact h2

theorem inner_rowVac_cellOne (hu : 0 ≤ u) (R : ℕ) (S : Finset ℤ) (x : ℤ → Bool) : ⟪rowVac u R, cellOne u R S x⟫_ℂ = (cellPr u R S x : ℂ) := by
  have := isProbabilityMeasure_rowLaw hu R
  rw [← inner_conj_symm, inner_cellOne hu, integral_congr_ae (ae_restrict_of_ae (coeFn_rowVac hu R)), setIntegral_const, Complex.real_smul,
    mul_one, Complex.conj_ofReal]
  rfl

/-- Two copies of `S` in rows at the distance `2 a + b` are independent up to the relative error `e^{-7 b / R}`. -/
theorem abs_pairPr_sub_le (hu : 0 ≤ u) (hgap : RowGap u R) {S : Finset ℤ} {a : ℕ} (hP : PairBound u R a S) (b : ℕ) (x y : ℤ → Bool) :
    |pairPr u R (2 * a + b) S x y - cellPr u R S x * cellPr u R S y| ≤
      Real.exp (-(7 * (b / R))) * (cellPr u R S x * cellPr u R S y) := by
  set q : (ℤ → Bool) → RowSpace u R := fun x => transfer u R a (cellOne u R S x) - (cellPr u R S x : ℂ) • rowVac u R with hq
  have hvv : ⟪rowVac u R, rowVac u R⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_rowVac hu]; simp
  have hq0 : ∀ x, ⟪rowVac u R, q x⟫_ℂ = 0 := fun x => by
    rw [hq]
    simp only
    rw [inner_sub_right, inner_rowVac_transfer hu, inner_rowVac_cellOne hu, inner_smul_right, hvv, mul_one, sub_self]
  have hdec : ∀ x, transfer u R a (cellOne u R S x) = (cellPr u R S x : ℂ) • rowVac u R + q x := fun x => by simp [hq]
  have h1 : (pairPr u R (2 * a + b) S x y : ℂ) = (cellPr u R S x : ℂ) * (cellPr u R S y : ℂ) + ⟪q x, transfer u R b (q y)⟫_ℂ := by
    rw [← inner_transfer_cellOne hu, show 2 * a + b = a + (b + a) by ring, transfer_add hu, transfer_add hu, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← inner_transfer_symm hu, hdec, hdec, map_add, map_smul, transfer_rowVac hu]
    have h2 : ⟪q x, rowVac u R⟫_ℂ = 0 := by rw [← inner_conj_symm, hq0, map_zero]
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hvv, h2,
      inner_rowVac_transfer hu, hq0, Complex.conj_ofReal]
    ring
  have h2 : ((pairPr u R (2 * a + b) S x y - cellPr u R S x * cellPr u R S y : ℝ) : ℂ) = ⟪q x, transfer u R b (q y)⟫_ℂ := by
    push_cast
    rw [h1]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h2]
  refine (norm_inner_le_norm _ _).trans ?_
  have h3 := norm_transfer_cellOne_sub_le hu R a S hP x
  have h4 := (norm_transfer_le_gap hu hgap b (hq0 y)).trans
    (mul_le_mul_of_nonneg_left (norm_transfer_cellOne_sub_le hu R a S hP y) (Real.exp_pos _).le)
  refine (mul_le_mul h3 h4 (norm_nonneg _) (cellPr_pos hu R S x).le).trans (le_of_eq ?_)
  ring

/-! ### Factorization of probabilities given the pins -/

theorem abs_pr_mul_sub_le {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) (N : Finset S) (σ : S → Bool) {U V : Finset S}
    (hUV : Disjoint U V) :
    |pr μ (N ∪ V ∪ U) σ * pr μ N σ - pr μ (N ∪ U) σ * pr μ (N ∪ V) σ| ≤
      (Real.exp (Gam μ N σ U V) - 1) * (pr μ (N ∪ U) σ * pr μ (N ∪ V) σ) := by
  have h1 := abs_cpr_sub_le h N σ hUV σ
  rw [cpr, cpr, Finset.piecewise_same, Finset.piecewise_same] at h1
  have h2 := h.pos N σ
  have h3 := h.pos (N ∪ V) σ
  have h4 : pr μ (N ∪ V ∪ U) σ * pr μ N σ - pr μ (N ∪ U) σ * pr μ (N ∪ V) σ =
      (pr μ (N ∪ V ∪ U) σ / pr μ (N ∪ V) σ - pr μ (N ∪ U) σ / pr μ N σ) * (pr μ N σ * pr μ (N ∪ V) σ) := by
    field_simp
  rw [h4, abs_mul, abs_of_pos (mul_pos h2 h3)]
  refine (mul_le_mul_of_nonneg_right h1 (mul_pos h2 h3).le).trans (le_of_eq ?_)
  field_simp

theorem pr_rowSites (hu : 0 ≤ u) (R : ℕ) (t : ℤ) (S : Finset ℤ) (σ : Config) : pr (law u R) (rowSites t S) σ = cellPr u R S (rowAt t σ) := by
  rw [pr, cyl_rowSites, ← cellPr_eq hu]

theorem cyl_union_site (S T : Finset Site) (σ : Config) : cyl (S ∪ T) σ = cyl S σ ∩ cyl T σ := by
  ext τ
  simp only [mem_cyl, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩, fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem pr_rowSites_two (R n : ℕ) (S : Finset ℤ) (σ : Config) :
    pr (law u R) (rowSites 0 S ∪ rowSites n S) σ = pairPr u R n S (rowAt 0 σ) (rowAt n σ) := by
  rw [pr, cyl_union_site, cyl_rowSites, cyl_rowSites]
  rfl

theorem rowSites_union (t : ℤ) (S T : Finset ℤ) : rowSites t (S ∪ T) = rowSites t S ∪ rowSites t T := by
  ext x
  simp only [mem_rowSites, Finset.mem_union]
  tauto

/-! ### Configurations with two given rows -/

/-- The configuration with the row `x` at time zero and the row `y` at all other times. -/
def twoRows (x y : ℤ → Bool) : Config := fun s => if s.2 = 0 then x s.1 else y s.1

theorem rowAt_zero_twoRows (x y : ℤ → Bool) : rowAt 0 (twoRows x y) = x := by
  funext i
  simp [rowAt, twoRows]

theorem rowAt_twoRows {n : ℤ} (hn : n ≠ 0) (x y : ℤ → Bool) : rowAt n (twoRows x y) = y := by
  funext i
  simp [rowAt, twoRows, hn]

/-- The sites of `S` in the rows at the times `0` and `n`. -/
def pairSites (n : ℕ) (S : Finset ℤ) : Finset Site := rowSites 0 S ∪ rowSites n S

theorem twoRows_congr {n : ℕ} {S : Finset ℤ} {σ : Config} {x y : ℤ → Bool} (hn : n ≠ 0) (hx : ∀ i ∈ S, σ (i, 0) = x i)
    (hy : ∀ i ∈ S, σ (i, n) = y i) : ∀ s ∈ pairSites n S, σ s = twoRows x y s := by
  rintro ⟨i, t⟩ hs
  rcases Finset.mem_union.1 hs with h | h
  · obtain ⟨h1, h2⟩ := mem_rowSites.1 h
    simp only at h1 h2
    subst h2
    simpa [twoRows] using hx i h1
  · obtain ⟨h1, h2⟩ := mem_rowSites.1 h
    simp only at h1 h2
    subst h2
    simpa [twoRows, hn] using hy i h1

/-- The mean of a function of two copies of `S` is a sum over the pairs of assignments. -/
theorem integral_eq_sum_pairs (hu : 0 ≤ u) (R : ℕ) {n : ℕ} (hn : n ≠ 0) (S : Finset ℤ) {Φ : Config → ℝ}
    (hΦ : DependsOn Φ (pairSites n S : Set Site)) :
    ∫ σ, Φ σ ∂(law u R) = ∑ η : S → Bool, ∑ η' : S → Bool, pairPr u R n S (extendOff S η) (extendOff S η') *
      Φ (twoRows (extendOff S η) (extendOff S η')) := by
  classical
  have := isProbabilityMeasure_law hu R
  let E : (S → Bool) → (S → Bool) → Set Config := fun η η' => rowAt 0 ⁻¹' cyl S (extendOff S η) ∩ rowAt n ⁻¹' cyl S (extendOff S η')
  have hE : ∀ η η', MeasurableSet (E η η') := fun η η' =>
    (measurable_rowAt 0 (measurableSet_cyl _ _)).inter (measurable_rowAt n (measurableSet_cyl _ _))
  have hpt : ∀ σ, Φ σ = ∑ η : S → Bool, ∑ η' : S → Bool, (E η η').indicator (fun _ => Φ (twoRows (extendOff S η) (extendOff S η'))) σ := by
    intro σ
    rw [Finset.sum_eq_single fun i : S => σ (i, 0), Finset.sum_eq_single fun i : S => σ (i, n)]
    · have h0 : σ ∈ E (fun i : S => σ (i, 0)) fun i : S => σ (i, n) := ⟨mem_cyl_extendOff.2 rfl, mem_cyl_extendOff.2 rfl⟩
      rw [Set.indicator_of_mem h0]
      refine hΦ (twoRows_congr hn (fun i hi => ?_) fun i hi => ?_)
      · exact (extendOff_of_mem (fun i : S => σ (i, 0)) hi).symm
      · exact (extendOff_of_mem (fun i : S => σ (i, n)) hi).symm
    · intro η' _ hη'
      exact Set.indicator_of_notMem (fun h : σ ∈ E (fun i : S => σ (i, 0)) η' => hη' (mem_cyl_extendOff.1 h.2).symm) _
    · simp
    · intro η _ hη
      exact Finset.sum_eq_zero fun η' _ => Set.indicator_of_notMem (fun h : σ ∈ E η η' => hη (mem_cyl_extendOff.1 h.1).symm) _
    · simp
  have hint : ∀ η η', Integrable ((E η η').indicator fun _ => Φ (twoRows (extendOff S η) (extendOff S η'))) (law u R) := fun η η' =>
    (integrable_const _).indicator (hE η η')
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun η _ => integrable_finsetSum _ fun η' _ => hint η η']
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [integral_finsetSum _ fun η' _ => hint η η']
  refine Finset.sum_congr rfl fun η' _ => ?_
  rw [integral_indicator_const _ (hE η η'), smul_eq_mul]
  rfl

/-! ### Exceptional events and functions of low energy -/

/-- The bound for squares of conditional means of functions at another time. -/
def RareFor (u : ℝ) (R : ℕ) (B : Set Config) (N : Finset Site) (s γ : ℝ) : Prop :=
  ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → FarApart R s (A₀ : Set Site) N →
    ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex (law u R) A₂ σ w ^ 2 ∂(law u R) ≤ γ * ∫ σ, w σ ^ 2 ∂(law u R)

/-- The times `t` of the conditioning and `t'` of the function: `t'` is before the two rows or after them. -/
def OuterTimes (n m : ℕ) (t t' : ℤ) : Prop := (t = 0 ∧ t' = -m) ∨ (t = n ∧ t' = n + m)

theorem OuterTimes.inner_eq (hu : 0 ≤ u) (R : ℕ) {n m : ℕ} {t t' : ℤ} (ht : OuterTimes n m t t') (f g : RowSpace u R) :
    ⟪f, transfer u R m g⟫_ℂ = ⟪readRow u R t f, readRow u R t' g⟫_ℂ := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [transfer_eq_neg hu, ContinuousLinearMap.adjoint_inner_right]
  · have h1 := inner_readRow_shift hu R 0 m n f g
    rw [zero_add, add_comm (m : ℤ)] at h1
    rw [h1, inner_transfer]

theorem OuterTimes.le_dist {n m : ℕ} {t t' s : ℤ} (ht : OuterTimes n m t t') (hs : s = 0 ∨ s = n) : (m : ℤ) ≤ |t' - s| := by
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl
  · simp
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

theorem cellVal_eq_div (hu : 0 ≤ u) (R : ℕ) {n m : ℕ} {t t' : ℤ} (ht : OuterTimes n m t t') (S K : Finset ℤ) (g : RowSpace u R) (σ : Config) :
    cellVal u R S (rowAt t σ) (transfer u R m (rowExp u R K g)) =
      (∫ τ in cyl (rowSites t S) σ, cellVal u R K (rowAt t' τ) g ∂(law u R)) / (pr (law u R) (rowSites t S) σ : ℂ) := by
  rw [cellVal, ht.inner_eq hu, inner_readRow_cellOne hu, pr_rowSites hu, cyl_rowSites]
  congr 1
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(measurePreserving_rowAt hu R t').quasiMeasurePreserving.ae (coeFn_rowExp hu R K g)] with τ hτ
  exact hτ

theorem dependsOn_cellVal (hu : 0 ≤ u) (R : ℕ) (t : ℤ) (S : Finset ℤ) (g : RowSpace u R) (op : ℂ → ℝ) :
    DependsOn (fun σ : Config => op (cellVal u R S (rowAt t σ) g)) (rowSites t S : Set Site) := fun σ τ h => by
  simp only
  rw [cellVal_congr hu R (x := rowAt t σ) (y := rowAt t τ) fun i hi => h (i, t) (Finset.mem_coe.2 (mem_rowSites.2 ⟨hi, rfl⟩))]

theorem integral_rare_local (hu : 0 ≤ u) (R : ℕ) {n m : ℕ} {B : Set Config} {N : Finset Site} {s γ : ℝ} (hB : RareFor u R B N s γ)
    (hBd : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site)) (hγ : 0 ≤ γ)
    (hN : ∀ x ∈ N, x.2 = 0 ∨ x.2 = n) (hs : s ≤ (m : ℝ) / R) {t t' : ℤ} (ht : OuterTimes n m t t') (S K : Finset ℤ) (g : RowSpace u R) :
    ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * ‖cellVal u R S (rowAt t σ) (transfer u R m (rowExp u R K g))‖ ^ 2 ∂(law u R) ≤ γ * ‖g‖ ^ 2 := by
  have := isProbabilityMeasure_law hu R
  let ψ : Config → ℂ := fun σ => cellVal u R K (rowAt t' σ) g
  have hre : DependsOn (fun σ => (ψ σ).re) (rowSites t' K : Set Site) := dependsOn_cellVal hu R t' K g Complex.re
  have him : DependsOn (fun σ => (ψ σ).im) (rowSites t' K : Set Site) := dependsOn_cellVal hu R t' K g Complex.im
  have hfar : FarApart R s (rowSites t' K : Set Site) N := by
    intro x hx y hy
    refine hs.trans (le_trans ?_ (siteDist_ge_time R x y))
    rw [(mem_rowSites.1 (Finset.mem_coe.1 hx)).2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht.le_dist (hN y hy)) (Nat.cast_nonneg R)
  have hψ : Integrable ψ (law u R) := by
    have h1 := (integrable_of_dependsOn (law u R) hre).ofReal (𝕜 := ℂ)
    have h2 := ((integrable_of_dependsOn (law u R) him).ofReal (𝕜 := ℂ)).mul_const Complex.I
    exact (h1.add h2).congr (Eventually.of_forall fun σ => Complex.re_add_im (ψ σ))
  have hval : ∀ σ, ‖cellVal u R S (rowAt t σ) (transfer u R m (rowExp u R K g))‖ ^ 2 =
      cex (law u R) (rowSites t S) σ (fun σ => (ψ σ).re) ^ 2 + cex (law u R) (rowSites t S) σ (fun σ => (ψ σ).im) ^ 2 := by
    intro σ
    have h1 : ∫ τ in cyl (rowSites t S) σ, (ψ τ).re ∂(law u R) = (∫ τ in cyl (rowSites t S) σ, ψ τ ∂(law u R)).re :=
      integral_re (𝕜 := ℂ) hψ.integrableOn
    have h2 : ∫ τ in cyl (rowSites t S) σ, (ψ τ).im ∂(law u R) = (∫ τ in cyl (rowSites t S) σ, ψ τ ∂(law u R)).im :=
      integral_im (𝕜 := ℂ) hψ.integrableOn
    rw [cellVal_eq_div hu R ht, Complex.sq_norm, Complex.normSq_apply, Complex.div_ofReal_re, Complex.div_ofReal_im, cex, cex, h1, h2]
    ring
  have hKn : ∫ σ, (ψ σ).re ^ 2 ∂(law u R) + ∫ σ, (ψ σ).im ^ 2 ∂(law u R) ≤ ‖g‖ ^ 2 := by
    rw [← integral_add (integrable_of_dependsOn _ (dependsOn_op (· ^ 2) hre)) (integrable_of_dependsOn _ (dependsOn_op (· ^ 2) him))]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) (norm_rowExp_le (K : Set ℤ) g) 2)
    rw [norm_sq_eq_integral_law hu R t']
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_rowAt hu R t').quasiMeasurePreserving.ae (coeFn_rowExp hu R K g)] with τ hτ
    have h1 : (rowExp u R K g) (rowAt t' τ) = ψ τ := hτ
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hi : ∀ w : Config → ℝ, Integrable (fun σ => B.indicator (fun _ => (1 : ℝ)) σ * cex (law u R) (rowSites t S) σ w ^ 2) (law u R) := fun w =>
    integrable_of_dependsOn _ (A := N ∪ rowSites t S) (dependsOn_op₂ (fun a b => a * b ^ 2) (dependsOn_mono Finset.subset_union_left hBd)
      (dependsOn_mono Finset.subset_union_right (dependsOn_cex _ _ _)))
  simp only [hval, mul_add]
  rw [integral_add (hi _) (hi _)]
  have h1 := hB (rowSites t S) (rowSites t' K) _ hre hfar
  have h2 := hB (rowSites t S) (rowSites t' K) _ him hfar
  have h3 := mul_le_mul_of_nonneg_left hKn hγ
  rw [mul_add] at h3
  linarith

theorem continuous_cellVal (S : Finset ℤ) (x : ℤ → Bool) : Continuous fun f : RowSpace u R => cellVal u R S x f :=
  (Continuous.inner continuous_const continuous_id).div_const _

/-- An exceptional event is rare for the squares of the conditional means of a vector of low energy. -/
theorem integral_rare_low (hu : 0 ≤ u) (R : ℕ) {n m : ℕ} (hn : n ≠ 0) {B : Set Config} {N : Finset Site} {s γ : ℝ} (hB : RareFor u R B N s γ)
    (hBd : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (N : Set Site)) (hγ : 0 ≤ γ) {S : Finset ℤ} (hNS : N ⊆ pairSites n S)
    (hs : s ≤ (m : ℝ) / R) {t t' : ℤ} (ht : OuterTimes n m t t') {a : ℝ} {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * ‖cellVal u R S (rowAt t σ) f‖ ^ 2 ∂(law u R) ≤
      γ * (Real.exp (a * (m / R)) * ‖f‖) ^ 2 := by
  obtain ⟨g, _, hgf, hg⟩ := exists_lift hu R m hf
  have hN : ∀ x ∈ N, x.2 = 0 ∨ x.2 = n := fun x hx => by
    rcases Finset.mem_union.1 (hNS hx) with h | h
    · exact Or.inl (mem_rowSites.1 h).2
    · exact Or.inr (mem_rowSites.1 h).2
  have htS : rowSites t S ⊆ pairSites n S := by
    rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hdep : ∀ q : RowSpace u R, DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ * ‖cellVal u R S (rowAt t σ) q‖ ^ 2)
      (pairSites n S : Set Site) := fun q =>
    dependsOn_op₂ (fun a b => a * b) (dependsOn_mono hNS hBd) (dependsOn_mono htS (dependsOn_cellVal hu R t S q fun c => ‖c‖ ^ 2))
  have hlim : Tendsto (fun K : Finset ℤ => ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ *
      ‖cellVal u R S (rowAt t σ) (transfer u R m (rowExp u R K g))‖ ^ 2 ∂(law u R)) atTop
      (𝓝 (∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * ‖cellVal u R S (rowAt t σ) f‖ ^ 2 ∂(law u R))) := by
    simp only [integral_eq_sum_pairs hu R hn S (hdep _)]
    refine tendsto_finsetSum _ fun η _ => tendsto_finsetSum _ fun η' _ => ?_
    refine Tendsto.const_mul _ (Tendsto.const_mul _ (Tendsto.pow (Tendsto.norm ?_) 2))
    rw [← hgf]
    exact ((continuous_cellVal S _).tendsto _).comp (((transfer u R m).continuous.tendsto _).comp (tendsto_rowExp hu R g))
  refine le_of_tendsto hlim (Eventually.of_forall fun K => (integral_rare_local hu R hB hBd hγ hN hs ht S K g).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) hγ

end IsingParticleCounting
