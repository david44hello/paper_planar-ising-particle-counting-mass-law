-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.RowSemigroup
public import IsingParticleCounting.Proofs.TraceTools

@[expose] public section

/-!
# Low energies of the rows

The projection on the energies in `(0, a]`, the inverse of the semigroup on its range, its invariance under translations, and the
Hilbert--Schmidt norms that follow from the bound of the kernel.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The orthonormal basis of the functions of the spins on `I`. -/
noncomputable def cells (u : ℝ) (R : ℕ) (I : Finset ℤ) (η : I → Bool) : RowSpace u R := cellVec u R I (extendOff I η)

theorem isFrame_cells (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) : IsFrame (rowExp u R (I : Set ℤ)) (cells u R I) :=
  ⟨orthonormal_cellVec hu R I, rowExp_eq_sum hu R I⟩

theorem hsSq_eq (A : RowSpace u R →L[ℂ] RowSpace u R) (I : Finset ℤ) : hsSq u R A I = fhs (cells u R I) A := rfl

/-! ### The projection on the low energies -/

theorem exp_level_pos (a : ℝ) (R : ℕ) : 0 < Real.exp (-(a / R)) := Real.exp_pos _

theorem mem_lowSpace {a : ℝ} {v : RowSpace u R} :
    v ∈ lowSpace u R a ↔ ⟪rowVac u R, v⟫_ℂ = 0 ∧ v ∈ specAbove (transfer u R 1) (Real.exp (-(a / R))) := by
  unfold lowSpace
  rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem specAbove_anti {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) {b c : ℝ}
    (h : b ≤ c) : specAbove T c ≤ specAbove T b := fun _ hv =>
  mem_specAbove.2 fun g hg h0 => mem_specAbove.1 hv g hg fun x hx => h0 x (h.trans hx)

theorem lowSpace_mono {a b : ℝ} (h : a ≤ b) : lowSpace u R a ≤ lowSpace u R b := fun _ hv => by
  rw [mem_lowSpace] at hv ⊢
  exact ⟨hv.1, specAbove_anti _ (Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right h (Nat.cast_nonneg R)))) hv.2⟩

theorem lowProj_mem (a : ℝ) (f : RowSpace u R) : lowProj u R a f ∈ lowSpace u R a := Submodule.starProjection_apply_mem _ f

theorem lowProj_of_mem {a : ℝ} {f : RowSpace u R} (hf : f ∈ lowSpace u R a) : lowProj u R a f = f :=
  Submodule.starProjection_eq_self_iff.2 hf

theorem lowProj_symm (a : ℝ) (f g : RowSpace u R) : ⟪lowProj u R a f, g⟫_ℂ = ⟪f, lowProj u R a g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right _ f g

theorem norm_lowProj_le (a : ℝ) (f : RowSpace u R) : ‖lowProj u R a f‖ ≤ ‖f‖ := Submodule.norm_starProjection_apply_le _ f

theorem lowProj_lowProj {a b : ℝ} (h : a ≤ b) (f : RowSpace u R) : lowProj u R b (lowProj u R a f) = lowProj u R a f :=
  lowProj_of_mem (lowSpace_mono h (lowProj_mem a f))

theorem transfer_mem_lowSpace (hu : 0 ≤ u) {a : ℝ} {n : ℕ} {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    transfer u R n f ∈ lowSpace u R a := by
  rw [mem_lowSpace] at hf ⊢
  refine ⟨by rw [← inner_transfer_symm hu, transfer_rowVac hu, hf.1], ?_⟩
  refine specAbove_invariant ?_ hf.2
  rw [transfer_eq_pow hu R n]
  exact (Commute.refl _).pow_right n

theorem lowProj_transfer (hu : 0 ≤ u) (R : ℕ) (a : ℝ) (n : ℕ) (f : RowSpace u R) :
    lowProj u R a (transfer u R n f) = transfer u R n (lowProj u R a f) :=
  starProjection_commute (transfer_isSelfAdjoint hu R n) (fun _ hv => transfer_mem_lowSpace hu hv) f

/-- The inverse of `transfer n` on the energies in `(0, a]`, continued to a bounded operator. -/
noncomputable def liftOp (u : ℝ) (R : ℕ) (a : ℝ) (n : ℕ) : RowSpace u R →L[ℂ] RowSpace u R :=
  funOf (fun x => (max x (Real.exp (-(a / R))) ^ n)⁻¹) (transfer u R 1)

theorem norm_liftOp_le (hu : 0 ≤ u) (R : ℕ) (a : ℝ) (n : ℕ) : ‖liftOp u R a n‖ ≤ Real.exp (a * (n / R)) := by
  have hpos : ∀ x : ℝ, 0 < max x (Real.exp (-(a / R))) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
  refine norm_funOf_le (transfer_isSelfAdjoint hu R 1) (Real.exp_pos _).le (fun x => ?_) v
  rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg (hpos x).le n))]
  have h1 : Real.exp (a * (n / R)) = (Real.exp (-(a / R)) ^ n)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [h1]
  exact inv_anti₀ (pow_pos (Real.exp_pos _) n) (pow_le_pow_left₀ (Real.exp_pos _).le (le_max_right _ _) n)

theorem liftOp_transfer (hu : 0 ≤ u) (R : ℕ) {a : ℝ} (n : ℕ) {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    liftOp u R a n (transfer u R n f) = f := by
  have hT := transfer_isSelfAdjoint hu R 1
  have hpos : ∀ x : ℝ, 0 < max x (Real.exp (-(a / R))) := fun x => lt_max_of_lt_right (Real.exp_pos _)
  have hcont : Continuous fun x : ℝ => (max x (Real.exp (-(a / R))) ^ n)⁻¹ :=
    ((continuous_id.max continuous_const).pow n).inv₀ fun x => (pow_pos (hpos x) n).ne'
  rw [transfer_eq_pow hu R n, ← funOf_pow hT, liftOp, ← funOf_mul hT hcont (continuous_pow n)]
  refine (funOf_congr_of_mem (mem_lowSpace.1 hf).2 (f := fun x => (max x (Real.exp (-(a / R))) ^ n)⁻¹ * x ^ n) (g := fun _ => 1)
    (hcont.mul (continuous_pow n)) continuous_const fun x hx => ?_).trans (funOf_one hT f)
  simp only [max_eq_left hx]
  exact inv_mul_cancel₀ (pow_pos ((Real.exp_pos _).trans_le hx) n).ne'

/-- `P = Q P e^{-tH}` with the bounded operator `Q = liftOp`. -/
theorem lowProj_eq_lift (hu : 0 ≤ u) (R : ℕ) (a : ℝ) (n : ℕ) :
    lowProj u R a = (liftOp u R a n ∘L lowProj u R a) ∘L transfer u R n := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lowProj_transfer hu, liftOp_transfer hu R n (lowProj_mem a f)]

/-- A vector of low energy at an earlier time. -/
theorem exists_lift (hu : 0 ≤ u) (R : ℕ) {a : ℝ} (n : ℕ) {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    ∃ g ∈ lowSpace u R a, transfer u R n g = f ∧ ‖g‖ ≤ Real.exp (a * (n / R)) * ‖f‖ := by
  refine ⟨liftOp u R a n f, ?_, ?_, ((liftOp u R a n).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_liftOp_le hu R a n) (norm_nonneg f))⟩
  · have hcomm : Commute (transfer u R 1) (liftOp u R a n) := commute_funOf _ _
    have hrow : transfer u R n (liftOp u R a n f) = f := by
      have h1 : Commute (transfer u R n) (liftOp u R a n) := by
        rw [transfer_eq_pow hu R n]; exact hcomm.pow_left n
      have h2 := congrArg (fun A : RowSpace u R →L[ℂ] RowSpace u R => A f) h1.eq
      exact h2.trans (liftOp_transfer hu R n hf)
    refine mem_lowSpace.2 ⟨?_, specAbove_invariant hcomm (mem_lowSpace.1 hf).2⟩
    rw [← transfer_rowVac hu R n, inner_transfer_symm hu, hrow, (mem_lowSpace.1 hf).1]
  · have hcomm : Commute (transfer u R 1) (liftOp u R a n) := commute_funOf _ _
    have h1 : Commute (transfer u R n) (liftOp u R a n) := by
      rw [transfer_eq_pow hu R n]; exact hcomm.pow_left n
    have h2 := congrArg (fun A : RowSpace u R →L[ℂ] RowSpace u R => A f) h1.eq
    exact h2.trans (liftOp_transfer hu R n hf)

/-! ### Hilbert--Schmidt norms -/

theorem sum_rowLaw_cells (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) : ∑ η : I → Bool, (rowLaw u R).real (cyl I (extendOff I η)) = 1 := by
  have := isProbabilityMeasure_law hu R
  have h1 := sum_setIntegral_cells hu R I (integrable_const (μ := law u R) (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun η _ => by rw [setIntegral_const, smul_eq_mul, mul_one, rowLaw_cyl_eq hu R I]; rfl

theorem integral_norm_cellVec (hu : 0 ≤ u) (R : ℕ) (I : Finset ℤ) (ξ : ℤ → Bool) :
    ∫ z, ‖cellVec u R I ξ z‖ ∂(rowLaw u R) = Real.sqrt ((rowLaw u R).real (cyl I ξ)) := by
  have := isProbabilityMeasure_rowLaw hu R
  have h1 : ∫ z, ‖cellVec u R I ξ z‖ ∂(rowLaw u R) = ∫ z, (cyl I ξ).indicator (fun _ => cellNorm u R I ξ) z ∂(rowLaw u R) := by
    refine integral_congr_ae ?_
    rw [cellVec_eq hu]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_cyl I ξ) (hμs := measure_ne_top (rowLaw u R) (cyl I ξ))
      (c := ((cellNorm u R I ξ : ℝ) : ℂ))] with z hz
    rw [hz]
    by_cases h : z ∈ cyl I ξ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Complex.norm_real, Real.norm_of_nonneg (cellNorm_pos hu R I ξ).le]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, norm_zero]
  rw [h1, integral_indicator_const _ (measurableSet_cyl I ξ), smul_eq_mul, cellNorm]
  have h2 := Real.sqrt_pos.2 (rowLaw_cyl_pos hu R I ξ)
  have h3 := Real.mul_self_sqrt (rowLaw_cyl_pos hu R I ξ).le
  field_simp
  nlinarith

/-- The semigroup after a sufficiently long time, on the functions of an interval, has a Hilbert--Schmidt norm of at most `2`. -/
theorem hsSq_transfer_le {C : ℝ} (hu : 0 ≤ u) (hK : KernelBound C u R) {i j : ℤ} (hij : i ≤ j) {n : ℕ}
    (hn : C * aU u ((j - i : ℤ) / R) ≤ (n : ℝ) / R) : fhs (cells u R (Finset.Ico i j)) (transfer u R n) ≤ 4 := by
  have := isProbabilityMeasure_rowLaw hu R
  obtain ⟨k, hkm, hk, hker⟩ := hK i j n hij hn
  have hone : ∀ η : Finset.Ico i j → Bool, ‖transfer u R n (cells u R (Finset.Ico i j) η)‖ ^ 2 ≤
      4 * (rowLaw u R).real (cyl (Finset.Ico i j) (extendOff (Finset.Ico i j) η)) := by
    intro η
    set e := cells u R (Finset.Ico i j) η with he
    have hint : Integrable (fun z => e z) (rowLaw u R) := (Lp.memLp e).integrable one_le_two
    have hae : ∀ᵐ x ∂(rowLaw u R), ‖transfer u R n e x‖ ≤ 2 * Real.sqrt ((rowLaw u R).real (cyl (Finset.Ico i j) (extendOff (Finset.Ico i j) η))) := by
      have h1 := hker e
      rw [show rowExp u R (Finset.Ico i j : Set ℤ) e = e from (isFrame_cells hu R (Finset.Ico i j)).fix η] at h1
      filter_upwards [h1] with x hx
      rw [hx, ← integral_norm_cellVec hu, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hint.norm.const_mul 2) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk (x, z)).1]
      exact mul_le_mul_of_nonneg_right (hk (x, z)).2 (norm_nonneg _)
    have h2 := Lp.norm_le_of_ae_bound (p := 2) (by positivity) hae
    simp only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one, Real.one_rpow, one_mul] at h2
    calc ‖transfer u R n e‖ ^ 2 ≤ (2 * Real.sqrt ((rowLaw u R).real (cyl (Finset.Ico i j) (extendOff (Finset.Ico i j) η)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; norm_num
  calc fhs (cells u R (Finset.Ico i j)) (transfer u R n)
      ≤ ∑ η : Finset.Ico i j → Bool, 4 * (rowLaw u R).real (cyl (Finset.Ico i j) (extendOff (Finset.Ico i j) η)) :=
        Finset.sum_le_sum fun η _ => hone η
    _ = 4 := by rw [← Finset.mul_sum, sum_rowLaw_cells hu, mul_one]

/-- The Hilbert--Schmidt norm of the projection on the low energies on an interval. -/
theorem hsSq_lowProj_le {C : ℝ} (hu : 0 ≤ u) (hK : KernelBound C u R) {i j : ℤ} (hij : i ≤ j) {n : ℕ}
    (hn : C * aU u ((j - i : ℤ) / R) ≤ (n : ℝ) / R) (a : ℝ) :
    fhs (cells u R (Finset.Ico i j)) (lowProj u R a) ≤ 4 * Real.exp (a * (n / R)) ^ 2 := by
  have h1 : ‖liftOp u R a n ∘L lowProj u R a‖ ≤ Real.exp (a * (n / R)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
    exact ((liftOp u R a n).le_opNorm _).trans (mul_le_mul (norm_liftOp_le hu R a n) (norm_lowProj_le a v) (norm_nonneg _) (Real.exp_pos _).le)
  conv_lhs => rw [lowProj_eq_lift hu R a n]
  refine (fhs_comp_le _ _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul (hsSq_transfer_le hu hK hij hn) (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _) (by norm_num)

/-! ### Translations -/

/-- The translation of a row by `k` sites. -/
def shiftRow (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + k)

theorem measurePreserving_shiftRow (hu : 0 ≤ u) (R : ℕ) (k : ℤ) : MeasurePreserving (shiftRow k) (rowLaw u R) (rowLaw u R) := by
  have hm : Measurable (shiftRow k) := measurable_pi_iff.2 fun i => measurable_pi_apply (i + k)
  refine ⟨hm, ?_⟩
  have h1 := (measurePreserving_rowAt hu R 0).comp (law_symm hu R (spaceShift k) (adj_spaceShift k))
  have h2 : rowAt 0 ∘ (fun (σ : Config) x => σ (spaceShift k x)) = shiftRow k ∘ rowAt 0 := by
    funext σ i
    simp [rowAt, spaceShift, shiftRow]
  rw [h2] at h1
  rw [rowLaw, Measure.map_map hm (measurable_rowAt 0)]
  exact h1.map_eq

/-- The unitary operator of the translation by `k` sites. -/
noncomputable def shiftOp (hu : 0 ≤ u) (R : ℕ) (k : ℤ) : RowSpace u R →ₗᵢ[ℂ] RowSpace u R :=
  Lp.compMeasurePreservingₗᵢ ℂ (shiftRow k) (measurePreserving_shiftRow hu R k)

theorem coeFn_shiftOp (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (f : RowSpace u R) : shiftOp hu R k f =ᵐ[rowLaw u R] fun x => f (shiftRow k x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_shiftRow hu R k)

theorem shiftOp_shiftOp_neg (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (f : RowSpace u R) : shiftOp hu R k (shiftOp hu R (-k) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftOp hu R k (shiftOp hu R (-k) f),
    (measurePreserving_shiftRow hu R k).quasiMeasurePreserving.ae (coeFn_shiftOp hu R (-k) f)] with x h1 h2
  rw [h1, h2]
  congr 1
  funext i
  simp [shiftRow]

theorem inner_transfer_shiftOp (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (n : ℕ) (f g : RowSpace u R) :
    ⟪shiftOp hu R k f, transfer u R n (shiftOp hu R k g)⟫_ℂ = ⟪f, transfer u R n g⟫_ℂ := by
  have hs := law_symm hu R (spaceShift k) (adj_spaceShift k)
  have hread : ∀ (m : ℤ) (f : RowSpace u R), readRow u R m (shiftOp hu R k f) = Lp.compMeasurePreserving _ hs (readRow u R m f) := by
    intro m f
    refine Lp.ext ?_
    filter_upwards [coeFn_readRow hu R m (shiftOp hu R k f),
      (measurePreserving_rowAt hu R m).quasiMeasurePreserving.ae (coeFn_shiftOp hu R k f),
      Lp.coeFn_compMeasurePreserving (readRow u R m f) hs, hs.quasiMeasurePreserving.ae (coeFn_readRow hu R m f)] with σ h1 h2 h3 h4
    rw [h1, h2, h3, Function.comp_apply, h4]
    congr 1
  rw [inner_transfer, inner_transfer, hread, hread]
  exact LinearIsometry.inner_map_map (𝕜 := ℂ) (E := Lp ℂ 2 (law u R)) (E' := Lp ℂ 2 (law u R))
    (Lp.compMeasurePreservingₗᵢ ℂ _ hs) _ _

theorem transfer_shiftOp (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (n : ℕ) (f : RowSpace u R) :
    transfer u R n (shiftOp hu R k f) = shiftOp hu R k (transfer u R n f) := by
  refine ext_inner_left ℂ fun g => ?_
  rw [← shiftOp_shiftOp_neg hu R k g, inner_transfer_shiftOp, LinearIsometry.inner_map_map]

theorem shiftOp_rowVac (hu : 0 ≤ u) (R : ℕ) (k : ℤ) : shiftOp hu R k (rowVac u R) = rowVac u R := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftOp hu R k (rowVac u R), (measurePreserving_shiftRow hu R k).quasiMeasurePreserving.ae (coeFn_rowVac hu R),
    coeFn_rowVac hu R] with x h1 h2 h3
  rw [h1, h2, h3]

theorem shiftOp_mem_lowSpace (hu : 0 ≤ u) (R : ℕ) (k : ℤ) {a : ℝ} {f : RowSpace u R} (hf : f ∈ lowSpace u R a) :
    shiftOp hu R k f ∈ lowSpace u R a := by
  rw [mem_lowSpace] at hf ⊢
  refine ⟨by rw [← shiftOp_rowVac hu R k, LinearIsometry.inner_map_map, hf.1], ?_⟩
  refine specAbove_invariant (B := (shiftOp hu R k).toContinuousLinearMap) ?_ hf.2
  exact ContinuousLinearMap.ext fun f => transfer_shiftOp hu R k 1 f

theorem lowProj_shiftOp (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (a : ℝ) (f : RowSpace u R) :
    lowProj u R a (shiftOp hu R k f) = shiftOp hu R k (lowProj u R a f) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (shiftOp_mem_lowSpace hu R k (lowProj_mem a f)) fun w hw => ?_
  rw [← map_sub, ← shiftOp_shiftOp_neg hu R k w, LinearIsometry.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero f _ (shiftOp_mem_lowSpace hu R (-k) hw)

end IsingParticleCounting
