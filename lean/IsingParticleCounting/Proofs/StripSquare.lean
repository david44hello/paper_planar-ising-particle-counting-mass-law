-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.StripInterp
public import IsingParticleCounting.Proofs.StripGradient

@[expose] public section

/-!
# The interpolated amplitude of two walls on a square

`pairInterp h N w` is the interpolation of the amplitude `w` with products of hat functions. On the square `[0, (N + 1) h]²` its energy
with a linear potential is at most the energy of `w` on the grid, and its square integral is at least that of `w`, up to small errors.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- The interpolation of an amplitude of two walls. -/
noncomputable def pairInterp (h : ℝ) (N : ℕ) : (Fin (N + 1) → Fin (N + 1) → ℂ) →ₗ[ℂ] (ℝ × ℝ → ℂ) where
  toFun w p := ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ((gridHat h N i p.1 * gridHat h N j p.2 : ℝ) : ℂ) * w i j
  map_add' w v := by
    funext p
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section
variable {h : ℝ} {N : ℕ}

theorem pairInterp_apply (w : Fin (N + 1) → Fin (N + 1) → ℂ) (p : ℝ × ℝ) :
    pairInterp h N w p = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), ((gridHat h N i p.1 * gridHat h N j p.2 : ℝ) : ℂ) * w i j := rfl

theorem pairInterp_antisymm {w : Fin (N + 1) → Fin (N + 1) → ℂ} (hw : ∀ i j, w j i = -w i j) (x y : ℝ) :
    pairInterp h N w (y, x) = -pairInterp h N w (x, y) := by
  rw [pairInterp_apply, pairInterp_apply, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw i j]
  push_cast
  ring

/-- The interpolation has the values of `w` at the nodes. -/
theorem pairInterp_node (hh : 0 < h) (w : Fin (N + 1) → Fin (N + 1) → ℂ) (a b : Fin (N + 1)) :
    pairInterp h N w ((((a : ℕ) : ℝ) + 1 / 2) * h, (((b : ℕ) : ℝ) + 1 / 2) * h) = w a b := by
  rw [pairInterp_apply]
  have ha : (a : ℕ) ≤ N := Nat.lt_succ_iff.mp a.2
  have hb : (b : ℕ) ≤ N := Nat.lt_succ_iff.mp b.2
  simp only [gridHat_node N hh ha, gridHat_node N hh hb]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ b := fun h1 => hj (Fin.ext h1)
    simp [this]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ a := fun h1 => hi (Fin.ext h1)
    simp [this]
  · simp

theorem node_mem (hh : 0 < h) (a : Fin (N + 1)) : (((a : ℕ) : ℝ) + 1 / 2) * h ∈ Icc (0:ℝ) (((N : ℝ) + 1) * h) := by
  have ha : ((a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp a.2
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) hh.le⟩

/-- An interpolation that vanishes on the square is zero. -/
theorem eq_zero_of_pairInterp (hh : 0 < h) {w : Fin (N + 1) → Fin (N + 1) → ℂ}
    (h0 : ∀ p ∈ Icc (0:ℝ) (((N : ℝ) + 1) * h) ×ˢ Icc (0:ℝ) (((N : ℝ) + 1) * h), pairInterp h N w p = 0) : w = 0 := by
  funext a b
  rw [← pairInterp_node hh w a b, h0 _ ⟨node_mem hh a, node_mem hh b⟩]
  rfl

theorem pairInterp_lipschitz (w : Fin (N + 1) → Fin (N + 1) → ℂ) : ∃ K, LipschitzWith K (pairInterp h N w) := by
  have hsum : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → ℝ × ℝ → ℂ), (∀ i ∈ s, ∃ K, LipschitzWith K (f i)) →
      ∃ K, LipschitzWith K fun p => ∑ i ∈ s, f i p := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a s ha ih =>
      intro hf
      obtain ⟨K, hK⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨K', hK'⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine ⟨K + K', ?_⟩
      simp only [Finset.sum_insert ha]
      exact hK.add hK'
  refine hsum Finset.univ (fun i p => ∑ j : Fin (N + 1), ((gridHat h N i p.1 * gridHat h N j p.2 : ℝ) : ℂ) * w i j) fun i _ =>
    hsum Finset.univ (fun j p => ((gridHat h N i p.1 * gridHat h N j p.2 : ℝ) : ℂ) * w i j) fun j _ => ?_
  obtain ⟨K, hK⟩ := gridHat_lipschitz (h := h) N i
  obtain ⟨K', hK'⟩ := gridHat_lipschitz (h := h) N j
  refine ⟨(K + K') * ‖w i j‖₊, LipschitzWith.of_dist_le_mul fun p q => ?_⟩
  rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hK.dist_le_mul p.1 q.1
  have h2 := hK'.dist_le_mul p.2 q.2
  rw [Real.dist_eq] at h1 h2
  have h3 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have h4 : dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h5 : |gridHat h N i p.1 * gridHat h N j p.2 - gridHat h N i q.1 * gridHat h N j q.2| ≤
      |gridHat h N i p.1 - gridHat h N i q.1| + |gridHat h N j p.2 - gridHat h N j q.2| := by
    have h6 : gridHat h N i p.1 * gridHat h N j p.2 - gridHat h N i q.1 * gridHat h N j q.2 =
        (gridHat h N i p.1 - gridHat h N i q.1) * gridHat h N j p.2 + gridHat h N i q.1 * (gridHat h N j p.2 - gridHat h N j q.2) := by
      ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (gridHat_nonneg N j p.2), abs_of_nonneg (gridHat_nonneg N i q.1)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (gridHat_le_one N j p.2))
      (mul_le_of_le_one_left (abs_nonneg _) (gridHat_le_one N i q.1))
  have h7 : |gridHat h N i p.1 * gridHat h N j p.2 - gridHat h N i q.1 * gridHat h N j q.2| ≤ (K + K') * dist p q := by
    have h8 := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
    have h9 := mul_le_mul_of_nonneg_left h4 K'.coe_nonneg
    linarith
  calc _ ≤ (K + K') * dist p q * ‖w i j‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
    _ = _ := by push_cast; ring

/-! ### Pointwise bounds -/

theorem norm_sq_pairInterp_le (w : Fin (N + 1) → Fin (N + 1) → ℂ) (p : ℝ × ℝ) :
    ‖pairInterp h N w p‖ ^ 2 ≤ ∑ x : Fin (N + 1) × Fin (N + 1), gridHat h N x.1 p.1 * gridHat h N x.2 p.2 * ‖w x.1 x.2‖ ^ 2 := by
  have h1 := norm_sq_weighted_le (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))
    (p := fun x => gridHat h N x.1 p.1 * gridHat h N x.2 p.2)
    (fun x _ => mul_nonneg (gridHat_nonneg N _ _) (gridHat_nonneg N _ _))
    (by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, sum_gridHat_fin, mul_one, le_refl]) fun x => w x.1 x.2
  rw [Fintype.sum_prod_type] at h1
  exact h1

theorem norm_sq_pairInterp_ge (w : Fin (N + 1) → Fin (N + 1) → ℂ) (p : ℝ × ℝ) :
    ∑ x : Fin (N + 1) × Fin (N + 1), gridHat h N x.1 p.1 * gridHat h N x.2 p.2 * ‖w x.1 x.2‖ ^ 2 -
      (∑ x : Fin (N + 1) × Fin N, gridHat h N x.2 p.1 * gridHat h N x.1 p.2 * ‖w x.2.succ x.1 - w x.2.castSucc x.1‖ ^ 2 +
        ∑ x : Fin (N + 1) × Fin N, gridHat h N x.1 p.1 * gridHat h N x.2 p.2 * ‖w x.1 x.2.succ - w x.1 x.2.castSucc‖ ^ 2) ≤
      ‖pairInterp h N w p‖ ^ 2 := by
  obtain ⟨x, y⟩ := p
  set c : Fin (N + 1) → ℂ := fun i => ∑ j : Fin (N + 1), (gridHat h N j y : ℂ) * w i j with hc
  have h0 : pairInterp h N w (x, y) = ∑ i : Fin (N + 1), (gridHat h N i x : ℂ) * c i := by
    rw [pairInterp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h1 := norm_sq_interp_ge_fin (h := h) N x c
  have h2 : ∀ i, ∑ j : Fin (N + 1), gridHat h N j y * ‖w i j‖ ^ 2 -
      ∑ k : Fin N, gridHat h N k y * ‖w i k.succ - w i k.castSucc‖ ^ 2 ≤ ‖c i‖ ^ 2 := fun i => norm_sq_interp_ge_fin N y (w i)
  have h3 : ∀ k : Fin N, ‖c k.succ - c k.castSucc‖ ^ 2 ≤ ∑ j : Fin (N + 1), gridHat h N j y * ‖w k.succ j - w k.castSucc j‖ ^ 2 := by
    intro k
    have h4 : c k.succ - c k.castSucc = ∑ j : Fin (N + 1), (gridHat h N j y : ℂ) * (w k.succ j - w k.castSucc j) := by
      rw [hc, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4]
    exact norm_sq_weighted_le Finset.univ (p := fun j : Fin (N + 1) => gridHat h N j y) (fun j _ => gridHat_nonneg N _ _)
      (sum_gridHat_fin N y).le fun j => w k.succ j - w k.castSucc j
  have h5 : ∑ i : Fin (N + 1), gridHat h N i x * (∑ j : Fin (N + 1), gridHat h N j y * ‖w i j‖ ^ 2 -
      ∑ k : Fin N, gridHat h N k y * ‖w i k.succ - w i k.castSucc‖ ^ 2) ≤ ∑ i : Fin (N + 1), gridHat h N i x * ‖c i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h2 i) (gridHat_nonneg N _ _)
  have h6 : ∑ k : Fin N, gridHat h N k x * ‖c k.succ - c k.castSucc‖ ^ 2 ≤
      ∑ k : Fin N, gridHat h N k x * ∑ j : Fin (N + 1), gridHat h N j y * ‖w k.succ j - w k.castSucc j‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h3 k) (gridHat_nonneg N _ _)
  rw [h0]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum] at h5 h6
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun (j : Fin (N + 1)) (k : Fin N) => gridHat h N k x * gridHat h N j y * ‖w k.succ j - w k.castSucc j‖ ^ 2)]
  simp only [mul_assoc]
  linarith

/-- The partial derivatives off the grid. -/
theorem fderiv_pairInterp (hh : 0 < h) (w : Fin (N + 1) → Fin (N + 1) → ℂ) {p : ℝ × ℝ}
    (hx : ∀ m : ℕ, p.1 ≠ ((m : ℝ) + 1 / 2) * h) (hy : ∀ m : ℕ, p.2 ≠ ((m : ℝ) + 1 / 2) * h) :
    fderiv ℝ (pairInterp h N w) p (1, 0) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (((gridSlope h N i p.1 - gridSlope h N (i + 1) p.1) * gridHat h N j p.2 : ℝ) : ℂ) * w i j ∧
      fderiv ℝ (pairInterp h N w) p (0, 1) = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        ((gridHat h N i p.1 * (gridSlope h N j p.2 - gridSlope h N (j + 1) p.2) : ℝ) : ℂ) * w i j := by
  have hd : DifferentiableAt ℝ (pairInterp h N w) p := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ => ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      ((gridHat h N i p.1 * gridHat h N j p.2 : ℝ) : ℂ) * w i j) p
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => DifferentiableAt.mul_const ?_ _
    have d1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => gridHat h N i p.1) p :=
      (hasDerivAt_gridHat N hh hx i).differentiableAt.comp p differentiableAt_fst
    have d2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => gridHat h N j p.2) p :=
      (hasDerivAt_gridHat N hh hy j).differentiableAt.comp p differentiableAt_snd
    exact Complex.ofRealCLM.differentiableAt.comp p (d1.mul d2)
  constructor
  · have c1 : HasDerivAt (fun t : ℝ => (t, p.2)) ((1, 0) : ℝ × ℝ) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
    have c2 : HasDerivAt (fun t : ℝ => pairInterp h N w (t, p.2)) (fderiv ℝ (pairInterp h N w) p (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 hd.hasFDerivAt c1
    refine c2.unique ?_
    change HasDerivAt (fun t : ℝ => ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      ((gridHat h N i t * gridHat h N j p.2 : ℝ) : ℂ) * w i j) _ p.1
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((hasDerivAt_gridHat N hh hx i).mul_const _).ofReal_comp).mul_const _
  · have c1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0, 1) : ℝ × ℝ) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
    have c2 : HasDerivAt (fun t : ℝ => pairInterp h N w (p.1, t)) (fderiv ℝ (pairInterp h N w) p (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (p.1, t)) p.2 hd.hasFDerivAt c1
    refine c2.unique ?_
    change HasDerivAt (fun t : ℝ => ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      ((gridHat h N i p.1 * gridHat h N j t : ℝ) : ℂ) * w i j) _ p.2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact (((hasDerivAt_gridHat N hh hy j).const_mul _).ofReal_comp).mul_const _

theorem norm_sq_partial_le (hh : 0 < h) (w : Fin (N + 1) → Fin (N + 1) → ℂ) (x y : ℝ) :
    ‖∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (((gridSlope h N i x - gridSlope h N (i + 1) x) * gridHat h N j y : ℝ) : ℂ) * w i j‖ ^ 2 ≤
      ∑ z : Fin (N + 1) × Fin N, gridSlope h N (z.2 + 1) x * gridHat h N z.1 y * (‖w z.2.succ z.1 - w z.2.castSucc z.1‖ ^ 2 / h) := by
  have h1 : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      (((gridSlope h N i x - gridSlope h N (i + 1) x) * gridHat h N j y : ℝ) : ℂ) * w i j =
      ∑ j : Fin (N + 1), (gridHat h N j y : ℂ) * ∑ i : Fin (N + 1), ((gridSlope h N i x - gridSlope h N (i + 1) x : ℝ) : ℂ) * w i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h1]
  refine (norm_sq_weighted_le Finset.univ (p := fun j : Fin (N + 1) => gridHat h N j y) (fun j _ => gridHat_nonneg N _ _)
    (sum_gridHat_fin N y).le _).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_sq_slope_le_fin N hh x fun i => w i j) (gridHat_nonneg N _ _)).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Integrals -/

/-- Integrals of finite sums of products. -/
theorem integral_tensor_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ → ℝ) (c : ι → ℝ) (A : Set ℝ)
    (hf : ∀ k ∈ s, IntegrableOn (f k) A) (hg : ∀ k ∈ s, IntegrableOn (g k) A) :
    IntegrableOn (fun p : ℝ × ℝ => ∑ k ∈ s, f k p.1 * g k p.2 * c k) (A ×ˢ A) ∧
      ∫ p in A ×ˢ A, ∑ k ∈ s, f k p.1 * g k p.2 * c k = ∑ k ∈ s, (∫ x in A, f k x) * (∫ x in A, g k x) * c k := by
  have h1 : ∀ k ∈ s, Integrable (fun p : ℝ × ℝ => f k p.1 * g k p.2 * c k) (volume.restrict (A ×ˢ A)) := by
    intro k hk
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((hf k hk).mul_prod (hg k hk)).mul_const _
  refine ⟨integrable_finsetSum s h1, ?_⟩
  rw [integral_finsetSum s h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

theorem ae_off_grid (h : ℝ) (Q : Set (ℝ × ℝ)) : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict Q),
    (∀ m : ℕ, p.1 ≠ ((m : ℝ) + 1 / 2) * h) ∧ ∀ m : ℕ, p.2 ≠ ((m : ℝ) + 1 / 2) * h := by
  have h1 : ∀ᵐ x : ℝ, ∀ m : ℕ, x ≠ ((m : ℝ) + 1 / 2) * h := by
    rw [ae_all_iff]
    intro m
    exact Measure.ae_ne volume _
  refine ae_restrict_of_ae ?_
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h1] with p hp hp'
  exact ⟨hp, hp'⟩

/-- **The square integral of the interpolation.** -/
theorem pairInterp_mass_ge (hh : 0 < h) (w : Fin (N + 1) → Fin (N + 1) → ℂ) :
    h ^ 2 * (pairNormSq w - pairGrad w) ≤
      ∫ p in Icc (0:ℝ) (((N : ℝ) + 1) * h) ×ˢ Icc (0:ℝ) (((N : ℝ) + 1) * h), ‖pairInterp h N w p‖ ^ 2 := by
  set A := Icc (0:ℝ) (((N : ℝ) + 1) * h) with hA
  have hi : ∀ i : ℕ, IntegrableOn (gridHat h N i) A := fun i => integrableOn_gridHat N i _
  have hI : ∀ i : ℕ, i ≤ N → ∫ x in A, gridHat h N i x = h := fun i hi => integral_gridHat N hh hi
  obtain ⟨i1, e1⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))) (fun x => gridHat h N x.1)
    (fun x => gridHat h N x.2) (fun x => ‖w x.1 x.2‖ ^ 2) A (fun x _ => hi _) (fun x _ => hi _)
  obtain ⟨i2, e2⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin N)) (fun x => gridHat h N x.2)
    (fun x => gridHat h N x.1) (fun x => ‖w x.2.succ x.1 - w x.2.castSucc x.1‖ ^ 2) A (fun x _ => hi _) (fun x _ => hi _)
  obtain ⟨i3, e3⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin N)) (fun x => gridHat h N x.1)
    (fun x => gridHat h N x.2) (fun x => ‖w x.1 x.2.succ - w x.1 x.2.castSucc‖ ^ 2) A (fun x _ => hi _) (fun x _ => hi _)
  have hcont : Continuous (pairInterp h N w) := (pairInterp_lipschitz w).choose_spec.continuous
  have hf : IntegrableOn (fun p => ‖pairInterp h N w p‖ ^ 2) (A ×ˢ A) :=
    (hcont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have key := integral_mono (i1.sub (i2.add i3)) hf fun p => norm_sq_pairInterp_ge w p
  refine le_trans (le_of_eq ?_) key
  have hs1 : ∀ a : Fin (N + 1), (a : ℕ) ≤ N := fun a => Nat.lt_succ_iff.mp a.2
  have hs2 : ∀ a : Fin N, (a : ℕ) ≤ N := fun a => a.2.le
  rw [integral_sub' i1 (i2.add i3), integral_add' i2 i3, e1, e2, e3]
  simp only [hI _ (hs1 _), hI _ (hs2 _)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    pairNormSq, pairGrad]
  ring

/-- **The energy of the interpolation with a linear potential.** -/
theorem pairInterp_energy_le (hh : 0 < h) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : Fin (N + 1) → Fin (N + 1) → ℂ) :
    ∫ p in Icc (0:ℝ) (((N : ℝ) + 1) * h) ×ˢ Icc (0:ℝ) (((N : ℝ) + 1) * h),
        (α / 2 * (‖fderiv ℝ (pairInterp h N w) p (1, 0)‖ ^ 2 + ‖fderiv ℝ (pairInterp h N w) p (0, 1)‖ ^ 2) +
          β * |p.2 - p.1| * ‖pairInterp h N w p‖ ^ 2) ≤
      α / 2 * pairGrad w + β * h ^ 2 *
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * h + 2 * h) * ‖w i j‖ ^ 2 := by
  set A := Icc (0:ℝ) (((N : ℝ) + 1) * h) with hA
  have hi : ∀ i : ℕ, IntegrableOn (gridHat h N i) A := fun i => integrableOn_gridHat N i _
  have hI : ∀ i : ℕ, i ≤ N → ∫ x in A, gridHat h N i x = h := fun i hi => integral_gridHat N hh hi
  have hj : ∀ k : Fin N, IntegrableOn (gridSlope h N (k + 1)) A := fun k => integrableOn_gridSlope N k.2 _
  have hJ : ∀ k : Fin N, ∫ x in A, gridSlope h N (k + 1) x ≤ 1 := fun k => integral_gridSlope_le N hh k.2 _
  have hs1 : ∀ a : Fin (N + 1), (a : ℕ) ≤ N := fun a => Nat.lt_succ_iff.mp a.2
  obtain ⟨i1, e1⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin N)) (fun x => gridSlope h N (x.2 + 1))
    (fun x => gridHat h N x.1) (fun x => ‖w x.2.succ x.1 - w x.2.castSucc x.1‖ ^ 2 / h) A (fun x _ => hj _) (fun x _ => hi _)
  obtain ⟨i2, e2⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin N)) (fun x => gridHat h N x.1)
    (fun x => gridSlope h N (x.2 + 1)) (fun x => ‖w x.1 x.2.succ - w x.1 x.2.castSucc‖ ^ 2 / h) A (fun x _ => hi _) (fun x _ => hj _)
  obtain ⟨i3, e3⟩ := integral_tensor_sum (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))) (fun x => gridHat h N x.1)
    (fun x => gridHat h N x.2) (fun x => (|((x.1 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)| * h + 2 * h) * ‖w x.1 x.2‖ ^ 2) A
    (fun x _ => hi _) (fun x _ => hi _)
  have hQ : MeasurableSet (A ×ˢ A) := measurableSet_Icc.prod measurableSet_Icc
  have key := integral_mono_of_nonneg (μ := volume.restrict (A ×ˢ A))
    (f := fun p => α / 2 * (‖fderiv ℝ (pairInterp h N w) p (1, 0)‖ ^ 2 + ‖fderiv ℝ (pairInterp h N w) p (0, 1)‖ ^ 2) +
      β * |p.2 - p.1| * ‖pairInterp h N w p‖ ^ 2)
    (Eventually.of_forall fun p => by simp only [Pi.zero_apply]; positivity)
    (((i1.add i2).const_mul (α / 2)).add (i3.const_mul β)) (by
      filter_upwards [ae_off_grid h (A ×ˢ A), ae_restrict_mem hQ] with p hp hpQ
      obtain ⟨d1, d2⟩ := fderiv_pairInterp hh w hp.1 hp.2
      simp only [Pi.add_apply]
      refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)) ?_
      · rw [d1]; exact norm_sq_partial_le hh w p.1 p.2
      · rw [d2, Finset.sum_comm]
        have h1 := norm_sq_partial_le hh (fun i j => w j i) p.2 p.1
        have h2 : ∀ i j : Fin (N + 1), (gridSlope h N i p.2 - gridSlope h N (i + 1) p.2) * gridHat h N j p.1 =
            gridHat h N j p.1 * (gridSlope h N i p.2 - gridSlope h N (i + 1) p.2) := fun i j => mul_comm _ _
        have h3 : ∀ z : Fin (N + 1) × Fin N, gridSlope h N (z.2 + 1) p.2 * gridHat h N z.1 p.1 =
            gridHat h N z.1 p.1 * gridSlope h N (z.2 + 1) p.2 := fun z => mul_comm _ _
        simp only [h2, h3] at h1
        exact h1
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hβ
        refine (mul_le_mul_of_nonneg_left (norm_sq_pairInterp_le w p) (abs_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hz : gridHat h N x.1 p.1 * gridHat h N x.2 p.2 = 0
        · rw [hz]; simp
        · have s1 := gridHat_support N hh (hs1 x.1) hpQ.1 (left_ne_zero_of_mul hz)
          have s2 := gridHat_support N hh (hs1 x.2) hpQ.2 (right_ne_zero_of_mul hz)
          have s3 : |p.2 - p.1| ≤ |((x.1 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)| * h + 2 * h := by
            have s4 : |((x.1 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)| * h = |(((x.1 : ℕ) : ℝ) + 1 / 2) * h - (((x.2 : ℕ) : ℝ) + 1 / 2) * h| := by
              rw [← sub_mul, abs_mul, abs_of_pos hh]; congr 2; ring
            rw [s4]
            rw [abs_le] at s1 s2 ⊢
            constructor
            · have := neg_abs_le ((((x.1 : ℕ) : ℝ) + 1 / 2) * h - (((x.2 : ℕ) : ℝ) + 1 / 2) * h)
              have := le_abs_self ((((x.1 : ℕ) : ℝ) + 1 / 2) * h - (((x.2 : ℕ) : ℝ) + 1 / 2) * h)
              linarith [s1.1, s1.2, s2.1, s2.2]
            · have := neg_abs_le ((((x.1 : ℕ) : ℝ) + 1 / 2) * h - (((x.2 : ℕ) : ℝ) + 1 / 2) * h)
              linarith [s1.1, s1.2, s2.1, s2.2]
          have s5 : 0 ≤ gridHat h N x.1 p.1 * gridHat h N x.2 p.2 * ‖w x.1 x.2‖ ^ 2 :=
            mul_nonneg (mul_nonneg (gridHat_nonneg N _ _) (gridHat_nonneg N _ _)) (sq_nonneg _)
          have s6 := mul_le_mul_of_nonneg_right s3 s5
          linarith)
  refine key.trans ?_
  rw [integral_add' ((i1.add i2).const_mul (α / 2)) (i3.const_mul β), integral_const_mul, integral_const_mul,
    integral_add' i1 i2, e1, e2, e3]
  have b1 : ∑ x : Fin (N + 1) × Fin N, (∫ y in A, gridSlope h N (x.2 + 1) y) * (∫ y in A, gridHat h N x.1 y) *
      (‖w x.2.succ x.1 - w x.2.castSucc x.1‖ ^ 2 / h) ≤ ∑ j, ∑ k : Fin N, ‖w k.succ j - w k.castSucc j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    rw [hI _ (hs1 j), mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hJ k) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have b2 : ∑ x : Fin (N + 1) × Fin N, (∫ y in A, gridHat h N x.1 y) * (∫ y in A, gridSlope h N (x.2 + 1) y) *
      (‖w x.1 x.2.succ - w x.1 x.2.castSucc‖ ^ 2 / h) ≤ ∑ i, ∑ k : Fin N, ‖w i k.succ - w i k.castSucc‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    rw [hI _ (hs1 j), mul_comm h, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (hJ k) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have b3 : ∑ x : Fin (N + 1) × Fin (N + 1), (∫ y in A, gridHat h N x.1 y) * (∫ y in A, gridHat h N x.2 y) *
      ((|((x.1 : ℕ) : ℝ) - ((x.2 : ℕ) : ℝ)| * h + 2 * h) * ‖w x.1 x.2‖ ^ 2) =
      h ^ 2 * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (|((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * h + 2 * h) * ‖w i j‖ ^ 2 := by
    simp only [hI _ (hs1 _)]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    ring
  rw [b3, pairGrad]
  have b4 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by positivity : 0 ≤ α / 2)
  linarith

end

end IsingParticleCounting
