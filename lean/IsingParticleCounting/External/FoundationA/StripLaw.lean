module
-- Copyright (C) Dave Goel 2026--now. Apache-2.0.
public import IsingParticleCounting.External.FoundationA.Defs
public import IsingParticleCounting.External.FoundationA.Strip

@[expose] public section

set_option autoImplicit false

open scoped Matrix InnerProductSpace

noncomputable section

namespace TransferGap.Strip

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι]
    (s : Strip α ι)

def w (a : α) : ℝ :=
  s.V_isHermitian.eigenvectorBasis topEigIdx a

def π (a : α) : ℝ :=
  s.w a ^ 2

def P : Matrix α α ℝ :=
  Matrix.of fun a b => s.V a b * s.w b / (s.eigenvalue topEigIdx * s.w a)

theorem π_pos (a : α) : 0 < s.π a := by
  rw [π, sq]
  exact s.top_same_sign a a

theorem w_ne_zero (a : α) : s.w a ≠ 0 :=
  sq_pos_iff.mp (s.π_pos a)

theorem sum_π : (∑ a, s.π a) = 1 := by
  simpa only [π, w, OrthonormalBasis.norm_eq_one, one_pow] using
    (EuclideanSpace.real_norm_sq_eq (s.V_isHermitian.eigenvectorBasis topEigIdx)).symm

theorem P_apply (a b : α) :
    s.P a b = s.V a b * s.w b / (s.eigenvalue topEigIdx * s.w a) :=
  rfl

theorem w_mul_P (a b : α) :
    s.w a * s.P a b = (s.eigenvalue topEigIdx)⁻¹ * (s.V a b * s.w b) := by
  rw [s.P_apply, div_mul_eq_div_div, mul_div_cancel₀ _ (s.w_ne_zero a),
    inv_mul_eq_div]

theorem π_mul_P (a b : α) :
    s.π a * s.P a b =
      (s.eigenvalue topEigIdx)⁻¹ * (s.V a b * (s.w a * s.w b)) := by
  rw [π, sq, mul_assoc, s.w_mul_P]
  ring

theorem P_pos (a b : α) : 0 < s.P a b := by
  refine pos_of_mul_pos_right ?_ (s.π_pos a).le
  rw [s.π_mul_P]
  exact mul_pos (inv_pos.mpr s.top_pos)
    (mul_pos (s.V_pos a b) (s.top_same_sign a b))

theorem sum_P (a : α) : (∑ b, s.P a b) = 1 := by
  have he : (∑ b, s.V a b * s.w b) = s.eigenvalue topEigIdx * s.w a :=
    congrFun (s.V_isHermitian.mulVec_eigenvectorBasis topEigIdx) a
  simp only [P_apply, ← Finset.sum_div]
  rw [he, div_self (mul_ne_zero s.top_pos.ne' (s.w_ne_zero a))]

theorem P_mem_rowStochastic : s.P ∈ Matrix.rowStochastic ℝ α :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun a b => (s.P_pos a b).le, s.sum_P⟩

theorem reversible (a b : α) :
    s.π a * s.P a b = s.π b * s.P b a := by
  rw [s.π_mul_P a b, s.π_mul_P b a, s.V_isSymm.apply a b,
    mul_comm (s.w b) (s.w a)]

theorem stationary (b : α) : (∑ a, s.π a * s.P a b) = s.π b := by
  calc
    (∑ a, s.π a * s.P a b) = ∑ a, s.π b * s.P b a :=
      Finset.sum_congr rfl fun a _ => s.reversible a b
    _ = s.π b := by rw [← Finset.mul_sum, s.sum_P, mul_one]

theorem stationary_pow (n : ℕ) : s.π ᵥ* (s.P ^ n) = s.π := by
  induction n with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    funext b
    exact s.stationary b

theorem mean_pow_mulVec (g : α → ℝ) (n : ℕ) :
    (∑ a, s.π a * ((s.P ^ n) *ᵥ g) a) = ∑ a, s.π a * g a := by
  change s.π ⬝ᵥ ((s.P ^ n) *ᵥ g) = s.π ⬝ᵥ g
  rw [Matrix.dotProduct_mulVec, s.stationary_pow]

def weighted (f : α → ℝ) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 fun a => s.w a * f a

def embed (f : α → ℝ) : EuclideanSpace ℝ (CenteredIndex α) :=
  WithLp.toLp 2 fun j : CenteredIndex α =>
    ⟪s.V_isHermitian.eigenvectorBasis j.1, s.weighted f⟫_ℝ

theorem weighted_apply (f : α → ℝ) (a : α) :
    s.weighted f a = s.w a * f a :=
  rfl

theorem embed_apply (f : α → ℝ) (j : CenteredIndex α) :
    s.embed f j = ⟪s.V_isHermitian.eigenvectorBasis j.1, s.weighted f⟫_ℝ :=
  rfl

theorem inner_weighted (f g : α → ℝ) :
    ⟪s.weighted f, s.weighted g⟫_ℝ = ∑ a, s.π a * f a * g a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.inner_apply, s.weighted_apply, s.weighted_apply, π]
  ring

theorem inner_top_weighted (f : α → ℝ) :
    ⟪s.V_isHermitian.eigenvectorBasis topEigIdx, s.weighted f⟫_ℝ =
      ∑ a, s.π a * f a := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.inner_apply]
  change s.w a * (s.w a * f a) = s.w a ^ 2 * f a
  rw [sq, mul_assoc]

theorem inner_embed (f g : α → ℝ) :
    ⟪s.embed f, s.embed g⟫_ℝ =
      (∑ a, s.π a * f a * g a) -
        (∑ a, s.π a * f a) * (∑ a, s.π a * g a) := by
  have h := s.V_isHermitian.eigenvectorBasis.sum_inner_mul_inner
    (s.weighted f) (s.weighted g)
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (topEigIdx : α),
    real_inner_comm (s.V_isHermitian.eigenvectorBasis topEigIdx) (s.weighted f),
    s.inner_top_weighted f, s.inner_top_weighted g, s.inner_weighted f g] at h
  rw [← h, add_sub_cancel_left, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply, s.embed_apply, s.embed_apply,
    real_inner_comm (s.weighted f) (s.V_isHermitian.eigenvectorBasis j.1)]

theorem weighted_mulVec (g : α → ℝ) :
    ⇑(s.weighted (s.P *ᵥ g)) =
      (s.eigenvalue topEigIdx)⁻¹ • (s.V *ᵥ ⇑(s.weighted g)) := by
  funext a
  change s.w a * (s.P *ᵥ g) a =
    (s.eigenvalue topEigIdx)⁻¹ * (s.V *ᵥ (fun b => s.w b * g b)) a
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, s.w_mul_P, mul_assoc, mul_assoc]

theorem embed_mulVec (g : α → ℝ) :
    s.embed (s.P *ᵥ g) = s.centered (s.embed g) := by
  apply PiLp.ext
  intro j
  rw [s.centered_apply, s.embed_apply, s.embed_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, s.weighted_mulVec,
    smul_dotProduct, smul_eq_mul, dotProduct_comm,
    s.V_isSymm.dotProduct_mulVec_comm, s.V_isHermitian.mulVec_eigenvectorBasis j.1,
    dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, ← mul_assoc]
  simp only [ratio, eigenvalue, inv_mul_eq_div]

theorem embed_pow_mulVec (g : α → ℝ) (n : ℕ) :
    s.embed ((s.P ^ n) *ᵥ g) = (s.centered ^ n) (s.embed g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' s.P, ← Matrix.mulVec_mulVec, s.embed_mulVec,
      pow_succ' s.centered]
    exact congrArg s.centered ih

theorem centered_pow_apply (v : EuclideanSpace ℝ (CenteredIndex α))
    (j : CenteredIndex α) (n : ℕ) :
    (s.centered ^ n) v j = s.ratio j ^ n * v j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' s.centered, pow_succ' (s.ratio j)]
    change s.centered ((s.centered ^ n) v) j = _
    rw [s.centered_apply, ih, mul_assoc]

def rowCov (f g : α → ℝ) (n : ℕ) : ℝ :=
  (∑ a, s.π a * f a * ((s.P ^ n) *ᵥ g) a) -
    (∑ a, s.π a * f a) * (∑ a, s.π a * g a)

theorem rowCov_eq_inner (f g : α → ℝ) (n : ℕ) :
    s.rowCov f g n = ⟪s.embed f, (s.centered ^ n) (s.embed g)⟫_ℝ := by
  rw [rowCov, ← s.embed_pow_mulVec, s.inner_embed, s.mean_pow_mulVec]

theorem transfer_law :
    PositiveContraction s.centered ∧ StepBound s.centered ‖s.centered‖ ∧
      ‖s.centered‖ < 1 ∧
      ∀ (f g : α → ℝ) (n : ℕ),
        (∑ a, s.π a * f a * ((s.P ^ n) *ᵥ g) a) -
          (∑ a, s.π a * f a) * (∑ a, s.π a * g a) =
            ⟪s.embed f, (s.centered ^ n) (s.embed g)⟫_ℝ :=
  ⟨s.centered_positiveContraction, s.centered_stepBound,
    s.norm_centered_lt_one, s.rowCov_eq_inner⟩

theorem rowCov_spectral (f g : α → ℝ) (n : ℕ) :
    s.rowCov f g n =
      ∑ j : CenteredIndex α, s.ratio j ^ n * (s.embed f j * s.embed g j) := by
  rw [s.rowCov_eq_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.inner_apply, s.centered_pow_apply, mul_left_comm]

theorem rowCov_symm (f g : α → ℝ) (n : ℕ) :
    s.rowCov f g n = s.rowCov g f n := by
  rw [s.rowCov_eq_inner f g n, s.rowCov_eq_inner g f n,
    ← s.centered_positiveContraction.pow_symm, real_inner_comm]

theorem rowCov_self (f : α → ℝ) :
    s.rowCov f f = correlation s.centered (s.embed f) := by
  funext n
  exact s.rowCov_eq_inner f f n

theorem rowCov_self_zero (f : α → ℝ) :
    s.rowCov f f 0 = ‖s.embed f‖ ^ 2 := by
  rw [s.rowCov_eq_inner, pow_zero]
  exact real_inner_self_eq_norm_sq (s.embed f)

theorem rowCov_nonneg (f : α → ℝ) (n : ℕ) :
    0 ≤ s.rowCov f f n := by
  rw [s.rowCov_self]
  exact s.centered_positiveContraction.corr_nonneg (s.embed f) n

theorem rowCov_antitone (f : α → ℝ) :
    Antitone (s.rowCov f f) := by
  rw [s.rowCov_self]
  exact s.centered_positiveContraction.corr_antitone (s.embed f)

theorem rowCov_cm (f : α → ℝ) : CM (s.rowCov f f) := by
  rw [s.rowCov_self]
  exact s.centered_positiveContraction.cm (s.embed f)

theorem rowCov_mixed (f g : α → ℝ) (n : ℕ) :
    |s.rowCov f g n| ≤ ‖s.embed f‖ * ‖s.embed g‖ * ‖s.centered‖ ^ n := by
  rw [s.rowCov_eq_inner]
  exact s.centered_stepBound.mixed (norm_nonneg _) (s.embed f) (s.embed g) n

theorem rowCov_decay :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ (f g : α → ℝ) (n : ℕ),
        |s.rowCov f g n| ≤
          Real.sqrt (s.rowCov f f 0) * Real.sqrt (s.rowCov g g 0) * r ^ n := by
  refine ⟨‖s.centered‖, norm_nonneg _, s.norm_centered_lt_one, ?_⟩
  intro f g n
  rw [s.rowCov_self_zero f, s.rowCov_self_zero g,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact s.rowCov_mixed f g n

end TransferGap.Strip

end
