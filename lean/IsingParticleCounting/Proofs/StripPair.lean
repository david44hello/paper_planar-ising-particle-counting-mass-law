-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.StripForms
public import IsingParticleCounting.Proofs.StripDiag

@[expose] public section

/-!
# Amplitudes of two walls in an orthonormal basis of one-wall functions

For `g(i, j) = ∑_{p, q} V_{pq} w_p(i) w_q(j)` with orthonormal real `w_p`: the norm of `g`, and the form of an operator with the
eigenvectors `w_p` that acts on both walls.
-/

namespace IsingParticleCounting

open Matrix Finset

variable {m : ℕ} {w : Fin m → Fin m → ℝ}

/-- The amplitude with the coefficients `V`. -/
noncomputable def ampl (w : Fin m → Fin m → ℝ) (V : Fin m → Fin m → ℂ) (i j : Fin m) : ℂ :=
  ∑ p, ∑ q, V p q * ((w p i * w q j : ℝ) : ℂ)

/-- Parseval for amplitudes. -/
theorem ampl_parseval (hw : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0) (V V' : Fin m → Fin m → ℂ) :
    ∑ i, ∑ j, star (ampl w V i j) * ampl w V' i j = ∑ p, ∑ q, star (V p q) * V' p q := by
  set O : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p i => (w p i : ℂ) with hO
  have hOO : O * Oᴴ = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrArg (fun x : ℝ => (x : ℂ)) (hw p q)
    simp only [dotProduct] at h1
    push_cast at h1
    rw [show (((if p = q then 1 else 0 : ℝ)) : ℂ) = if p = q then 1 else 0 by split_ifs <;> simp] at h1
    simpa [hO, Matrix.conjTranspose_apply] using h1
  have hOt : ∀ i p, Oᴴ i p = (w p i : ℂ) := fun i p => by simp [hO]
  have hG : ∀ V : Fin m → Fin m → ℂ, (Matrix.of (ampl w V) : Matrix (Fin m) (Fin m) ℂ) = Oᴴ * Matrix.of V * O := by
    intro V
    ext i j
    simp only [Matrix.of_apply, ampl, Matrix.mul_apply, hOt, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by rw [show O q j = (w q j : ℂ) from rfl]; push_cast; ring
  have htr : ∀ X Y : Matrix (Fin m) (Fin m) ℂ, ∑ i, ∑ j, star (X i j) * Y i j = (Xᴴ * Y).trace := by
    intro X Y
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact sum_comm
  have h1 := htr (Matrix.of (ampl w V)) (Matrix.of (ampl w V'))
  have h2 := htr (Matrix.of V) (Matrix.of V')
  simp only [Matrix.of_apply] at h1 h2
  rw [h1, h2, hG, hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (Oᴴ * ((Matrix.of V)ᴴ * O) * (Oᴴ * Matrix.of V' * O)).trace
      = (Oᴴ * ((Matrix.of V)ᴴ * (O * Oᴴ) * Matrix.of V') * O).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hOO, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hOO, Matrix.one_mul]

private theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem pairNormSq_ampl (hw : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0) (V : Fin m → Fin m → ℂ) :
    pairNormSq (ampl w V) = ∑ p, ∑ q, ‖V p q‖ ^ 2 := by
  have h1 := ampl_parseval hw V V
  simp only [star_mul_self_eq, ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective h1

/-- The form of an operator with the eigenvectors `w p` and the eigenvalues `e p`. -/
theorem pairForm_ampl (hw : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0) {M : Matrix (Fin m) (Fin m) ℝ} {e : Fin m → ℝ}
    (hM : ∀ p, M *ᵥ w p = e p • w p) (V : Fin m → Fin m → ℂ) :
    pairForm M (ampl w V) = ∑ p, ∑ q, (e p + e q) * ‖V p q‖ ^ 2 := by
  have hM' : ∀ p i, ∑ i', (M i i' : ℂ) * (w p i' : ℂ) = (e p : ℂ) * (w p i : ℂ) := by
    intro p i
    have h1 := congrFun (hM p) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← Complex.ofReal_mul, ← h1]
    push_cast
    rfl
  have h1 : ∀ i j, ∑ i', (M i i' : ℂ) * ampl w V i' j = ampl w (fun p q => e p * V p q) i j := by
    intro i j
    simp only [ampl, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    calc ∑ i', (M i i' : ℂ) * (V p q * ((w p i' * w q j : ℝ) : ℂ)) = (∑ i', (M i i' : ℂ) * (w p i' : ℂ)) * (V p q * w q j) := by
          rw [sum_mul]; exact sum_congr rfl fun i' _ => by push_cast; ring
      _ = _ := by rw [hM']; push_cast; ring
  have h2 : ∀ i j, ∑ j', (M j j' : ℂ) * ampl w V i j' = ampl w (fun p q => e q * V p q) i j := by
    intro i j
    simp only [ampl, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    calc ∑ j', (M j j' : ℂ) * (V p q * ((w p i * w q j' : ℝ) : ℂ)) = (∑ j', (M j j' : ℂ) * (w q j' : ℂ)) * (V p q * w p i) := by
          rw [sum_mul]; exact sum_congr rfl fun i' _ => by push_cast; ring
      _ = _ := by rw [hM']; push_cast; ring
  have h3 : ∑ j, ∑ i, ∑ i', star (ampl w V i j) * (M i i' : ℂ) * ampl w V i' j =
      ((∑ p, ∑ q, e p * ‖V p q‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_comm]
    have : ∀ i j, ∑ i', star (ampl w V i j) * (M i i' : ℂ) * ampl w V i' j =
        star (ampl w V i j) * ampl w (fun p q => e p * V p q) i j := fun i j => by
      rw [← h1, mul_sum]; exact sum_congr rfl fun i' _ => by ring
    simp only [this]
    rw [ampl_parseval hw]
    push_cast
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [mul_left_comm, star_mul_self_eq]
    push_cast
    rfl
  have h4 : ∑ i, ∑ j, ∑ j', star (ampl w V i j) * (M j j' : ℂ) * ampl w V i j' =
      ((∑ p, ∑ q, e q * ‖V p q‖ ^ 2 : ℝ) : ℂ) := by
    have : ∀ i j, ∑ j', star (ampl w V i j) * (M j j' : ℂ) * ampl w V i j' =
        star (ampl w V i j) * ampl w (fun p q => e q * V p q) i j := fun i j => by
      rw [← h2, mul_sum]; exact sum_congr rfl fun i' _ => by ring
    simp only [this]
    rw [ampl_parseval hw]
    push_cast
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [mul_left_comm, star_mul_self_eq]
    push_cast
    rfl
  rw [pairForm, h3, h4, Complex.ofReal_re, Complex.ofReal_re, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

/-- The antisymmetric coefficients with the values `c p q` for `p < q`. -/
def antisymmCoeff (c : Fin m → Fin m → ℂ) (p q : Fin m) : ℂ := if p < q then c p q else if q < p then -c q p else 0

theorem antisymmCoeff_swap (c : Fin m → Fin m → ℂ) (p q : Fin m) : antisymmCoeff c q p = -antisymmCoeff c p q := by
  unfold antisymmCoeff
  rcases lt_trichotomy p q with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

theorem ampl_antisymmCoeff (c : Fin m → Fin m → ℂ) (i j : Fin m) : ampl w (antisymmCoeff c) j i = -ampl w (antisymmCoeff c) i j := by
  simp only [ampl]
  rw [sum_comm, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [antisymmCoeff_swap c p q]
  push_cast
  ring

/-- Sums over ordered pairs, for a symmetric summand that vanishes on the diagonal. -/
theorem sum_symm_pairs (x : Fin m → Fin m → ℝ) (hx : ∀ p, x p p = 0) (hs : ∀ p q, x q p = x p q) :
    ∑ p, ∑ q, x p q = 2 * ∑ p, ∑ q, if p < q then x p q else 0 := by
  have h1 : ∀ p q, x p q = (if p < q then x p q else 0) + (if q < p then x q p else 0) := by
    intro p q
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hx]
    · simp [h, h.not_gt, hs p q]
  rw [sum_congr rfl fun p _ => sum_congr rfl fun q _ => h1 p q]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun p q => if q < p then x q p else 0), two_mul]

/-- The amplitude of the antisymmetric coefficients is the sum over the ordered pairs. -/
theorem ampl_antisymmCoeff_eq (c : Fin m → Fin m → ℂ) (i j : Fin m) :
    ampl w (antisymmCoeff c) i j = ∑ p, ∑ q, if p < q then c p q * ((w p i * w q j - w q i * w p j : ℝ) : ℂ) else 0 := by
  have h1 : ∀ p q, antisymmCoeff c p q * ((w p i * w q j : ℝ) : ℂ) = (if p < q then c p q * ((w p i * w q j : ℝ) : ℂ) else 0) -
      (if q < p then c q p * ((w p i * w q j : ℝ) : ℂ) else 0) := by
    intro p q
    unfold antisymmCoeff
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp
    · simp [h, h.not_gt]
  simp only [ampl, h1, sum_sub_distrib]
  rw [sum_comm (f := fun p q => if q < p then c q p * ((w p i * w q j : ℝ) : ℂ) else 0), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  split_ifs
  · push_cast; ring
  · ring

/-- Norm and form of an antisymmetric amplitude, as sums over the ordered pairs. -/
theorem pairNormSq_antisymmCoeff (hw : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0) (c : Fin m → Fin m → ℂ) :
    pairNormSq (ampl w (antisymmCoeff c)) = 2 * ∑ p, ∑ q, if p < q then ‖c p q‖ ^ 2 else 0 := by
  rw [pairNormSq_ampl hw, sum_symm_pairs _ (fun p => by simp [antisymmCoeff]) (fun p q => by rw [antisymmCoeff_swap c p q, norm_neg])]
  congr 1
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    by_cases h : p < q <;> simp [antisymmCoeff, h]

theorem pairForm_antisymmCoeff (hw : ∀ p q, w p ⬝ᵥ w q = if p = q then 1 else 0) {M : Matrix (Fin m) (Fin m) ℝ} {e : Fin m → ℝ}
    (hM : ∀ p, M *ᵥ w p = e p • w p) (c : Fin m → Fin m → ℂ) :
    pairForm M (ampl w (antisymmCoeff c)) = 2 * ∑ p, ∑ q, if p < q then (e p + e q) * ‖c p q‖ ^ 2 else 0 := by
  rw [pairForm_ampl hw hM, sum_symm_pairs _ (fun p => by simp [antisymmCoeff])
    (fun p q => by rw [antisymmCoeff_swap c p q, norm_neg, add_comm])]
  congr 1
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    by_cases h : p < q <;> simp [antisymmCoeff, h]

/-- Scaling of the norm and of the form. -/
theorem pairNormSq_smul (z : ℂ) (g : Fin m → Fin m → ℂ) : pairNormSq (fun i j => z * g i j) = ‖z‖ ^ 2 * pairNormSq g := by
  simp only [pairNormSq, norm_mul, mul_pow, mul_sum]

theorem pairForm_smul (z : ℂ) (M : Matrix (Fin m) (Fin m) ℝ) (g : Fin m → Fin m → ℂ) :
    pairForm M (fun i j => z * g i j) = ‖z‖ ^ 2 * pairForm M g := by
  have h1 : ∀ a b x : ℂ, star (z * a) * x * (z * b) = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star a * x * b) := by
    intro a b x
    rw [← star_mul_self_eq, star_mul']
    ring
  simp only [pairForm, h1, ← mul_sum, Complex.re_ofReal_mul, mul_add]

theorem pairDist_smul (z : ℂ) (R : ℕ) (g : Fin m → Fin m → ℂ) :
    pairDist R (fun i j => z * g i j) = ‖z‖ ^ 2 * pairDist R g := by
  simp only [pairDist, norm_mul, mul_pow, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end IsingParticleCounting
