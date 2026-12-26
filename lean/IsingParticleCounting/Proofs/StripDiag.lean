-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Operators that are diagonal in an orthonormal basis

`IsONB ψ`: the vectors `ψ S` are an orthonormal basis of `n → ℂ`. `diagOp ψ d` is the operator with the eigenvectors `ψ S` and the
eigenvalues `d S`. Its functions, its form, its trace, and the comparison of the sorted eigenvalues of two such operators.
-/

namespace IsingParticleCounting

open Matrix Finset

set_option linter.unusedSectionVars false

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The vectors `ψ S` are an orthonormal basis of `n → ℂ`. -/
structure IsONB (ψ : ι → n → ℂ) : Prop where
  orth : ∀ S T, star (ψ S) ⬝ᵥ ψ T = if S = T then 1 else 0
  complete : ∀ v : n → ℂ, v = ∑ S, (star (ψ S) ⬝ᵥ v) • ψ S

/-- The operator with the eigenvectors `ψ S` and the eigenvalues `d S`. -/
def diagOp (ψ : ι → n → ℂ) (d : ι → ℝ) : Matrix n n ℂ := Matrix.of fun a b => ∑ S, (d S : ℂ) * (ψ S a * star (ψ S b))

theorem diagOp_mulVec (ψ : ι → n → ℂ) (d : ι → ℝ) (v : n → ℂ) :
    diagOp ψ d *ᵥ v = ∑ S, ((d S : ℂ) * (star (ψ S) ⬝ᵥ v)) • ψ S := by
  funext a
  simp only [Matrix.mulVec, dotProduct, diagOp, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun S _ => sum_congr rfl fun b _ => by ring

theorem diagOp_isHermitian (ψ : ι → n → ℂ) (d : ι → ℝ) : (diagOp ψ d).IsHermitian := by
  ext a b
  simp only [diagOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', Complex.star_def, Complex.conj_conj,
    Complex.conj_ofReal]
  exact sum_congr rfl fun S _ => by ring

theorem diagOp_add (ψ : ι → n → ℂ) (d d' : ι → ℝ) : diagOp ψ d + diagOp ψ d' = diagOp ψ (fun S => d S + d' S) := by
  ext a b
  simp only [diagOp, Matrix.add_apply, Matrix.of_apply, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => by push_cast; ring

theorem diagOp_smul (ψ : ι → n → ℂ) (c : ℝ) (d : ι → ℝ) : (c : ℂ) • diagOp ψ d = diagOp ψ (fun S => c * d S) := by
  ext a b
  simp only [diagOp, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun S _ => by push_cast; ring

/-- A function of a symmetric matrix acts on an eigenvector by the value at the eigenvalue. -/
theorem cfc_mulVec {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜} (hM : M.IsHermitian) {v : n → 𝕜} {r : ℝ} (hv : M *ᵥ v = (r : 𝕜) • v)
    (f : ℝ → ℝ) : cfc f M *ᵥ v = (f r : 𝕜) • v := by
  classical
  set s : Finset ℝ := insert r M.finite_real_spectrum.toFinset with hs
  set p : Polynomial ℝ := Lagrange.interpolate s id f with hp
  have hpf : ∀ x ∈ s, p.eval x = f x := fun x hx => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have h1 : cfc f M = cfc p.eval M := cfc_congr fun x hx => (hpf x (Finset.mem_insert_of_mem (by simpa using hx))).symm
  have hsa : IsSelfAdjoint M := hM
  rw [h1, cfc_polynomial p M, ← hpf r (Finset.mem_insert_self _ _)]
  have hpow : ∀ k : ℕ, M ^ k *ᵥ v = ((r ^ k : ℝ) : 𝕜) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, pow_succ]; push_cast; rfl
  induction p using Polynomial.induction_on' with
  | add q r' hq hr => rw [map_add, Matrix.add_mulVec, hq, hr, Polynomial.eval_add, RCLike.ofReal_add, add_smul]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul, Matrix.smul_mulVec, hpow, Polynomial.eval_monomial,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
    push_cast
    rfl

namespace IsONB

variable {ψ : ι → n → ℂ}

theorem ext_coord (h : IsONB ψ) {v w : n → ℂ} (hvw : ∀ S, star (ψ S) ⬝ᵥ v = star (ψ S) ⬝ᵥ w) : v = w := by
  rw [h.complete v, h.complete w]
  exact sum_congr rfl fun S _ => by rw [hvw]

theorem coord_sum (h : IsONB ψ) (c : ι → ℂ) (T : ι) : star (ψ T) ⬝ᵥ (∑ S, c S • ψ S) = c T := by
  rw [dotProduct_sum]
  simp only [dotProduct_smul, h.orth, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem coord_diagOp (h : IsONB ψ) (d : ι → ℝ) (v : n → ℂ) (S : ι) :
    star (ψ S) ⬝ᵥ (diagOp ψ d *ᵥ v) = (d S : ℂ) * (star (ψ S) ⬝ᵥ v) := by
  rw [diagOp_mulVec, h.coord_sum]

theorem diagOp_apply (h : IsONB ψ) (d : ι → ℝ) (S : ι) : diagOp ψ d *ᵥ ψ S = (d S : ℂ) • ψ S := by
  refine h.ext_coord fun T => ?_
  rw [h.coord_diagOp, dotProduct_smul, h.orth, smul_eq_mul]
  by_cases hT : T = S
  · rw [hT]
  · simp [hT]

/-- A matrix with the eigenvectors `ψ S` is `diagOp`. -/
theorem eq_diagOp (h : IsONB ψ) {M : Matrix n n ℂ} {d : ι → ℝ} (hM : ∀ S, M *ᵥ ψ S = (d S : ℂ) • ψ S) : M = diagOp ψ d := by
  refine Matrix.ext_of_mulVec_single fun a => ?_
  generalize (Pi.single a 1 : n → ℂ) = v
  rw [h.complete v]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, hM, h.diagOp_apply]

theorem diagOp_mul (h : IsONB ψ) (d d' : ι → ℝ) : diagOp ψ d * diagOp ψ d' = diagOp ψ (fun S => d S * d' S) := by
  refine h.eq_diagOp fun S => ?_
  rw [← Matrix.mulVec_mulVec, h.diagOp_apply, Matrix.mulVec_smul, h.diagOp_apply, smul_smul]
  push_cast
  rw [mul_comm]

theorem diagOp_one (h : IsONB ψ) : diagOp ψ (fun _ => 1) = 1 :=
  (h.eq_diagOp fun S => by simp).symm

theorem diagOp_inj (h : IsONB ψ) {d d' : ι → ℝ} (hd : diagOp ψ d = diagOp ψ d') : d = d' := by
  funext S
  have h1 := h.coord_diagOp d (ψ S) S
  rw [hd, h.coord_diagOp, h.orth, ite_eq_left rfl, mul_one, mul_one] at h1
  exact (Complex.ofReal_injective h1).symm

/-- Parseval. -/
theorem dot_eq (h : IsONB ψ) (v w : n → ℂ) : star v ⬝ᵥ w = ∑ S, star (star (ψ S) ⬝ᵥ v) * (star (ψ S) ⬝ᵥ w) := by
  conv_lhs => rw [h.complete w]
  rw [dotProduct_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  congr 1
  rw [Matrix.star_dotProduct]

theorem normSq_eq (h : IsONB ψ) (v : n → ℂ) : ∑ a, ‖v a‖ ^ 2 = ∑ S, ‖star (ψ S) ⬝ᵥ v‖ ^ 2 := by
  have h1 := h.dot_eq v v
  have h2 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [dotProduct, Pi.star_apply, h2] at h1 ⊢
  simp only [← Complex.ofReal_sum] at h1
  exact_mod_cast h1

theorem form_eq (h : IsONB ψ) (d : ι → ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (diagOp ψ d *ᵥ v)).re = ∑ S, d S * ‖star (ψ S) ⬝ᵥ v‖ ^ 2 := by
  rw [h.dot_eq, Complex.re_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [h.coord_diagOp, mul_left_comm, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The trace is the sum of the eigenvalues. -/
theorem trace_eq (h : IsONB ψ) (d : ι → ℝ) : (diagOp ψ d).trace = ((∑ S, d S : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, diagOp, Matrix.of_apply]
  rw [sum_comm, Complex.ofReal_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [← mul_sum]
  have h1 := h.orth S S
  rw [ite_eq_left rfl] at h1
  simp only [dotProduct, Pi.star_apply] at h1
  rw [sum_congr rfl fun a _ => mul_comm (ψ S a) (star (ψ S a)), h1, mul_one]

theorem spectrum_diagOp (h : IsONB ψ) (d : ι → ℝ) : spectrum ℝ (diagOp ψ d) = Set.range d := by
  ext x
  rw [spectrum.mem_iff]
  have h1 : algebraMap ℝ (Matrix n n ℂ) x - diagOp ψ d = diagOp ψ (fun S => x - d S) := by
    have h2 : algebraMap ℝ (Matrix n n ℂ) x = diagOp ψ (fun _ => x) := by
      refine h.eq_diagOp fun S => ?_
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    refine h.eq_diagOp fun S => ?_
    rw [h2, Matrix.sub_mulVec, h.diagOp_apply, h.diagOp_apply, ← sub_smul]
    push_cast
    rfl
  rw [h1]
  constructor
  · intro hx
    by_contra hcon
    refine hx ?_
    have hne : ∀ S, x - d S ≠ 0 := fun S hS => hcon ⟨S, by linarith⟩
    refine IsUnit.of_mul_eq_one (diagOp ψ fun S => (x - d S)⁻¹) ?_
    rw [h.diagOp_mul, ← h.diagOp_one]
    congr 1
    funext S
    exact mul_inv_cancel₀ (hne S)
  · rintro ⟨S, rfl⟩ hu
    have h3 : diagOp ψ (fun T => d S - d T) *ᵥ ψ S = 0 := by rw [h.diagOp_apply, sub_self, Complex.ofReal_zero, zero_smul]
    have h4 : ψ S = 0 := by
      obtain ⟨u, hu⟩ := hu
      have : (↑u⁻¹ : Matrix n n ℂ) *ᵥ ((↑u : Matrix n n ℂ) *ᵥ ψ S) = ψ S := by
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      rw [← this, hu, h3, Matrix.mulVec_zero]
    have h5 := h.orth S S
    rw [ite_eq_left rfl, h4, dotProduct_zero] at h5
    exact zero_ne_one h5

/-- Functions of a diagonal operator. -/
theorem cfc_diagOp (h : IsONB ψ) (f : ℝ → ℝ) (d : ι → ℝ) : cfc f (diagOp ψ d) = diagOp ψ (fun S => f (d S)) := by
  classical
  set s : Finset ℝ := univ.image d with hs
  set p : Polynomial ℝ := Lagrange.interpolate s id f with hp
  have hpf : ∀ S, p.eval (d S) = f (d S) := fun S =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (mem_image_of_mem d (mem_univ S))
  have hsa : IsSelfAdjoint (diagOp ψ d) := diagOp_isHermitian ψ d
  have h1 : cfc f (diagOp ψ d) = cfc p.eval (diagOp ψ d) := by
    refine cfc_congr fun x hx => ?_
    rw [h.spectrum_diagOp] at hx
    obtain ⟨S, rfl⟩ := hx
    exact (hpf S).symm
  rw [h1, cfc_polynomial p (diagOp ψ d)]
  have h2 : ∀ q : Polynomial ℝ, Polynomial.aeval (diagOp ψ d) q = diagOp ψ (fun S => q.eval (d S)) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add, hq, hr, diagOp_add]; simp only [Polynomial.eval_add]
    | monomial k a =>
      rw [Polynomial.aeval_monomial]
      have h3 : ∀ k : ℕ, diagOp ψ d ^ k = diagOp ψ (fun S => d S ^ k) := by
        intro k
        induction k with
        | zero => simp only [pow_zero]; exact h.diagOp_one.symm
        | succ k ih => rw [pow_succ, ih, h.diagOp_mul]; simp only [pow_succ]
      rw [h3, Algebra.algebraMap_eq_smul_one, smul_one_mul]
      have h4 := diagOp_smul ψ a (fun S => d S ^ k)
      simp only [Polynomial.eval_monomial]
      rw [← h4]
      ext x y
      simp [Matrix.smul_apply]
  rw [h2]
  congr 1
  funext S
  exact hpf S

/-- Two diagonalizations of the same operator have the same eigenvalues with the same multiplicities. -/
theorem sum_eq (h : IsONB ψ) {φ : κ → n → ℂ} (h' : IsONB φ) {d : ι → ℝ} {d' : κ → ℝ} (hd : diagOp ψ d = diagOp φ d') (f : ℝ → ℝ) :
    ∑ S, f (d S) = ∑ T, f (d' T) := by
  have h1 := congrArg Matrix.trace (congrArg (cfc f) hd)
  rw [h.cfc_diagOp, h'.cfc_diagOp, h.trace_eq, h'.trace_eq] at h1
  exact Complex.ofReal_injective h1

/-- An orthonormal family with as many vectors as the dimension is a basis. -/
theorem of_orth (hcard : Fintype.card ι = Fintype.card n) (h : ∀ S T, star (ψ S) ⬝ᵥ ψ T = if S = T then 1 else 0) : IsONB ψ := by
  refine ⟨h, fun v => ?_⟩
  have e : n ≃ ι := (Fintype.equivOfCardEq hcard).symm
  set U : Matrix n n ℂ := Matrix.of fun a b => star (ψ (e a) b) with hU
  have h1 : U * Uᴴ = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have := h (e a) (e b)
    simp only [dotProduct, Pi.star_apply, e.injective.eq_iff] at this
    simpa [hU, Matrix.conjTranspose_apply] using this
  have h2 : Uᴴ * U = 1 := mul_eq_one_comm.mp h1
  have h3 : Uᴴ *ᵥ (U *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
  conv_lhs => rw [← h3]
  rw [← e.sum_comp]
  funext b
  simp only [Matrix.mulVec, dotProduct, hU, Matrix.conjTranspose_apply, Matrix.of_apply, star_star, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply]
  exact sum_congr rfl fun a _ => mul_comm _ _

/-- **Comparison of sorted eigenvalues.** If the form of one operator is at most the form of another one, then its eigenvalues in
decreasing order are at most those of the other one. -/
theorem le_of_form_le {K : ℕ} {φ χ : Fin K → n → ℂ} (hφ : IsONB φ) (hχ : IsONB χ) {s t : Fin K → ℝ} (hs : Antitone s) (ht : Antitone t)
    (hle : ∀ v, (star v ⬝ᵥ (diagOp φ s *ᵥ v)).re ≤ (star v ⬝ᵥ (diagOp χ t *ᵥ v)).re) (i : Fin K) : s i ≤ t i := by
  -- a vector in the span of `φ 0, …, φ i` that is orthogonal to `χ 0, …, χ (i - 1)`
  let L : (Finset.Iic i → ℂ) →ₗ[ℂ] (Finset.Iio i → ℂ) :=
    { toFun := fun a k => star (χ k) ⬝ᵥ (∑ j, a j • φ j)
      map_add' := fun a b => by
        funext k
        simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add]
      map_smul' := fun c a => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, dotProduct_smul, RingHom.id_apply] }
  have hker : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, Fin.card_Iic,
      Fin.card_Iio]
    omega
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  set v : n → ℂ := ∑ j : Finset.Iic i, a j • φ j with hv
  have hcφ : ∀ k : Fin K, star (φ k) ⬝ᵥ v = if h : k ∈ Finset.Iic i then a ⟨k, h⟩ else 0 := by
    intro k
    rw [hv, dotProduct_sum]
    simp only [dotProduct_smul, hφ.orth, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        rw [ite_eq_right]
        rintro rfl
        exact hb rfl
      · simp
    · refine sum_eq_zero fun b _ => ?_
      rw [ite_eq_right]
      rintro rfl
      exact hk b.2
  have hcχ : ∀ k : Fin K, k < i → star (χ k) ⬝ᵥ v = 0 := fun k hk => congrFun (LinearMap.mem_ker.1 ha) ⟨k, Finset.mem_Iio.2 hk⟩
  have hpos : 0 < ∑ x, ‖v x‖ ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha0
    rw [hφ.normSq_eq]
    refine sum_pos' (fun k _ => by positivity) ⟨j.1, mem_univ _, ?_⟩
    rw [hcφ, dite_eq_left j.2]
    have : a j ≠ 0 := hj
    positivity
  have h1 : s i * ∑ x, ‖v x‖ ^ 2 ≤ (star v ⬝ᵥ (diagOp φ s *ᵥ v)).re := by
    rw [hφ.form_eq, hφ.normSq_eq, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [hcφ]
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_right (hs (Finset.mem_Iic.1 hk)) (by positivity)
    · simp
  have h2 : (star v ⬝ᵥ (diagOp χ t *ᵥ v)).re ≤ t i * ∑ x, ‖v x‖ ^ 2 := by
    rw [hχ.form_eq, hχ.normSq_eq, mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k < i
    · rw [hcχ k hk]; simp
    · exact mul_le_mul_of_nonneg_right (ht (not_lt.1 hk)) (by positivity)
  exact le_of_mul_le_mul_right (h1.trans ((hle v).trans h2)) hpos

/-- The vectors with coordinates only in `J`, orthogonal to one more vector `w`: the dimension is at least `|J| - 1`. -/
theorem card_le_finrank (hcard : Fintype.card ι = Fintype.card n) (J : Finset ι) (w : n → ℂ) :
    ∃ F : Submodule ℂ (n → ℂ), J.card ≤ Module.finrank ℂ F + 1 ∧
      ∀ v ∈ F, star w ⬝ᵥ v = 0 ∧ ∀ S, S ∉ J → star (ψ S) ⬝ᵥ v = 0 := by
  let L : (n → ℂ) →ₗ[ℂ] ((Jᶜ : Finset ι) → ℂ) × ℂ :=
    { toFun := fun v => (fun S => star (ψ S) ⬝ᵥ v, star w ⬝ᵥ v)
      map_add' := fun a b => by ext <;> simp [dotProduct_add]
      map_smul' := fun c a => by ext <;> simp [dotProduct_smul] }
  refine ⟨LinearMap.ker L, ?_, fun v hv => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (((Jᶜ : Finset ι) → ℂ) × ℂ) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self, Fintype.card_coe, card_compl] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have h3 : J.card ≤ Fintype.card ι := card_le_univ J
    omega
  · have h1 : L v = 0 := LinearMap.mem_ker.1 hv
    exact ⟨congrArg Prod.snd h1, fun S hS => congrFun (congrArg Prod.fst h1) ⟨S, Finset.mem_compl.2 hS⟩⟩

end IsONB

end IsingParticleCounting
