-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.StripDiag

@[expose] public section

/-!
# Localization in the energy for one vector: tools

A real function `f` on the finite set `n` acts on `n → ℂ` by multiplication. `quad f v = ∑ f |v|²`, `cross f v w` is its polar form.
The scalar inequalities for the energies are at the end.
-/

namespace IsingParticleCounting

open Matrix Finset

namespace IMS

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- `∑ |v|²`. -/
noncomputable def mass (v : n → ℂ) : ℝ := ∑ x, ‖v x‖ ^ 2

/-- `∑ f |v|²`. -/
noncomputable def quad (f : n → ℝ) (v : n → ℂ) : ℝ := ∑ x, f x * ‖v x‖ ^ 2

/-- `Re ∑ f v̄ w`. -/
def cross (f : n → ℝ) (v w : n → ℂ) : ℝ := ∑ x, f x * (star (v x) * w x).re

/-- The product of a real function and a vector. -/
def mulf (f : n → ℝ) (v : n → ℂ) : n → ℂ := fun x => (f x : ℂ) * v x

/-- The coordinate of `v`. -/
def co (ψ : ι → n → ℂ) (S : ι) (v : n → ℂ) : ℂ := star (ψ S) ⬝ᵥ v

theorem mass_nonneg (v : n → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => by positivity

theorem norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

theorem quad_add (f : n → ℝ) (v w : n → ℂ) : quad f (v + w) = quad f v + quad f w + 2 * cross f v w := by
  simp only [quad, cross, Pi.add_apply, norm_add_sq', mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem cross_add_right (f : n → ℝ) (v w w' : n → ℂ) : cross f v (w + w') = cross f v w + cross f v w' := by
  simp only [cross, Pi.add_apply, mul_add, Complex.add_re, sum_add_distrib]

theorem cross_comm (f : n → ℝ) (v w : n → ℂ) : cross f v w = cross f w v := by
  refine sum_congr rfl fun x _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem quad_add_fun (f g : n → ℝ) (v : n → ℂ) : quad (fun x => f x + g x) v = quad f v + quad g v := by
  simp only [quad, add_mul, sum_add_distrib]

theorem cross_add_fun (f g : n → ℝ) (v w : n → ℂ) : cross (fun x => f x + g x) v w = cross f v w + cross g v w := by
  simp only [cross, add_mul, sum_add_distrib]

theorem quad_abs_le {f : n → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) (v : n → ℂ) : |quad f v| ≤ b * mass v := by
  rw [quad, mass, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v x‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (hf x) (by positivity)

theorem two_cross_abs_le {f : n → ℝ} {b t : ℝ} (hf : ∀ x, |f x| ≤ b) (ht : 0 < t) (v w : n → ℂ) :
    2 * |cross f v w| ≤ b * (t * mass v + t⁻¹ * mass w) := by
  rw [cross, mass, mass, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) zero_le_two).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h1 : |(star (v x) * w x).re| ≤ ‖v x‖ * ‖w x‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  have h2 : 2 * (‖v x‖ * ‖w x‖) ≤ t * ‖v x‖ ^ 2 + t⁻¹ * ‖w x‖ ^ 2 := by
    have h3 : 0 ≤ t⁻¹ * (t * ‖v x‖ - ‖w x‖) ^ 2 := by positivity
    have h4 : t⁻¹ * (t * ‖v x‖ - ‖w x‖) ^ 2 = t * ‖v x‖ ^ 2 + t⁻¹ * ‖w x‖ ^ 2 - 2 * (‖v x‖ * ‖w x‖) := by
      field_simp
      ring
    linarith
  have hb : 0 ≤ b := (abs_nonneg _).trans (hf x)
  rw [abs_mul]
  calc 2 * (|f x| * |(star (v x) * w x).re|) ≤ 2 * (b * (‖v x‖ * ‖w x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hf x) h1 (abs_nonneg _) hb) zero_le_two
    _ = b * (2 * (‖v x‖ * ‖w x‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hb

section Basis
variable {ψ : ι → n → ℂ} (h : IsONB ψ)
include h

theorem mass_eq (v : n → ℂ) : mass v = ∑ S, ‖co ψ S v‖ ^ 2 := h.normSq_eq v

theorem cross_eq (f : n → ℝ) (v w : n → ℂ) : cross f v w = ∑ S, (star (co ψ S v) * co ψ S (mulf f w)).re := by
  have h1 := h.dot_eq v (mulf f w)
  have h2 : cross f v w = (star v ⬝ᵥ mulf f w).re := by
    rw [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mulf, Pi.star_apply, mul_left_comm, Complex.re_ofReal_mul]
  rw [h2, h1, Complex.re_sum]
  rfl

theorem co_diag (d : ι → ℝ) (v : n → ℂ) (S : ι) : co ψ S (diagOp ψ d *ᵥ v) = (d S : ℂ) * co ψ S v := h.coord_diagOp d v S

theorem norm_co_diag (d : ι → ℝ) (v : n → ℂ) (S : ι) : ‖co ψ S (diagOp ψ d *ᵥ v)‖ ^ 2 = d S ^ 2 * ‖co ψ S v‖ ^ 2 := by
  rw [co_diag h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem mass_diag (d : ι → ℝ) (v : n → ℂ) : mass (diagOp ψ d *ᵥ v) = ∑ S, d S ^ 2 * ‖co ψ S v‖ ^ 2 := by
  rw [mass_eq h]
  exact sum_congr rfl fun S _ => norm_co_diag h d v S

theorem mass_diag_le {d : ι → ℝ} {b : ℝ} (hd : ∀ S, d S ^ 2 ≤ b) (v : n → ℂ) : mass (diagOp ψ d *ᵥ v) ≤ b * mass v := by
  rw [mass_diag h, mass_eq h, mul_sum]
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (hd S) (by positivity)

theorem diag_congr {d d' : ι → ℝ} {v : n → ℂ} (hd : ∀ S, co ψ S v ≠ 0 → d S = d' S) : diagOp ψ d *ᵥ v = diagOp ψ d' *ᵥ v := by
  refine h.ext_coord fun S => ?_
  rw [h.coord_diagOp, h.coord_diagOp]
  by_cases hS : co ψ S v = 0
  · rw [show star (ψ S) ⬝ᵥ v = 0 from hS, mul_zero, mul_zero]
  · rw [hd S hS]

theorem diag_add (d d' : ι → ℝ) (v : n → ℂ) : diagOp ψ (fun S => d S + d' S) *ᵥ v = diagOp ψ d *ᵥ v + diagOp ψ d' *ᵥ v := by
  rw [← diagOp_add, Matrix.add_mulVec]

theorem diag_diag (d d' : ι → ℝ) (v : n → ℂ) : diagOp ψ d *ᵥ (diagOp ψ d' *ᵥ v) = diagOp ψ (fun S => d S * d' S) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, h.diagOp_mul]

end Basis

/-! ### Scalar inequalities -/

/-- The high energies keep the energy `1.05 m` and a part `0.1 (1 - e^{-E/(2R)})` for the cross terms. -/
theorem headroom {m R k E : ℝ} (hm : 1 ≤ m) (hR : 200 * m ≤ R) (hk0 : 0 ≤ k) (hk : k ≤ 0.005 * m) (hE : 1.2 * m ≤ E) :
    Real.exp (k / R) * Real.exp (-(19 / 20 * E / R)) ≤ 1 - 1.05 * m / R - 0.1 * (1 - Real.exp (-E / (2 * R))) := by
  have hR0 : 0 < R := by linarith
  set x := E / R with hx
  set y := m / R with hy
  have hy0 : 0 < y := div_pos (by linarith) hR0
  have hy1 : y ≤ 1 / 200 := by rw [hy, div_le_iff₀ hR0]; linarith
  have hxy : 1.2 * y ≤ x := by rw [hx, hy, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hE hR0.le
  have hky : k / R ≤ 0.005 * y := by rw [hy, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hk hR0.le
  have hky0 : 0 ≤ k / R := div_nonneg hk0 hR0.le
  have e1 : -(19 / 20 * E / R) = -(19 / 20 * x) := by rw [hx]; ring
  have e2 : -E / (2 * R) = -(x / 2) := by rw [hx]; field_simp
  have e3 : 1.05 * m / R = 1.05 * y := by rw [hy]; ring
  rw [e1, e2, e3, ← Real.exp_add]
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by have := Real.add_one_le_exp (-(x / 2)); linarith
  have h1' : 0 < Real.exp (-(x / 2)) := Real.exp_pos _
  rcases le_total x 1 with hx1 | hx1
  · have h10 : Real.exp (k / R + -(19 / 20 * x)) ≤ 1 - (19 / 20 * x - k / R) + (19 / 20 * x) ^ 2 / 2 := by
      have h4 : 0 < 1 + (19 / 20 * x - k / R) + (19 / 20 * x - k / R) ^ 2 / 2 := by
        have : 0 ≤ 19 / 20 * x - k / R := by linarith
        positivity
      have h5 : 1 + (19 / 20 * x - k / R) + (19 / 20 * x - k / R) ^ 2 / 2 ≤ Real.exp (19 / 20 * x - k / R) :=
        Real.quadratic_le_exp_of_nonneg (by linarith)
      have h6 : Real.exp (k / R + -(19 / 20 * x)) = (Real.exp (19 / 20 * x - k / R))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      have h7 : Real.exp (k / R + -(19 / 20 * x)) ≤ (1 + (19 / 20 * x - k / R) + (19 / 20 * x - k / R) ^ 2 / 2)⁻¹ := by
        rw [h6]; exact inv_anti₀ h4 h5
      set s := 19 / 20 * x - k / R with hs
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 19 / 20 * x := by linarith
      have h8 : (1 + s + s ^ 2 / 2)⁻¹ ≤ 1 - s + s ^ 2 / 2 := by
        rw [inv_le_iff_one_le_mul₀ h4]
        nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
      have h9 : s ^ 2 ≤ (19 / 20 * x) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      linarith
    have h11 : 1.055 * y ≤ 0.9 * x - (19 / 20 * x) ^ 2 / 2 := by
      rcases le_total x (1 / 20) with hx2 | hx2 <;> nlinarith
    linarith
  · have h2 : Real.exp (k / R + -(19 / 20 * x)) ≤ Real.exp (-(9 / 10)) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(9 / 10)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.quadratic_le_exp_of_nonneg (x := 9 / 10) (by norm_num)
      norm_num at this ⊢
      linarith
    nlinarith

/-- The kernel of the discrete resolvent in the Young inequality: `e^{-E/R} / (R (1 - e^{-E/(2R)}))`. -/
noncomputable def ker (R E : ℝ) : ℝ := Real.exp (-E / R) / (R * (1 - Real.exp (-E / (2 * R))))

theorem ker_facts {R E : ℝ} (hR : 0 < R) (hE : 0 < E) :
    0 < 1 - Real.exp (-E / (2 * R)) ∧ Real.exp (-E / R) = Real.exp (-E / (2 * R)) ^ 2 := by
  constructor
  · have : Real.exp (-E / (2 * R)) < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by linarith) (by positivity))
    linarith
  · rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp

theorem ker_nonneg {R E : ℝ} (hR : 0 < R) (hE : 0 < E) : 0 ≤ ker R E := by
  have := (ker_facts hR hE).1
  unfold ker
  positivity

theorem ker_le_resolvent {R E : ℝ} (hR : 0 < R) (hE : 0 < E) :
    ker R E ≤ 2 / R * ∑' k : ℕ, Real.exp (-((k + 1) * E / R)) := by
  obtain ⟨h1, h2⟩ := ker_facts hR hE
  set q := Real.exp (-E / (2 * R)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq2 : q ^ 2 < 1 := by nlinarith
  have h3 : ∀ k : ℕ, Real.exp (-((k + 1) * E / R)) = q ^ 2 * (q ^ 2) ^ k := by
    intro k
    rw [← h2, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [tsum_congr h3, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq2, ker, h2]
  have h4 : 0 < 1 - q ^ 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
  have h5 : 2 * (q ^ 2 * (1 - q ^ 2)⁻¹) * (R * (1 - q)) = q ^ 2 * R * (2 / (1 + q)) := by
    have : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [this]
    field_simp
  rw [h5]
  have h6 : 1 ≤ 2 / (1 + q) := by rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith [mul_pos (pow_pos hq0 2) hR]

theorem ker_le_inv {R E : ℝ} (hR : 0 < R) (hE : 0 < E) : ker R E ≤ 2 / E := by
  obtain ⟨h1, h2⟩ := ker_facts hR hE
  set q := Real.exp (-E / (2 * R)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h3 : E / (2 * R) * q ≤ 1 - q := by
    have h4 := Real.add_one_le_exp (E / (2 * R))
    have h5 : Real.exp (E / (2 * R)) * q = 1 := by rw [hq, ← Real.exp_add]; simp [neg_div]
    nlinarith
  rw [ker, h2, div_le_div_iff₀ (by positivity) hE]
  have h6 : E * q ≤ 2 * R * (1 - q) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * R)
    calc E * q = 2 * R * (E / (2 * R) * q) := by field_simp
      _ ≤ _ := this
  have h7 : q ^ 2 * E ≤ E * q := by nlinarith [mul_pos hE hq0]
  linarith

/-- Young's inequality for one coordinate of a cross term. -/
theorem young {R E u : ℝ} (hR : 0 < R) (hE : 0 < E) (a w : ℂ) :
    2 * (u / R) * (star ((Real.exp (-E / (2 * R)) : ℂ) * a) * w).re ≤
      0.05 * ((1 - Real.exp (-E / (2 * R))) * ‖a‖ ^ 2) + u ^ 2 / (0.05 * R) * (ker R E * ‖w‖ ^ 2) := by
  obtain ⟨h1, h2⟩ := ker_facts hR hE
  rw [ker, h2]
  set q := Real.exp (-E / (2 * R)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have h4 : |(star ((q : ℂ) * a) * w).re| ≤ q * (‖a‖ * ‖w‖) := by
    refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, mul_assoc]
  have h5 : 2 * (u / R) * (star ((q : ℂ) * a) * w).re ≤ 2 * (|u| / R) * (q * (‖a‖ * ‖w‖)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_div, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  refine h5.trans ?_
  have h6 : 0 ≤ (0.05 * (1 - q) * ‖a‖ - |u| / R * q * ‖w‖) ^ 2 / (0.05 * (1 - q)) := by positivity
  have h7 : (0.05 * (1 - q) * ‖a‖ - |u| / R * q * ‖w‖) ^ 2 / (0.05 * (1 - q)) =
      0.05 * ((1 - q) * ‖a‖ ^ 2) + |u| ^ 2 / (0.05 * R) * (q ^ 2 / (R * (1 - q)) * ‖w‖ ^ 2) - 2 * (|u| / R) * (q * (‖a‖ * ‖w‖)) := by
    field_simp
    ring
  rw [sq_abs] at h7
  linarith

end IMS

end IsingParticleCounting
