-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Exponentially decaying Lipschitz functions on the half line

The space `halfLineFun` of functions that vanish at `0`, decay exponentially on `[0, ∞)` and whose
difference quotients decay exponentially. On this space we define the form `∫ f g` and the energy
form `∫ (f' g' + κ³ x f g)`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- `f` vanishes at `0`, and `f` and its difference quotients on `[0, ∞)` decay like
`C exp(-r x)`. -/
structure IsHalfLineFun (f : ℝ → ℝ) (C r : ℝ) : Prop where
  zero : f 0 = 0
  C_nonneg : 0 ≤ C
  r_pos : 0 < r
  bound : ∀ x, 0 ≤ x → |f x| ≤ C * Real.exp (-(r * x))
  slope : ∀ x y, 0 ≤ x → x ≤ y → |f y - f x| ≤ C * Real.exp (-(r * x)) * (y - x)

/-- The space of exponentially decaying Lipschitz functions on the half line that vanish at `0`. -/
def halfLineFun : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ C r, IsHalfLineFun f C r}
  zero_mem' := ⟨0, 1, by constructor <;> simp⟩
  add_mem' := by
    rintro f g ⟨C, r, hf⟩ ⟨D, s, hg⟩
    have hm : 0 < min r s := lt_min hf.r_pos hg.r_pos
    have hexp1 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(r * x)) ≤ Real.exp (-(min r s * x)) := fun x hx =>
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hx))
    have hexp2 : ∀ x : ℝ, 0 ≤ x → Real.exp (-(s * x)) ≤ Real.exp (-(min r s * x)) := fun x hx =>
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hx))
    refine ⟨C + D, min r s, by simp [hf.zero, hg.zero], add_nonneg hf.C_nonneg hg.C_nonneg, hm,
      fun x hx => ?_, fun x y hx hxy => ?_⟩
    · calc |(f + g) x| ≤ |f x| + |g x| := abs_add_le _ _
        _ ≤ C * Real.exp (-(min r s * x)) + D * Real.exp (-(min r s * x)) :=
          add_le_add ((hf.bound x hx).trans (mul_le_mul_of_nonneg_left (hexp1 x hx) hf.C_nonneg))
            ((hg.bound x hx).trans (mul_le_mul_of_nonneg_left (hexp2 x hx) hg.C_nonneg))
        _ = _ := by ring
    · have hd : 0 ≤ y - x := by linarith
      calc |(f + g) y - (f + g) x| = |(f y - f x) + (g y - g x)| := by
            simp only [Pi.add_apply]; ring_nf
        _ ≤ |f y - f x| + |g y - g x| := abs_add_le _ _
        _ ≤ C * Real.exp (-(min r s * x)) * (y - x) + D * Real.exp (-(min r s * x)) * (y - x) :=
          add_le_add
            ((hf.slope x y hx hxy).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp1 x hx) hf.C_nonneg) hd))
            ((hg.slope x y hx hxy).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hexp2 x hx) hg.C_nonneg) hd))
        _ = _ := by ring
  smul_mem' := by
    rintro c f ⟨C, r, hf⟩
    refine ⟨|c| * C, r, by simp [hf.zero], mul_nonneg (abs_nonneg _) hf.C_nonneg, hf.r_pos,
      fun x hx => ?_, fun x y hx hxy => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.bound x hx) (abs_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_assoc]
      have := hf.slope x y hx hxy
      rw [mul_assoc] at this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

namespace IsHalfLineFun

variable {f g : ℝ → ℝ} {C r D s : ℝ}

theorem lipschitzOnWith (hf : IsHalfLineFun f C r) :
    LipschitzOnWith (Real.toNNReal C) f (Ici 0) := by
  have key : ∀ x y, 0 ≤ x → x ≤ y → |f y - f x| ≤ C * (y - x) := fun x y hx hxy => by
    refine (hf.slope x y hx hxy).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    refine mul_le_of_le_one_right hf.C_nonneg (Real.exp_le_one_iff.mpr ?_)
    have := mul_nonneg hf.r_pos.le hx
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hf.C_nonneg]
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]
    exact key x y hx h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact key y x hy h

theorem continuousOn (hf : IsHalfLineFun f C r) : ContinuousOn f (Ici 0) :=
  hf.lipschitzOnWith.continuousOn

theorem aestronglyMeasurable (hf : IsHalfLineFun f C r) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
  (hf.continuousOn.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

theorem ae_differentiableAt (hf : IsHalfLineFun f C r) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), DifferentiableAt ℝ f x := by
  have h := (hf.lipschitzOnWith.mono Ioi_subset_Ici_self).ae_differentiableWithinAt_real
    measurableSet_Ioi
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  exact hx.differentiableAt (Ioi_mem_nhds hx0)

theorem abs_deriv_le (hf : IsHalfLineFun f C r) {x : ℝ} (hx : 0 < x) :
    |deriv f x| ≤ C * Real.exp r * Real.exp (-(r * x)) := by
  rw [← Real.norm_eq_abs]
  refine norm_deriv_le_of_lip' (by have := hf.C_nonneg; positivity) ?_
  filter_upwards [Ioo_mem_nhds (show max (x - 1) 0 < x from max_lt (by linarith) hx)
    (show x < x + 1 by linarith)] with y hy
  have hy0 : 0 < y := (le_max_right _ _).trans_lt hy.1
  have hy1 : x - 1 < y := (le_max_left _ _).trans_lt hy.1
  have hexp : ∀ w, x - 1 ≤ w → C * Real.exp (-(r * w)) ≤ C * Real.exp r * Real.exp (-(r * x)) := by
    intro w hw
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.C_nonneg
    nlinarith [hf.r_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ y - x)]
    exact (hf.slope x y hx.le h).trans
      (mul_le_mul_of_nonneg_right (hexp x (by linarith)) (by linarith))
  · rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (by linarith : 0 ≤ x - y)]
    exact (hf.slope y x hy0.le h).trans
      (mul_le_mul_of_nonneg_right (hexp y hy1.le) (by linarith))

end IsHalfLineFun

/-- A measurable function that is bounded by `C exp(-r x)` is integrable on the half line. -/
theorem integrableOn_of_abs_le_exp {h : ℝ → ℝ} {C r : ℝ} (hr : 0 < r)
    (hm : AEStronglyMeasurable h (volume.restrict (Ioi 0)))
    (hb : ∀ x, 0 < x → |h x| ≤ C * Real.exp (-(r * x))) : IntegrableOn h (Ioi 0) := by
  have h1 : IntegrableOn (fun x : ℝ => C * Real.exp (-(r * x))) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 hr).const_mul C
    simp only [neg_mul] at this
    exact this
  refine Integrable.mono' h1 hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hb x hx

namespace IsHalfLineFun

variable {f g : ℝ → ℝ} {C r D s : ℝ}

theorem abs_le (hf : IsHalfLineFun f C r) {x : ℝ} (hx : 0 ≤ x) : |f x| ≤ C := by
  refine (hf.bound x hx).trans (mul_le_of_le_one_right hf.C_nonneg (Real.exp_le_one_iff.mpr ?_))
  have := mul_nonneg hf.r_pos.le hx
  linarith

theorem integrableOn (hf : IsHalfLineFun f C r) : IntegrableOn f (Ioi 0) :=
  integrableOn_of_abs_le_exp hf.r_pos hf.aestronglyMeasurable fun x hx => hf.bound x hx.le

theorem integrableOn_mul (hf : IsHalfLineFun f C r) (hg : IsHalfLineFun g D s) :
    IntegrableOn (fun x => f x * g x) (Ioi 0) := by
  refine integrableOn_of_abs_le_exp (C := C * D) hf.r_pos
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) fun x hx => ?_
  rw [abs_mul]
  calc |f x| * |g x| ≤ (C * Real.exp (-(r * x))) * D :=
        mul_le_mul (hf.bound x hx.le) (hg.abs_le hx.le) (abs_nonneg _)
          (mul_nonneg hf.C_nonneg (Real.exp_pos _).le)
    _ = _ := by ring

theorem integrableOn_id_mul_mul (hf : IsHalfLineFun f C r) (hg : IsHalfLineFun g D s) :
    IntegrableOn (fun x => x * (f x * g x)) (Ioi 0) := by
  refine integrableOn_of_abs_le_exp (C := C * (D / s)) hf.r_pos
    (measurable_id.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)) fun x hx => ?_
  have h1 : x * |g x| ≤ D / s := by
    have h2 : s * x ≤ Real.exp (s * x) := by linarith [Real.add_one_le_exp (s * x)]
    have h3 : s * x * Real.exp (-(s * x)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h2
    rw [le_div_iff₀ hg.r_pos]
    calc x * |g x| * s ≤ x * (D * Real.exp (-(s * x))) * s := by
          have := hg.bound x hx.le
          have := hg.r_pos
          gcongr
      _ = D * (s * x * Real.exp (-(s * x))) := by ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left h3 hg.C_nonneg
      _ = D := mul_one _
  rw [abs_mul, abs_mul, abs_of_pos hx]
  calc x * (|f x| * |g x|) = |f x| * (x * |g x|) := by ring
    _ ≤ (C * Real.exp (-(r * x))) * (D / s) :=
        mul_le_mul (hf.bound x hx.le) h1 (by positivity)
          (mul_nonneg hf.C_nonneg (Real.exp_pos _).le)
    _ = _ := by ring

theorem integrableOn_deriv_mul_deriv (hf : IsHalfLineFun f C r) (hg : IsHalfLineFun g D s) :
    IntegrableOn (fun x => deriv f x * deriv g x) (Ioi 0) := by
  refine integrableOn_of_abs_le_exp (C := C * Real.exp r * (D * Real.exp s)) hf.r_pos
    ((measurable_deriv f).mul (measurable_deriv g)).aestronglyMeasurable fun x hx => ?_
  have h1 : |deriv g x| ≤ D * Real.exp s := by
    refine (hg.abs_deriv_le hx).trans (mul_le_of_le_one_right
      (mul_nonneg hg.C_nonneg (Real.exp_pos _).le) (Real.exp_le_one_iff.mpr ?_))
    have := mul_pos hg.r_pos hx
    linarith
  rw [abs_mul]
  calc |deriv f x| * |deriv g x|
      ≤ (C * Real.exp r * Real.exp (-(r * x))) * (D * Real.exp s) :=
        mul_le_mul (hf.abs_deriv_le hx) h1 (abs_nonneg _) (mul_nonneg
          (mul_nonneg hf.C_nonneg (Real.exp_pos _).le) (Real.exp_pos _).le)
    _ = _ := by ring

theorem integrableOn_energy (κ : ℝ) (hf : IsHalfLineFun f C r) (hg : IsHalfLineFun g D s) :
    IntegrableOn (fun x => deriv f x * deriv g x + κ ^ 3 * (x * (f x * g x))) (Ioi 0) :=
  (hf.integrableOn_deriv_mul_deriv hg).add ((hf.integrableOn_id_mul_mul hg).const_mul _)

end IsHalfLineFun

/-- The form `∫₀^∞ f g`. -/
noncomputable def halfB : halfLineFun →ₗ[ℝ] halfLineFun →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∫ x in Ioi (0 : ℝ), f.1 x * g.1 x)
    (by
      rintro ⟨f, C, r, hf⟩ ⟨g, D, s, hg⟩ ⟨h, F, t, hh⟩
      rw [← integral_add (hf.integrableOn_mul hh) (hg.integrableOn_mul hh)]
      simp only [Submodule.coe_add, Pi.add_apply, add_mul])
    (by
      rintro c ⟨f, C, r, hf⟩ ⟨g, D, s, hg⟩
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc])
    (by
      rintro ⟨f, C, r, hf⟩ ⟨g, D, s, hg⟩ ⟨h, F, t, hh⟩
      rw [← integral_add (hf.integrableOn_mul hg) (hf.integrableOn_mul hh)]
      simp only [Submodule.coe_add, Pi.add_apply, mul_add])
    (by
      rintro c ⟨f, C, r, hf⟩ ⟨g, D, s, hg⟩
      rw [smul_eq_mul, ← integral_const_mul]
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm])

theorem halfB_apply (f g : halfLineFun) :
    halfB f g = ∫ x in Ioi (0 : ℝ), f.1 x * g.1 x := rfl

theorem energy_add_left (κ : ℝ) (f g h : halfLineFun) :
    ∫ x in Ioi (0 : ℝ), (deriv (f + g).1 x * deriv h.1 x + κ ^ 3 * (x * ((f + g).1 x * h.1 x))) =
      (∫ x in Ioi (0 : ℝ), (deriv f.1 x * deriv h.1 x + κ ^ 3 * (x * (f.1 x * h.1 x)))) +
        ∫ x in Ioi (0 : ℝ), (deriv g.1 x * deriv h.1 x + κ ^ 3 * (x * (g.1 x * h.1 x))) := by
  obtain ⟨f, C, r, hf⟩ := f
  obtain ⟨g, D, s, hg⟩ := g
  obtain ⟨h, F, t, hh⟩ := h
  rw [← integral_add (hf.integrableOn_energy κ hh) (hg.integrableOn_energy κ hh)]
  refine integral_congr_ae ?_
  filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with x hx hx'
  simp only [Submodule.coe_add, Pi.add_apply, deriv_add hx hx']
  ring

theorem energy_smul_left (κ c : ℝ) (f g : halfLineFun) :
    ∫ x in Ioi (0 : ℝ), (deriv (c • f).1 x * deriv g.1 x + κ ^ 3 * (x * ((c • f).1 x * g.1 x))) =
      c * ∫ x in Ioi (0 : ℝ), (deriv f.1 x * deriv g.1 x + κ ^ 3 * (x * (f.1 x * g.1 x))) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : deriv (c • f.1) x = c * deriv f.1 x := deriv_const_mul_field c
  simp only [Submodule.coe_smul, h1, Pi.smul_apply, smul_eq_mul]
  ring

theorem energy_comm (κ : ℝ) (f g : halfLineFun) :
    ∫ x in Ioi (0 : ℝ), (deriv f.1 x * deriv g.1 x + κ ^ 3 * (x * (f.1 x * g.1 x))) =
      ∫ x in Ioi (0 : ℝ), (deriv g.1 x * deriv f.1 x + κ ^ 3 * (x * (g.1 x * f.1 x))) := by
  simp only [mul_comm]

/-- The energy form `∫₀^∞ (f' g' + κ³ x f g)`. -/
noncomputable def halfQ (κ : ℝ) : halfLineFun →ₗ[ℝ] halfLineFun →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun f g => ∫ x in Ioi (0 : ℝ), (deriv f.1 x * deriv g.1 x + κ ^ 3 * (x * (f.1 x * g.1 x))))
    (energy_add_left κ)
    (energy_smul_left κ)
    (fun f g h => by
      rw [energy_comm κ f, energy_add_left, energy_comm κ g, energy_comm κ h])
    (fun c f g => by
      rw [energy_comm κ f, energy_smul_left, energy_comm κ g, smul_eq_mul])

theorem halfQ_apply (κ : ℝ) (f g : halfLineFun) :
    halfQ κ f g =
      ∫ x in Ioi (0 : ℝ), (deriv f.1 x * deriv g.1 x + κ ^ 3 * (x * (f.1 x * g.1 x))) := rfl

theorem halfB_comm (f g : halfLineFun) : halfB f g = halfB g f := by
  simp only [halfB_apply, mul_comm]

theorem halfQ_comm (κ : ℝ) (f g : halfLineFun) : halfQ κ f g = halfQ κ g f := energy_comm κ f g

theorem halfB_self_nonneg (f : halfLineFun) : 0 ≤ halfB f f :=
  integral_nonneg fun _ => mul_self_nonneg _

end IsingParticleCounting
