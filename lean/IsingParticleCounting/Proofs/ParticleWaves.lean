-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# Wave functions of a particle

In the realization of a particle of the mass `m` on `L²(ℝ, dp)` the measure of momentum and energy of a wave function `f` is the image of
`|f|² dp` on the mass shell, and the translates of a normalized indicator of `[-q, q]` by the multiples of `π / q` are orthonormal.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

theorem continuous_omega (m : ℝ) : Continuous (omega m) := by
  unfold omega
  fun_prop

/-- The momentum `p` on the mass shell. -/
noncomputable def shell (m p : ℝ) : Vec := (p, omega m p)

theorem measurable_shell (m : ℝ) : Measurable (shell m) := measurable_id.prodMk (continuous_omega m).measurable

/-- The measure `|f|² dp` on the mass shell. -/
noncomputable def shellMeasure (m : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : Measure Vec :=
  (volume.withDensity fun p => ENNReal.ofReal (‖f p‖ ^ 2)).map (shell m)

theorem integrable_norm_sq (f : Lp ℂ 2 (volume : Measure ℝ)) : Integrable (fun p => ‖f p‖ ^ 2) := by
  have := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  simpa using this

theorem isFiniteMeasure_shellMeasure (m : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) : IsFiniteMeasure (shellMeasure m f) := by
  have : IsFiniteMeasure (volume.withDensity fun p => ENNReal.ofReal (‖f p‖ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_norm_sq f).2
  unfold shellMeasure
  infer_instance

theorem integral_shellMeasure (m : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) {h : Vec → ℂ} (hh : Continuous h) :
    ∫ k, h k ∂(shellMeasure m f) = ∫ p, ((‖f p‖ ^ 2 : ℝ) : ℂ) * h (shell m p) := by
  unfold shellMeasure
  rw [integral_map (measurable_shell m).aemeasurable hh.aestronglyMeasurable]
  have hmeas : AEMeasurable (fun p => (‖f p‖ ^ 2).toNNReal) volume :=
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).real_toNNReal
  have := integral_withDensity_eq_integral_smul₀ hmeas fun p => h (shell m p)
  refine (Eq.trans ?_ this).trans ?_
  · rfl
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), Complex.real_smul]

variable {u : ℝ} {T : ScalingTheory u} {m : ℝ}

/-- The multiplication by `e^{i(a⁰ω - a¹p)}`. -/
noncomputable def phase (m : ℝ) (a : Vec) (p : ℝ) : ℂ := Complex.exp (Complex.I * ((a.2 * omega m p - a.1 * p : ℝ) : ℂ))

theorem continuous_phase (m : ℝ) (a : Vec) : Continuous (phase m a) := by
  unfold phase
  have := continuous_omega m
  fun_prop

theorem norm_phase (m : ℝ) (a : Vec) (p : ℝ) : ‖phase m a p‖ = 1 := by
  unfold phase
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem memLp_phase_mul (m : ℝ) (a : Vec) (f : Lp ℂ 2 (volume : Measure ℝ)) : MemLp (fun p => phase m a p * f p) 2 volume := by
  refine (Lp.memLp f).of_le ((continuous_phase m a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_phase, one_mul]

/-- What the realization of a particle provides. -/
structure Realizes (T : ScalingTheory u) (m : ℝ) (Φ : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] T.H) : Prop where
  act : ∀ (a : Vec) (f g : Lp ℂ 2 (volume : Measure ℝ)), (∀ᵐ p : ℝ, g p = phase m a p * f p) → T.U a (Φ f) = Φ g

variable {Φ : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] T.H}

theorem Realizes.inner_U (h : Realizes T m Φ) (a : Vec) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪Φ f, T.U a (Φ f)⟫_ℂ = ∫ p, ((‖f p‖ ^ 2 : ℝ) : ℂ) * phase m a p := by
  rw [h.act a f ((memLp_phase_mul m a f).toLp _) (memLp_phase_mul m a f).coeFn_toLp, LinearIsometry.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_phase_mul m a f).coeFn_toLp] with p hp
  rw [hp, RCLike.inner_apply, mul_assoc, RCLike.mul_conj, mul_comm]
  norm_cast

/-- The measure of momentum and energy of a wave function. -/
theorem Realizes.spec_eq (h : Realizes T m Φ) (f : Lp ℂ 2 (volume : Measure ℝ)) : T.spec (Φ f) = shellMeasure m f := by
  have := T.spec_finite (Φ f)
  have := isFiniteMeasure_shellMeasure m f
  refine Measure.ext_of_charFunDual (funext fun ℓ => ?_)
  have key : ∀ k : Vec, (ℓ k : ℝ) = mink k (-(ℓ (1, 0)), ℓ (0, 1)) := fun k => by
    have h1 : k = k.1 • ((1, 0) : Vec) + k.2 • ((0, 1) : Vec) := by ext <;> simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    simp only [mink, smul_eq_mul]
    ring
  rw [charFunDual_apply, charFunDual_apply]
  have h2 := T.spec_U (Φ f) (-(ℓ (1, 0)), ℓ (0, 1))
  rw [h.inner_U] at h2
  have h3 : ∀ k : Vec, Complex.exp ((ℓ k : ℝ) * Complex.I) = Complex.exp (Complex.I * (mink k (-(ℓ (1, 0)), ℓ (0, 1)) : ℝ)) := fun k => by
    rw [key, mul_comm]
  simp only [h3]
  rw [← h2, integral_shellMeasure m f (by unfold mink; fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [phase, shell, mink]
  congr 4
  ring

/-- The energies of a wave function that vanishes off `[-q, q]` lie between `m` and `(m² + q²)^(1/2)`. -/
theorem Realizes.spec_energy (h : Realizes T m Φ) {q : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : ∀ᵐ p : ℝ, p ∉ Set.Icc (-q) q → f p = 0) :
    ∀ᵐ k ∂(T.spec (Φ f)), m ≤ k.2 ∧ k.2 ≤ Real.sqrt (m ^ 2 + q ^ 2) := by
  rw [h.spec_eq, shellMeasure]
  have hs : MeasurableSet {k : Vec | m ≤ k.2 ∧ k.2 ≤ Real.sqrt (m ^ 2 + q ^ 2)} :=
    (measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  rw [ae_map_iff (measurable_shell m).aemeasurable hs]
  have hmeas : AEMeasurable (fun p => ENNReal.ofReal (‖f p‖ ^ 2)) volume :=
    ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [ae_withDensity_iff' hmeas]
  filter_upwards [hf] with p hp hne
  have hpq : p ∈ Set.Icc (-q) q := by
    by_contra hc
    exact hne (by simp [hp hc])
  have h2 : p ^ 2 ≤ q ^ 2 := sq_le_sq' hpq.1 hpq.2
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.sqrt_le_sqrt (by linarith)

/-! ### The indicator of an interval of momenta -/

/-- The normalized indicator of `[-q, q]`. -/
noncomputable def boxWave (q : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc (a := -q) (b := q)) (measure_Icc_lt_top (a := -q) (b := q)).ne (((Real.sqrt (2 * q))⁻¹ : ℝ) : ℂ)

theorem coeFn_boxWave (q : ℝ) :
    ∀ᵐ p : ℝ, boxWave q p = (Set.Icc (-q) q).indicator (fun _ => (((Real.sqrt (2 * q))⁻¹ : ℝ) : ℂ)) p := indicatorConstLp_coeFn

theorem boxWave_eq_zero (q : ℝ) : ∀ᵐ p : ℝ, p ∉ Set.Icc (-q) q → boxWave q p = 0 := by
  filter_upwards [coeFn_boxWave q] with p hp h
  rw [hp, Set.indicator_of_notMem h]

theorem Realizes.inner_boxWave (h : Realizes T m Φ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ⟪Φ (boxWave q), T.U (x, 0) (Φ (boxWave q))⟫_ℂ = ((2 * q)⁻¹ : ℝ) * ∫ p in (-q)..q, Complex.exp (-(Complex.I * x) * p) := by
  rw [h.inner_U, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_const_mul,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_boxWave q] with p hp
  rw [hp]
  by_cases hpq : p ∈ Set.Icc (-q) q
  · rw [Set.indicator_of_mem hpq, Set.indicator_of_mem hpq, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by linarith)]
    congr 1
    unfold phase
    congr 1
    push_cast
    ring
  · rw [Set.indicator_of_notMem hpq, Set.indicator_of_notMem hpq]
    simp

theorem ScalingTheory.inner_U_U (T : ScalingTheory u) (a b : Vec) (ψ φ : T.H) : ⟪T.U a ψ, T.U b φ⟫_ℂ = ⟪ψ, T.U (b - a) φ⟫_ℂ := by
  let V : T.H →ₗᵢ[ℂ] T.H := ⟨(T.U a).toLinearMap, T.U_norm a⟩
  have h1 : T.U b φ = V (T.U (b - a) φ) := by
    change _ = T.U a (T.U (b - a) φ)
    rw [← T.U_add, add_sub_cancel]
  rw [h1]
  exact V.inner_map_map ψ _

/-- The translates of the normalized indicator of `[-q, q]` by the multiples of `π / q` are orthonormal. -/
theorem Realizes.inner_translates (h : Realizes T m Φ) {q : ℝ} (hq : 0 < q) (k l : ℤ) :
    ⟪T.U (k * (Real.pi / q), 0) (Φ (boxWave q)), T.U (l * (Real.pi / q), 0) (Φ (boxWave q))⟫_ℂ = if k = l then 1 else 0 := by
  rw [T.inner_U_U]
  have h1 : (((l : ℝ) * (Real.pi / q), (0 : ℝ)) : Vec) - ((k : ℝ) * (Real.pi / q), 0) = (((l - k : ℤ) : ℝ) * (Real.pi / q), 0) := by
    ext
    · simp only [Prod.fst_sub]; push_cast; ring
    · simp
  rw [h1, h.inner_boxWave hq]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  split_ifs with hkl
  · subst hkl
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add]
    rw [Complex.real_smul]
    push_cast
    field_simp
    norm_num
  · have hc : -(Complex.I * ((((l - k : ℤ) : ℝ) * (Real.pi / q) : ℝ) : ℂ)) ≠ 0 := by
      have : (((l - k : ℤ) : ℝ) * (Real.pi / q) : ℝ) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast sub_ne_zero.2 (Ne.symm hkl)) (div_pos Real.pi_pos hq).ne'
      exact neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast this))
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (-(Complex.I * ((((l - k : ℤ) : ℝ) * (Real.pi / q) : ℝ) : ℂ)) * (q : ℂ)) =
        Complex.exp (-(Complex.I * ((((l - k : ℤ) : ℝ) * (Real.pi / q) : ℝ) : ℂ)) * ((-q : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(l - k), ?_⟩
      push_cast
      field_simp
      ring
    rw [h2, sub_self, zero_div, mul_zero]

end IsingParticleCounting
