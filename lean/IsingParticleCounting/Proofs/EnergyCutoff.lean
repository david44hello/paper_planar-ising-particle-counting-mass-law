-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.RowRep
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

/-!
# Low energies of representatives

For a continuous function `h` the expectations of `h(e^{-H_R})` in a representative of `ψ` converge to the integral of `h(e^{-E})` for the
spectral measure of `ψ`. So a representative of a vector with energies in a compact part of `(0, a)` is nearly in the range of the
projection on the energies in `(0, a]` of the row. The scales `R` are odd here: then the sign of the `R`th power of a number is the sign
of the number, and the semigroup may be used without a proof that it is positive.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

section Calculus
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {A : X →L[ℂ] X}

theorem funOf_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (v : X) :
    funOf (fun x => f x + g x) A v = funOf f A v + funOf g A v := by
  unfold funOf
  rw [cfc_add (a := A) f g hf.continuousOn hg.continuousOn]
  rfl

/-- The functional calculus is symmetric. -/
theorem inner_funOf (g : ℝ → ℝ) (v w : X) : ⟪funOf g A v, w⟫_ℂ = ⟪v, funOf g A w⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (cfc_predicate g A : IsSelfAdjoint (cfc g A))) v w

/-- For a contraction only the values of the function on `[-1, 1]` matter. -/
theorem norm_funOf_le_of_contraction (hA1 : ‖A‖ ≤ 1) {g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |g x| ≤ b)
    (v : X) : ‖funOf g A v‖ ≤ b * ‖v‖ := by
  refine ((funOf g A).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_cfc_le hb fun x hx => ?_) (norm_nonneg v))
  have hx1 : |x| ≤ 1 := by
    rcases subsingleton_or_nontrivial X with hX | hX
    · have : spectrum ℝ A = ∅ := by
        have : Subsingleton (X →L[ℂ] X) := ⟨fun S S' => ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
        exact spectrum.of_subsingleton A
      rw [this] at hx
      exact absurd hx (Set.notMem_empty x)
    · exact (spectrum.norm_le_norm_of_mem hx).trans hA1
  exact h x (abs_le.1 hx1)

end Calculus

variable {u : ℝ} {R : ℕ}

theorem norm_transfer_one_le (hu : 0 ≤ u) (R : ℕ) : ‖transfer u R 1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_transfer_le hu R 1 v

theorem funOf_monomial (hu : 0 ≤ u) (R n : ℕ) (c : ℝ) (v : RowSpace u R) :
    funOf (fun x => c * (x ^ R) ^ n) (transfer u R 1) v = (c : ℂ) • transfer u R (n * R) v := by
  have hT := transfer_isSelfAdjoint hu R 1
  have h1 : (fun x : ℝ => c * (x ^ R) ^ n) = fun x => c * x ^ (n * R) := by
    funext x
    rw [← pow_mul, mul_comm R n]
  rw [h1, funOf_mul hT (f := fun _ => c) (g := fun x => x ^ (n * R)) continuous_const (continuous_pow _), funOf_const hT, funOf_pow hT,
    ← transfer_eq_pow hu]

variable {T : ScalingTheory u} {𝓕 : Filter ℕ} {w : ∀ R : ℕ, RowSpace u R} {ψ : T.H}

theorem integrable_exp_energy (T : ScalingTheory u) (ψ : T.H) {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun k : Vec => h (Real.exp (-k.2))) (T.spec ψ) := by
  have := T.spec_finite ψ
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hh.continuousOn
  refine Integrable.of_bound (hh.comp (Real.continuous_exp.comp continuous_snd.neg)).aestronglyMeasurable b ?_
  have h1 : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2 ∧ k.1 ^ 2 ≤ k.2 ^ 2 := by
    rw [ae_iff]; exact T.spec_cone ψ
  filter_upwards [h1] with k hk
  exact hb _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [hk.1])⟩

theorem spec_univ (T : ScalingTheory u) (ψ : T.H) : (T.spec ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  have h1 := T.spec_U ψ 0
  rw [T.U_zero] at h1
  simp only [mink, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero, Complex.ofReal_zero, Complex.exp_zero, ContinuousLinearMap.id_apply,
    integral_const] at h1
  rw [inner_self_eq_norm_sq_to_K, Complex.real_smul, mul_one] at h1
  exact (Complex.ofReal_injective (by simpa using h1)).symm

/-- The expectations of `h(e^{-H_R})` in a representative converge. -/
theorem Rep.tendsto_funOf (hu : 0 ≤ u) (h𝓕 : 𝓕 ≤ atTop) (hw : Rep T 𝓕 w ψ) {h : ℝ → ℝ} (hh : Continuous h) :
    Tendsto (fun R : ℕ => ⟪w R, funOf (fun x => h (x ^ R)) (transfer u R 1) (w R)⟫_ℂ) 𝓕
      (𝓝 ((∫ k, h (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ)) := by
  have hfin := T.spec_finite ψ
  -- polynomials
  have hpoly : ∀ p : Polynomial ℝ, Tendsto (fun R : ℕ => ⟪w R, funOf (fun x => p.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ) 𝓕
      (𝓝 ((∫ k, p.eval (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have h1 : ∀ R : ℕ, ⟪w R, funOf (fun x => p.eval (x ^ R) + q.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ =
          ⟪w R, funOf (fun x => p.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ + ⟪w R, funOf (fun x => q.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ := by
        intro R
        rw [funOf_add (f := fun x => p.eval (x ^ R)) (g := fun x => q.eval (x ^ R)) (p.continuous.comp (continuous_pow R))
          (q.continuous.comp (continuous_pow R)), inner_add_right]
      simp only [Polynomial.eval_add, h1]
      rw [integral_add (integrable_exp_energy T ψ p.continuous) (integrable_exp_energy T ψ q.continuous), Complex.ofReal_add]
      exact hp.add hq
    | monomial n c =>
      simp only [Polynomial.eval_monomial]
      have h1 : ∀ R : ℕ, ⟪w R, funOf (fun x => c * (x ^ R) ^ n) (transfer u R 1) (w R)⟫_ℂ = (c : ℂ) * ⟪w R, transfer u R (n * R) (w R)⟫_ℂ :=
        fun R => by rw [funOf_monomial hu, inner_smul_right]
      simp only [h1]
      have h2 := (hw.inner hu h𝓕 (hw.heat hu h𝓕 n)).const_mul (c : ℂ)
      rw [T.spec_heat ψ n (Nat.cast_nonneg n), ← Complex.ofReal_mul, ← integral_const_mul] at h2
      have h3 : (fun k : Vec => c * Real.exp (-k.2) ^ n) = fun k => c * Real.exp (-(n * k.2)) := by
        funext k
        rw [← Real.exp_natCast_mul, mul_neg]
      rw [h3]
      exact h2
  -- approximation
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := ‖ψ‖ ^ 2 + 1 with hK
  have hK0 : 0 < K := by positivity
  have hδ : 0 < ε / (3 * K) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hh.continuousOn (ε / (3 * K)) hδ
  have hn : ∀ᶠ R in 𝓕, ‖w R‖ ^ 2 < K := by
    have h1 := ((Complex.continuous_re.tendsto _).comp (hw.inner hu h𝓕 hw))
    have h2 : ∀ {Y : Type _} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (v : Y), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v =>
      inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [h2] at h1
    filter_upwards [h1.eventually_lt_const (lt_add_one (‖ψ‖ ^ 2))] with R hR
    rw [← h2 (w R)]
    exact hR
  filter_upwards [hn, (hpoly p).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))] with R h1 h2
  rw [dist_eq_norm] at h2
  rw [dist_eq_norm]
  have hcont : Continuous fun x : ℝ => h (x ^ R) := hh.comp (continuous_pow R)
  have hcontp : Continuous fun x : ℝ => p.eval (x ^ R) := p.continuous.comp (continuous_pow R)
  have a1 : ‖⟪w R, funOf (fun x => h (x ^ R)) (transfer u R 1) (w R)⟫_ℂ - ⟪w R, funOf (fun x => p.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ‖ ≤ ε / 3 := by
    rw [← inner_sub_right, ← funOf_sub hcont hcontp]
    refine (norm_inner_le_norm _ _).trans ?_
    have h3 := norm_funOf_le_of_contraction (norm_transfer_one_le hu R) (g := fun x => h (x ^ R) - p.eval (x ^ R)) hδ.le (fun x hx => by
      have hx' : |x ^ R| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (abs_le.2 hx)
      have := hp (x ^ R) (abs_le.1 hx')
      rw [abs_sub_comm]
      exact this.le) (w R)
    calc ‖w R‖ * ‖funOf (fun x => h (x ^ R) - p.eval (x ^ R)) (transfer u R 1) (w R)‖ ≤ ‖w R‖ * (ε / (3 * K) * ‖w R‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ε / (3 * K) * ‖w R‖ ^ 2 := by ring
      _ ≤ ε / (3 * K) * K := mul_le_mul_of_nonneg_left h1.le hδ.le
      _ = ε / 3 := by field_simp
  have a2 : ‖((∫ k, p.eval (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ) - ((∫ k, h (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ)‖ ≤ ε / 3 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, ← integral_sub (integrable_exp_energy T ψ p.continuous) (integrable_exp_energy T ψ hh)]
    have h3 : ∀ᵐ k ∂(T.spec ψ), ‖p.eval (Real.exp (-k.2)) - h (Real.exp (-k.2))‖ ≤ ε / (3 * K) := by
      have h4 : ∀ᵐ k ∂(T.spec ψ), 0 ≤ k.2 ∧ k.1 ^ 2 ≤ k.2 ^ 2 := by
        rw [ae_iff]; exact T.spec_cone ψ
      filter_upwards [h4] with k hk
      exact (hp _ ⟨by linarith [Real.exp_pos (-k.2)], Real.exp_le_one_iff.2 (by linarith [hk.1])⟩).le
    refine (norm_integral_le_of_norm_le_const h3).trans ?_
    rw [spec_univ]
    calc ε / (3 * K) * ‖ψ‖ ^ 2 ≤ ε / (3 * K) * K := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε / 3 := by field_simp
  have h5 := norm_add₃_le (a := ⟪w R, funOf (fun x => h (x ^ R)) (transfer u R 1) (w R)⟫_ℂ - ⟪w R, funOf (fun x => p.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ)
    (b := ⟪w R, funOf (fun x => p.eval (x ^ R)) (transfer u R 1) (w R)⟫_ℂ - ((∫ k, p.eval (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ))
    (c := ((∫ k, p.eval (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ) - ((∫ k, h (Real.exp (-k.2)) ∂(T.spec ψ) : ℝ) : ℂ))
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h5
  linarith

/-! ### The cutoff -/

/-- A continuous function that is one between `e^{-a'}` and `e^{-e}`, vanishes up to `e^{-a}`, and contains the factor `1 - x`. -/
theorem exists_cutoff {e a' a : ℝ} (he : 0 < e) (ha : a' < a) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, x ≤ Real.exp (-a) → g x = 0) ∧
    ∀ x, Real.exp (-a') ≤ x → x ≤ Real.exp (-e) → g x * (1 - x) = 1 := by
  have h1 : 0 < Real.exp (-a') - Real.exp (-a) := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
  have h2 : 0 < 1 - Real.exp (-e) := sub_pos.2 ((Real.exp_lt_exp.2 (by linarith : -e < 0)).trans_eq Real.exp_zero)
  have h3 : ∀ x : ℝ, 0 < max (1 - x) (1 - Real.exp (-e)) := fun x => lt_max_of_lt_right h2
  refine ⟨fun x => max 0 (min 1 ((x - Real.exp (-a)) / (Real.exp (-a') - Real.exp (-a)))) * (max (1 - x) (1 - Real.exp (-e)))⁻¹, ?_, ?_, ?_⟩
  · exact (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))).mul
      (((continuous_const.sub continuous_id).max continuous_const).inv₀ fun x => (h3 x).ne')
  · intro x hx
    have h4 : (x - Real.exp (-a)) / (Real.exp (-a') - Real.exp (-a)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    simp only [max_eq_left ((min_le_right _ _).trans h4), zero_mul]
  · intro x hx hx'
    have h4 : 1 ≤ (x - Real.exp (-a)) / (Real.exp (-a') - Real.exp (-a)) := by rw [le_div_iff₀ h1]; linarith
    have h5 : 1 - Real.exp (-e) ≤ 1 - x := by linarith
    simp only [min_eq_left h4, max_eq_right zero_le_one, max_eq_left h5, one_mul]
    exact inv_mul_cancel₀ (by linarith)

theorem norm_sub_lowProj_le (a : ℝ) (v : RowSpace u R) {y : RowSpace u R} (hy : y ∈ lowSpace u R a) : ‖v - lowProj u R a v‖ ≤ ‖v - y‖ := by
  have h1 : ⟪lowProj u R a v - y, v - lowProj u R a v⟫_ℂ = 0 := by
    rw [← inner_conj_symm]
    have : ⟪v - lowProj u R a v, lowProj u R a v - y⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero v _ (sub_mem (lowProj_mem a v) hy)
    rw [this, map_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h1
  have h3 : lowProj u R a v - y + (v - lowProj u R a v) = v - y := by abel
  rw [h3] at h2
  nlinarith [norm_nonneg (v - lowProj u R a v), norm_nonneg (v - y), mul_self_nonneg ‖lowProj u R a v - y‖]

/-- For odd `R` the cutoff maps into the vectors with energies in `(0, a]`. -/
theorem cutoff_mem_lowSpace (hu : 0 ≤ u) (hR : Odd R) {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ x, x ≤ Real.exp (-a) → g x = 0)
    (v : RowSpace u R) : funOf (fun x => g (x ^ R) * (1 - x ^ R)) (transfer u R 1) v ∈ lowSpace u R a := by
  have hT := transfer_isSelfAdjoint hu R 1
  have hc1 : Continuous fun x : ℝ => g (x ^ R) := hg.comp (continuous_pow R)
  have hc2 : Continuous fun x : ℝ => 1 - x ^ R := continuous_const.sub (continuous_pow R)
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.pos.ne'
  refine mem_lowSpace.2 ⟨?_, ?_⟩
  · rw [← inner_funOf, funOf_mul hT hc1 hc2, funOf_sub (f := fun _ => 1) (g := fun x => x ^ R) continuous_const (continuous_pow R),
      funOf_one hT, funOf_pow hT, ← transfer_eq_pow hu, transfer_rowVac hu, sub_self, map_zero, inner_zero_left]
  · refine funOf_mem_specAbove hT (g := fun x => g (x ^ R) * (1 - x ^ R)) (hc1.mul hc2) (fun x hx => ?_) v
    have h1 : x ^ R ≤ Real.exp (-(a / R)) ^ R := hR.strictMono_pow.monotone hx
    have h2 : Real.exp (-(a / R)) ^ R = Real.exp (-a) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp
    rw [h2] at h1
    simp only [h0 _ h1, zero_mul]

/-- A representative of a vector with energies in a compact part of `(0, a)` is nearly a vector with energies in `(0, a]` of the row. -/
theorem Rep.tendsto_lowProj (hu : 0 ≤ u) (h𝓕 : 𝓕 ≤ atTop) (hodd : ∀ᶠ R in 𝓕, Odd R) (hw : Rep T 𝓕 w ψ) {e a' a : ℝ} (he : 0 < e)
    (ha : a' < a) (hψ : ∀ᵐ k ∂(T.spec ψ), e ≤ k.2 ∧ k.2 ≤ a') : Tendsto (fun R : ℕ => ‖w R - lowProj u R a (w R)‖) 𝓕 (𝓝 0) := by
  obtain ⟨g, hg, hg0, hg1⟩ := exists_cutoff he ha
  have hh : Continuous fun x : ℝ => (1 - g x * (1 - x)) * (1 - g x * (1 - x)) := by fun_prop
  have h1 := hw.tendsto_funOf hu h𝓕 hh
  have h2 : ∫ k, (1 - g (Real.exp (-k.2)) * (1 - Real.exp (-k.2))) * (1 - g (Real.exp (-k.2)) * (1 - Real.exp (-k.2))) ∂(T.spec ψ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hψ] with k hk
    rw [hg1 _ (Real.exp_le_exp.2 (by linarith [hk.2])) (Real.exp_le_exp.2 (by linarith [hk.1]))]
    simp
  rw [h2, Complex.ofReal_zero] at h1
  have h3 : ∀ R : ℕ, ‖w R - funOf (fun x => g (x ^ R) * (1 - x ^ R)) (transfer u R 1) (w R)‖ ^ 2 =
      ‖⟪w R, funOf (fun x => (1 - g (x ^ R) * (1 - x ^ R)) * (1 - g (x ^ R) * (1 - x ^ R))) (transfer u R 1) (w R)⟫_ℂ‖ := by
    intro R
    have hT := transfer_isSelfAdjoint hu R 1
    have hc : Continuous fun x : ℝ => g (x ^ R) * (1 - x ^ R) := (hg.comp (continuous_pow R)).mul (continuous_const.sub (continuous_pow R))
    have hc' : Continuous fun x : ℝ => 1 - g (x ^ R) * (1 - x ^ R) := continuous_const.sub hc
    rw [funOf_mul hT hc' hc', ← inner_funOf, inner_self_eq_norm_sq_to_K, funOf_sub (f := fun _ => 1) continuous_const hc, funOf_one hT]
    simp
  have h4 : Tendsto (fun R : ℕ => ‖w R - funOf (fun x => g (x ^ R) * (1 - x ^ R)) (transfer u R 1) (w R)‖ ^ 2) 𝓕 (𝓝 0) := by
    simp only [h3]
    simpa using h1.norm
  have h5 : Tendsto (fun R : ℕ => ‖w R - funOf (fun x => g (x ^ R) * (1 - x ^ R)) (transfer u R 1) (w R)‖) 𝓕 (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp h4
    rw [Real.sqrt_zero] at this
    exact this.congr fun R => Real.sqrt_sq (norm_nonneg _)
  refine squeeze_zero' (Eventually.of_forall fun R => norm_nonneg _) ?_ h5
  filter_upwards [hodd] with R hR
  exact norm_sub_lowProj_le a (w R) (cutoff_mem_lowSpace hu hR hg hg0 (w R))

end IsingParticleCounting
