-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

/-!
# Cutoff functions on the square and the localization inequality

On the square `[0, L]²` with `s = (x + y) / 2` and `t = y - x` we use the smoothed distance
`r = max (s (L - s) / L) ℓ` to the corners on the diagonal and two angles: `cornerAngle` changes
slowly (logarithmically in `r`) from `π/2` at the corners to `0`, and `farAngle` changes from `0`
for `|t| ≤ r` to `π/2` for `|t| ≥ 2 r`. The gradients are at most a constant over `r`.
-/

namespace IsingParticleCounting

open Set Filter Topology

/-! ### Bounded Lipschitz functions -/

/-- The space of bounded Lipschitz functions on the plane. -/
def boundedLip : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {f | ∃ (K : NNReal) (M : ℝ), LipschitzWith K f ∧ ∀ p, |f p| ≤ M}
  zero_mem' := ⟨0, 0, LipschitzWith.const 0, by simp⟩
  add_mem' := by
    rintro f g ⟨K, M, hf, hM⟩ ⟨K', M', hg, hM'⟩
    exact ⟨K + K', M + M', hf.add hg, fun p => (abs_add_le _ _).trans (add_le_add (hM p) (hM' p))⟩
  smul_mem' := by
    rintro c f ⟨K, M, hf, hM⟩
    refine ⟨Real.toNNReal (|c| * K), |c| * M, LipschitzWith.of_dist_le_mul fun p q => ?_, fun p => ?_⟩
    · rw [Real.coe_toNNReal _ (by positivity)]
      simp only [Pi.smul_apply, smul_eq_mul, Real.dist_eq, ← mul_sub, abs_mul, mul_assoc]
      have := hf.dist_le_mul p q
      rw [Real.dist_eq] at this
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM p) (abs_nonneg _)

theorem boundedLip_mul {f g : ℝ × ℝ → ℝ} (hf : f ∈ boundedLip) (hg : g ∈ boundedLip) :
    (fun p => f p * g p) ∈ boundedLip := by
  obtain ⟨K, M, hf, hM⟩ := hf
  obtain ⟨K', M', hg, hM'⟩ := hg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (abs_nonneg _).trans (hM' 0)
  refine ⟨Real.toNNReal (M * K' + K * M'), M * M', LipschitzWith.of_dist_le_mul fun p q => ?_,
    fun p => ?_⟩
  · have h1 := hf.dist_le_mul p q
    have h2 := hg.dist_le_mul p q
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [Real.coe_toNNReal _ (by positivity)]
    have hd : (0 : ℝ) ≤ dist p q := dist_nonneg
    have h3 : f p * g p - f q * g q = f p * (g p - g q) + (f p - f q) * g q := by ring
    rw [h3]
    calc |f p * (g p - g q) + (f p - f q) * g q|
        ≤ |f p| * |g p - g q| + |f p - f q| * |g q| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ M * (K' * dist p q) + K * dist p q * M' := by
          gcongr
          · exact hM p
          · exact hM' q
      _ = _ := by ring
  · rw [abs_mul]
    exact mul_le_mul (hM p) (hM' p) (abs_nonneg _) hM0

/-! ### The smoothed distance -/

/-- The smoothed distance to the ends of the diagonal. -/
noncomputable def cutDist (L ℓ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max ((p.1 + p.2) / 2 * (L - (p.1 + p.2) / 2) / L) ℓ

theorem le_cutDist (L ℓ : ℝ) (p : ℝ × ℝ) : ℓ ≤ cutDist L ℓ p := le_max_right _ _

theorem abs_fst_sub_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _

theorem abs_snd_sub_le_dist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist p q := by
  rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _

theorem parabola_max_sub_le {L ℓ : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ) (s s' : ℝ) :
    max (s * (L - s) / L) ℓ - max (s' * (L - s') / L) ℓ ≤ |s - s'| := by
  rcases le_total (s * (L - s) / L) ℓ with h | h
  · rw [max_eq_right h]
    have := le_max_right (s' * (L - s') / L) ℓ
    linarith [abs_nonneg (s - s')]
  · rw [max_eq_left h]
    have h0 : 0 < s * (L - s) := by
      have := hℓ.trans_le h
      rw [lt_div_iff₀ hL, zero_mul] at this
      exact this
    have hs0 : 0 < s := by
      by_contra hn
      push Not at hn
      nlinarith
    have hsL : s < L := by
      by_contra hn
      push Not at hn
      nlinarith
    have hσs : s * (L - s) / L ≤ s := by rw [div_le_iff₀ hL]; nlinarith
    have hσs' : s * (L - s) / L ≤ L - s := by rw [div_le_iff₀ hL]; nlinarith
    have hm1 := le_max_left (s' * (L - s') / L) ℓ
    have hm2 := le_max_right (s' * (L - s') / L) ℓ
    rcases lt_or_ge s' 0 with h1 | h1
    · linarith [le_abs_self (s - s')]
    rcases lt_or_ge L s' with h2 | h2
    · linarith [neg_abs_le (s - s')]
    have h3 : s * (L - s) / L - s' * (L - s') / L = (s - s') * ((L - s - s') / L) := by
      field_simp
      ring
    have h4 : |(L - s - s') / L| ≤ 1 := by
      rw [abs_div, abs_of_pos hL, div_le_one hL, abs_le]
      constructor <;> linarith
    have h5 : (s - s') * ((L - s - s') / L) ≤ |s - s'| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) h4
    linarith

theorem abs_cutDist_sub_le {L ℓ : ℝ} (hL : 0 < L) (hℓ : 0 < ℓ) (p q : ℝ × ℝ) :
    |cutDist L ℓ p - cutDist L ℓ q| ≤ dist p q := by
  have h1 : |(p.1 + p.2) / 2 - (q.1 + q.2) / 2| ≤ dist p q := by
    have h2 := abs_fst_sub_le_dist p q
    have h3 := abs_snd_sub_le_dist p q
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  rw [abs_le]
  constructor
  · have := parabola_max_sub_le hL hℓ ((q.1 + q.2) / 2) ((p.1 + p.2) / 2)
    rw [abs_sub_comm] at this
    unfold cutDist
    linarith
  · exact (parabola_max_sub_le hL hℓ _ _).trans h1

theorem continuous_cutDist (L ℓ : ℝ) : Continuous (cutDist L ℓ) := by
  unfold cutDist
  fun_prop

/-! ### The angle at the corners -/

/-- The angle that localizes to the corners. -/
noncomputable def cornerAngle (L ℓ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max 0 (Real.pi / 2 - 1 / 16 * Real.log (cutDist L ℓ p / ℓ))

theorem abs_log_sub_le {m r r' : ℝ} (hm : 0 < m) (hr : m ≤ r) (hr' : m ≤ r') :
    |Real.log r - Real.log r'| ≤ |r - r'| / m := by
  have key : ∀ r r', m ≤ r → m ≤ r' → Real.log r - Real.log r' ≤ |r - r'| / m := by
    intro r r' hr hr'
    have h0 : 0 < r := hm.trans_le hr
    have h0' : 0 < r' := hm.trans_le hr'
    rw [← Real.log_div h0.ne' h0'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h0 h0')).trans ?_
    have h1 : r / r' - 1 = (r - r') / r' := by field_simp
    rw [h1]
    calc (r - r') / r' ≤ |r - r'| / r' := by gcongr; exact le_abs_self _
      _ ≤ |r - r'| / m := by gcongr
  rw [abs_le]
  constructor
  · have := key r' r hr' hr
    rw [abs_sub_comm] at this
    linarith
  · exact key r r' hr hr'

section Angles

variable {L ℓ : ℝ}

theorem cornerAngle_nonneg (L ℓ : ℝ) (p : ℝ × ℝ) : 0 ≤ cornerAngle L ℓ p := le_max_left _ _

theorem cornerAngle_le (hℓ : 0 < ℓ) (p : ℝ × ℝ) : cornerAngle L ℓ p ≤ Real.pi / 2 := by
  refine max_le (by positivity) ?_
  have h1 : 0 ≤ Real.log (cutDist L ℓ p / ℓ) :=
    Real.log_nonneg ((one_le_div hℓ).mpr (le_cutDist L ℓ p))
  linarith

theorem cornerAngle_eq_pi_div_two (hℓ : 0 < ℓ) {p : ℝ × ℝ} (hp : cutDist L ℓ p = ℓ) :
    cornerAngle L ℓ p = Real.pi / 2 := by
  rw [cornerAngle, hp, div_self hℓ.ne', Real.log_one, mul_zero, sub_zero]
  exact max_eq_right (by positivity)

theorem cornerAngle_eq_zero (hℓ : 0 < ℓ) {p : ℝ × ℝ}
    (hp : ℓ * Real.exp (8 * Real.pi) ≤ cutDist L ℓ p) : cornerAngle L ℓ p = 0 := by
  refine max_eq_left ?_
  have h1 : Real.exp (8 * Real.pi) ≤ cutDist L ℓ p / ℓ := by
    rw [le_div_iff₀ hℓ, mul_comm]; exact hp
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  linarith

theorem abs_cornerAngle_sub_le (hL : 0 < L) (hℓ : 0 < ℓ) {m : ℝ} (hm : 0 < m) {p q : ℝ × ℝ}
    (hp : m ≤ cutDist L ℓ p) (hq : m ≤ cutDist L ℓ q) :
    |cornerAngle L ℓ p - cornerAngle L ℓ q| ≤ 1 / 16 / m * dist p q := by
  have h1 : |cornerAngle L ℓ p - cornerAngle L ℓ q| ≤
      |(Real.pi / 2 - 1 / 16 * Real.log (cutDist L ℓ p / ℓ)) -
        (Real.pi / 2 - 1 / 16 * Real.log (cutDist L ℓ q / ℓ))| := by
    rw [cornerAngle, cornerAngle, max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  refine h1.trans ?_
  have h2 := abs_log_sub_le hm hp hq
  have h3 : (Real.pi / 2 - 1 / 16 * Real.log (cutDist L ℓ p / ℓ)) -
      (Real.pi / 2 - 1 / 16 * Real.log (cutDist L ℓ q / ℓ)) =
      -(1 / 16 * (Real.log (cutDist L ℓ p) - Real.log (cutDist L ℓ q))) := by
    rw [Real.log_div (hm.trans_le hp).ne' hℓ.ne', Real.log_div (hm.trans_le hq).ne' hℓ.ne']
    ring
  rw [h3, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  calc 1 / 16 * |Real.log (cutDist L ℓ p) - Real.log (cutDist L ℓ q)|
      ≤ 1 / 16 * (|cutDist L ℓ p - cutDist L ℓ q| / m) := by gcongr
    _ ≤ 1 / 16 * (dist p q / m) := by gcongr; exact abs_cutDist_sub_le hL hℓ p q
    _ = _ := by ring

theorem cornerAngle_lipschitz (hL : 0 < L) (hℓ : 0 < ℓ) :
    LipschitzWith (Real.toNNReal (1 / 16 / ℓ)) (cornerAngle L ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  exact abs_cornerAngle_sub_le hL hℓ hℓ (le_cutDist L ℓ p) (le_cutDist L ℓ q)

/-- The gradient of the corner angle is at most `1 / (8 r)`. -/
theorem norm_fderiv_cornerAngle_le (hL : 0 < L) (hℓ : 0 < ℓ) (q : ℝ × ℝ) :
    ‖fderiv ℝ (cornerAngle L ℓ) q‖ ≤ 1 / 8 * (cutDist L ℓ q)⁻¹ := by
  have hr : 0 < cutDist L ℓ q := hℓ.trans_le (le_cutDist L ℓ q)
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [(continuous_cutDist L ℓ).continuousAt.eventually
    (lt_mem_nhds (half_lt_self hr))] with p hp
  rw [Real.norm_eq_abs, ← dist_eq_norm]
  refine (abs_cornerAngle_sub_le hL hℓ (half_pos hr) hp.le (half_lt_self hr).le).trans
    (le_of_eq ?_)
  field_simp
  ring

/-! ### The angle far from the diagonal -/

/-- The angle that localizes to the region far from the diagonal. -/
noncomputable def farAngle (L ℓ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.pi / 2 * (max 1 (min (2 * cutDist L ℓ p) |p.2 - p.1| / cutDist L ℓ p) - 1)

theorem farAngle_nonneg (L ℓ : ℝ) (p : ℝ × ℝ) : 0 ≤ farAngle L ℓ p :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _))

theorem farAngle_eq_zero (hℓ : 0 < ℓ) {p : ℝ × ℝ} (hp : |p.2 - p.1| ≤ cutDist L ℓ p) :
    farAngle L ℓ p = 0 := by
  have hr : 0 < cutDist L ℓ p := hℓ.trans_le (le_cutDist L ℓ p)
  have h1 : min (2 * cutDist L ℓ p) |p.2 - p.1| / cutDist L ℓ p ≤ 1 := by
    rw [div_le_one hr]; exact (min_le_right _ _).trans hp
  rw [farAngle, max_eq_left h1, sub_self, mul_zero]

theorem farAngle_eq_pi_div_two (hℓ : 0 < ℓ) {p : ℝ × ℝ}
    (hp : 2 * cutDist L ℓ p ≤ |p.2 - p.1|) : farAngle L ℓ p = Real.pi / 2 := by
  have hr : 0 < cutDist L ℓ p := hℓ.trans_le (le_cutDist L ℓ p)
  rw [farAngle, min_eq_left hp, mul_div_assoc, div_self hr.ne', mul_one,
    max_eq_right (by norm_num)]
  ring

theorem abs_farAngle_sub_le (hL : 0 < L) (hℓ : 0 < ℓ) (p q : ℝ × ℝ) :
    |farAngle L ℓ p - farAngle L ℓ q| ≤ 2 * Real.pi * (cutDist L ℓ q)⁻¹ * dist p q := by
  set r := cutDist L ℓ p with hr
  set r' := cutDist L ℓ q with hr'
  have h0 : 0 < r := hℓ.trans_le (le_cutDist L ℓ p)
  have h0' : 0 < r' := hℓ.trans_le (le_cutDist L ℓ q)
  set m := min (2 * r) |p.2 - p.1| with hm
  set m' := min (2 * r') |q.2 - q.1| with hm'
  have hπ := Real.pi_pos
  have h1 : farAngle L ℓ p - farAngle L ℓ q =
      Real.pi / 2 * (max 1 (m / r) - max 1 (m' / r')) := by
    simp only [farAngle, ← hr, ← hr', ← hm, ← hm']; ring
  have h2 : |max 1 (m / r) - max 1 (m' / r')| ≤ |m / r - m' / r'| := by
    rw [max_comm 1, max_comm 1]
    exact abs_max_sub_max_le_abs _ _ _
  have hrr : |r - r'| ≤ dist p q := abs_cutDist_sub_le hL hℓ p q
  have htt : |(|p.2 - p.1| - |q.2 - q.1|)| ≤ 2 * dist p q := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    have h3 := abs_fst_sub_le_dist p q
    have h4 := abs_snd_sub_le_dist p q
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hmm : |m - m'| ≤ 2 * dist p q := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ htt)
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hm0 : 0 ≤ m := le_min (by positivity) (abs_nonneg _)
  have hm2 : m / r ≤ 2 := by rw [div_le_iff₀ h0]; exact min_le_left _ _
  have h5 : m / r - m' / r' = (m / r * (r' - r) + (m - m')) / r' := by
    field_simp
    ring
  have h6 : |m / r - m' / r'| ≤ 4 * dist p q / r' := by
    rw [h5, abs_div, abs_of_pos h0']
    gcongr
    calc |m / r * (r' - r) + (m - m')| ≤ m / r * |r - r'| + |m - m'| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (div_nonneg hm0 h0.le), abs_sub_comm r']
      _ ≤ 2 * dist p q + 2 * dist p q := by gcongr
      _ = _ := by ring
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  calc Real.pi / 2 * |max 1 (m / r) - max 1 (m' / r')|
      ≤ Real.pi / 2 * (4 * dist p q / r') := by gcongr; exact h2.trans h6
    _ = _ := by field_simp; ring

theorem farAngle_lipschitz (hL : 0 < L) (hℓ : 0 < ℓ) :
    LipschitzWith (Real.toNNReal (2 * Real.pi * ℓ⁻¹)) (farAngle L ℓ) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hπ := Real.pi_pos
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  refine (abs_farAngle_sub_le hL hℓ p q).trans ?_
  have := inv_anti₀ hℓ (le_cutDist L ℓ q)
  gcongr

/-- The gradient of the far angle is at most `2 π / r`. -/
theorem norm_fderiv_farAngle_le (hL : 0 < L) (hℓ : 0 < ℓ) (q : ℝ × ℝ) :
    ‖fderiv ℝ (farAngle L ℓ) q‖ ≤ 2 * Real.pi * (cutDist L ℓ q)⁻¹ := by
  have hr : 0 < cutDist L ℓ q := hℓ.trans_le (le_cutDist L ℓ q)
  have hπ := Real.pi_pos
  refine norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, ← dist_eq_norm]
  exact abs_farAngle_sub_le hL hℓ p q

/-- The far angle is locally constant for `|t| < r`. -/
theorem fderiv_farAngle_eq_zero (hℓ : 0 < ℓ) {q : ℝ × ℝ} (hq : |q.2 - q.1| < cutDist L ℓ q) :
    fderiv ℝ (farAngle L ℓ) q = 0 := by
  have h1 : ∀ᶠ p in 𝓝 q, |p.2 - p.1| < cutDist L ℓ p :=
    ContinuousAt.eventually_lt (by fun_prop) (continuous_cutDist L ℓ).continuousAt hq
  have h2 : farAngle L ℓ =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [h1] with p hp using farAngle_eq_zero hℓ hp.le
  rw [h2.fderiv_eq]
  simp

/-! ### The cutoff functions -/

/-- The cutoff function of the corners. -/
noncomputable def cornerCut (L ℓ : ℝ) (p : ℝ × ℝ) : ℝ := Real.sin (cornerAngle L ℓ p)

/-- The cutoff function of the strip along the diagonal. -/
noncomputable def middleCut (L ℓ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos (cornerAngle L ℓ p) * Real.cos (farAngle L ℓ p)

theorem cornerCut_mem (hL : 0 < L) (hℓ : 0 < ℓ) : cornerCut L ℓ ∈ boundedLip :=
  ⟨_, 1, Real.lipschitzWith_sin.comp (cornerAngle_lipschitz hL hℓ), fun _ => Real.abs_sin_le_one _⟩

theorem middleCut_mem (hL : 0 < L) (hℓ : 0 < ℓ) : middleCut L ℓ ∈ boundedLip :=
  boundedLip_mul
    ⟨_, 1, Real.lipschitzWith_cos.comp (cornerAngle_lipschitz hL hℓ),
      fun _ => Real.abs_cos_le_one _⟩
    ⟨_, 1, Real.lipschitzWith_cos.comp (farAngle_lipschitz hL hℓ), fun _ => Real.abs_cos_le_one _⟩

theorem middleCut_eq_zero_of_cutDist (hℓ : 0 < ℓ) {p : ℝ × ℝ} (hp : cutDist L ℓ p = ℓ) :
    middleCut L ℓ p = 0 := by
  rw [middleCut, cornerAngle_eq_pi_div_two hℓ hp, Real.cos_pi_div_two, zero_mul]

theorem middleCut_eq_zero_of_far (hℓ : 0 < ℓ) {p : ℝ × ℝ}
    (hp : 2 * cutDist L ℓ p ≤ |p.2 - p.1|) : middleCut L ℓ p = 0 := by
  rw [middleCut, farAngle_eq_pi_div_two hℓ hp, Real.cos_pi_div_two, mul_zero]

theorem cornerCut_eq_zero (hℓ : 0 < ℓ) {p : ℝ × ℝ}
    (hp : ℓ * Real.exp (8 * Real.pi) ≤ cutDist L ℓ p) : cornerCut L ℓ p = 0 := by
  rw [cornerCut, cornerAngle_eq_zero hℓ hp, Real.sin_zero]

end Angles

/-- The algebra behind the localization of a gradient. -/
theorem localization_algebra {S T S' T' a b d g : ℝ} (h : S ^ 2 + T ^ 2 = 1)
    (h' : S' ^ 2 + T' ^ 2 = 1) :
    (S * d + g * (T * a)) ^ 2 + (T * T' * d + g * (T * (-S' * b) + T' * (-S * a))) ^ 2 ≤
      d ^ 2 + (a ^ 2 + b ^ 2) * g ^ 2 := by
  have hT : T ^ 2 ≤ 1 := by nlinarith [sq_nonneg S]
  have key : (S * d + g * (T * a)) ^ 2 + (T * T' * d + g * (T * (-S' * b) + T' * (-S * a))) ^ 2 +
      (T * S' * d + g * (T * (T' * b) + S' * (-S * a))) ^ 2 =
      (S ^ 2 + T ^ 2 * (S' ^ 2 + T' ^ 2)) * d ^ 2 +
        (T ^ 2 * a ^ 2 + (S ^ 2 * a ^ 2 + T ^ 2 * b ^ 2) * (S' ^ 2 + T' ^ 2)) * g ^ 2 +
        2 * d * g * (S * T * a * (1 - (S' ^ 2 + T' ^ 2))) := by ring
  rw [h', mul_one, mul_one, h, sub_self, mul_zero, mul_zero, add_zero, one_mul] at key
  have h1 : T ^ 2 * a ^ 2 + (S ^ 2 * a ^ 2 + T ^ 2 * b ^ 2) = a ^ 2 + T ^ 2 * b ^ 2 := by
    linear_combination a ^ 2 * h
  rw [h1] at key
  have h2 : T ^ 2 * b ^ 2 * g ^ 2 ≤ b ^ 2 * g ^ 2 := by
    have := mul_le_mul_of_nonneg_right hT (mul_nonneg (sq_nonneg b) (sq_nonneg g))
    linarith
  have h3 := sq_nonneg (T * S' * d + g * (T * (T' * b) + S' * (-S * a)))
  linarith

/-- **Localization inequality** for the derivative in a direction `v`. -/
theorem localization_direction {L ℓ : ℝ} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g p) (h1 : DifferentiableAt ℝ (cornerAngle L ℓ) p)
    (h2 : DifferentiableAt ℝ (farAngle L ℓ) p) (v : ℝ × ℝ) :
    fderiv ℝ (fun p => cornerCut L ℓ p * g p) p v ^ 2 +
        fderiv ℝ (fun p => middleCut L ℓ p * g p) p v ^ 2 ≤
      fderiv ℝ g p v ^ 2 +
        (fderiv ℝ (cornerAngle L ℓ) p v ^ 2 + fderiv ℝ (farAngle L ℓ) p v ^ 2) * g p ^ 2 := by
  have h3 : fderiv ℝ (fun p => cornerCut L ℓ p * g p) p v =
      Real.sin (cornerAngle L ℓ p) * fderiv ℝ g p v +
        g p * (Real.cos (cornerAngle L ℓ p) * fderiv ℝ (cornerAngle L ℓ) p v) := by
    rw [show (fun p => cornerCut L ℓ p * g p) =
      (fun p => Real.sin (cornerAngle L ℓ p)) * g from rfl]
    rw [(h1.hasFDerivAt.sin.mul hg.hasFDerivAt).fderiv]
    simp
  have h4 : fderiv ℝ (fun p => middleCut L ℓ p * g p) p v =
      Real.cos (cornerAngle L ℓ p) * Real.cos (farAngle L ℓ p) * fderiv ℝ g p v +
        g p * (Real.cos (cornerAngle L ℓ p) *
            (-Real.sin (farAngle L ℓ p) * fderiv ℝ (farAngle L ℓ) p v) +
          Real.cos (farAngle L ℓ p) *
            (-Real.sin (cornerAngle L ℓ p) * fderiv ℝ (cornerAngle L ℓ) p v)) := by
    rw [show (fun p => middleCut L ℓ p * g p) =
      ((fun p => Real.cos (cornerAngle L ℓ p)) * (fun p => Real.cos (farAngle L ℓ p))) * g from rfl]
    rw [((h1.hasFDerivAt.cos.mul h2.hasFDerivAt.cos).mul hg.hasFDerivAt).fderiv]
    simp
    ring
  rw [h3, h4]
  exact localization_algebra (Real.sin_sq_add_cos_sq _) (Real.sin_sq_add_cos_sq _)

end IsingParticleCounting
