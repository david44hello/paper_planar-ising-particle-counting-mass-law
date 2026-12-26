-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.TraceIter

@[expose] public section

/-!
# The numbers in the comparison of the interval with the strip

With `z = u^(-1/120)` all lengths and times are between powers of `z`: the length `L₀ ~ z^144`, the padding `D₀ ~ z^132`, the time `T ~ z^126`,
and logarithms are at most linear in `z`. So the error terms of the comparison tend to zero with the field.
-/

namespace IsingParticleCounting

open Filter Topology

/-- The two error terms, for large `z`. -/
theorem eventually_error_le (C Ch Cc : ℝ) {c η ε : ℝ} (hc : 0 < c) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, Ch * Real.exp (-(η * z)) + (5 + 16 * Cc * z ^ 300) * (10 * C) * Real.exp (-(c / 2 * z)) ≤ ε := by
  have hexp : ∀ {a : ℝ}, 0 < a → ∀ k : ℕ, Tendsto (fun z : ℝ => z ^ k * Real.exp (-(a * z))) atTop (𝓝 0) := by
    intro a ha k
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
    have h2 := h1.const_mul ((a ^ k)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun z => ?_
    simp only [Function.comp_apply, id, mul_pow]
    have := (pow_pos ha k).ne'
    field_simp
  have h1 := (hexp hη 0).const_mul Ch
  have h2 := (hexp (half_pos hc) 0).const_mul (50 * C)
  have h3 := (hexp (half_pos hc) 300).const_mul (160 * Cc * C)
  have h4 := (h1.add h2).add h3
  simp only [mul_zero, add_zero] at h4
  filter_upwards [h4.eventually_le_const hε] with z hz
  refine le_trans (le_of_eq ?_) hz
  ring

/-- The exponent of the heat trace above the shifted level. -/
theorem heat_exponent_le {K b η w z T σ : ℝ} (hη : 0 < η) (hz1 : 1 ≤ z) (hw : 0 < w) (hwz : w * z ^ 80 = 1)
    (hw1 : (b + η) * w ≤ 1) (hT : z ^ 126 ≤ T) (hσ : σ ≤ 152 * K * z) (hσ0 : 0 ≤ σ) (hzη : 1368 * K / η ≤ z) :
    (8 + b * w) * (2 * T) + -(2 * T - σ) * (8 + b * w + η * w) ≤ -(η * z) := by
  have hz0 : 0 < z := by linarith
  have h1 : (8 + b * w) * (2 * T) + -(2 * T - σ) * (8 + b * w + η * w) = -(2 * (η * (w * T))) + σ * (8 + (b + η) * w) := by ring
  rw [h1]
  have h2 : z ^ 46 ≤ w * T := by
    have h3 : w * z ^ 126 = z ^ 46 := by
      rw [show (126 : ℕ) = 80 + 46 by norm_num, pow_add, ← mul_assoc, hwz, one_mul]
    rw [← h3]
    exact mul_le_mul_of_nonneg_left hT hw.le
  have h4 : σ * (8 + (b + η) * w) ≤ 9 * σ := by
    have := mul_le_mul_of_nonneg_left hw1 hσ0
    linarith
  have h5 : 1368 * K ≤ η * z := by
    have := (div_le_iff₀ hη).1 hzη
    linarith
  have h6 : 9 * σ ≤ η * z ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_right h5 hz0.le
    have h8 : η * z * z = η * z ^ 2 := by ring
    linarith
  have h7 : z ^ 2 ≤ z ^ 46 := pow_le_pow_right₀ hz1 (by norm_num)
  have h8 : z ≤ z ^ 46 := le_self_pow₀ hz1 (by norm_num)
  have h9 := mul_le_mul_of_nonneg_left h2 hη.le
  have h10 := mul_le_mul_of_nonneg_left h7 hη.le
  have h11 := mul_le_mul_of_nonneg_left h8 hη.le
  linarith

/-- The exponent of the error of the mixing. -/
theorem mixing_exponent_le {C c b η w z T D : ℝ} (hC : 0 < C) (hc : 0 < c) (hη : 0 < η) (hz1 : 1 ≤ z) (hw : 0 < w)
    (hw1 : (b + η) * w ≤ 1) (hT : T ≤ (5 * C + 1) * z ^ 126 + 1) (hD : z ^ 132 ≤ D) (hzc : 72 * (5 * C + 1) / c ≤ z) (hT0 : 0 ≤ T) :
    (8 + b * w) * (2 * T) + -c * D ≤ -(c / 2 * z) := by
  have h5 : 8 + b * w ≤ 9 := by have := mul_nonneg hη.le hw.le; linarith
  have h6 : T ≤ 2 * ((5 * C + 1) * z ^ 126) := by
    have : 1 ≤ (5 * C + 1) * z ^ 126 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hz1)
    linarith
  have h7 : (8 + b * w) * (2 * T) ≤ 9 * (2 * T) := mul_le_mul_of_nonneg_right h5 (by linarith)
  have h8 : 72 * (5 * C + 1) ≤ c * z := by
    have := (div_le_iff₀ hc).1 hzc
    linarith
  have h9 : 72 * ((5 * C + 1) * z ^ 126) ≤ c * z ^ 127 := by
    have h10 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ z ^ 126 by positivity)
    rw [mul_assoc c, ← pow_succ', mul_assoc] at h10
    exact h10
  have h10 : c * z ^ 127 ≤ c * D :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hz1 (by norm_num : 127 ≤ 132)).trans hD) hc.le
  have h12 : c * z ≤ c * D := mul_le_mul_of_nonneg_left ((le_self_pow₀ hz1 (by norm_num)).trans hD) hc.le
  linarith

/-- **The numbers of the comparison.** -/
theorem eventually_numbers {C c Ch K Cc b η ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hCh : 0 < Ch) (hK : 0 < K) (hCc : 0 < Cc)
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ T : ℕ, 1 ≤ T ∧ C * aU u ((2 * L0 u : ℕ) : ℝ) ≤ D0 u ∧ C * aU u (L0 u) ≤ T ∧
      C * Real.exp (-c * D0 u) ≤ 1 / 2 ∧ mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ) ≤ 9 ∧
      u ^ (-(9 / 8 : ℝ)) ≤ ((L0 u + 2 * D0 u : ℕ) : ℝ) ∧ ((L0 u + 2 * D0 u : ℕ) : ℝ) ≤ 4 * u ^ (-(5 / 4 : ℝ)) ∧
      K * Real.log (2 + ((L0 u + 2 * D0 u : ℕ) : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) ∧ K * Real.log (2 + ((L0 u + 2 * D0 u : ℕ) : ℝ)) ≤ 2 * T ∧
      Real.exp ((mu + b * u ^ (2 / 3 : ℝ)) * (2 * T)) *
        (Real.exp (-(2 * T - K * Real.log (2 + ((L0 u + 2 * D0 u : ℕ) : ℝ))) * (mu + b * u ^ (2 / 3 : ℝ) + η * u ^ (2 / 3 : ℝ))) * Ch +
          (4 + (1 + Cc * ((L0 u + 2 * D0 u : ℕ) : ℝ) ^ 2)) * (10 * (C * Real.exp (-c * D0 u)))) ≤ ε := by
  have hz : Tendsto (fun u : ℝ => u ^ (-(1 / 120 : ℝ))) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  have hsmall : ∀ᶠ z : ℝ in atTop, C * Real.exp (-(c * z)) ≤ 1 / 2 := by
    have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero).comp (tendsto_id.const_mul_atTop hc)).const_mul C
    rw [mul_zero] at h1
    exact h1.eventually_le_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num), hz.eventually (eventually_error_le C Ch Cc hc hη hε),
    hz.eventually hsmall, hz.eventually (eventually_ge_atTop 2), hz.eventually (eventually_ge_atTop (10 * C)),
    hz.eventually (eventually_ge_atTop (152 * K)), hz.eventually (eventually_ge_atTop (b + η)),
    hz.eventually (eventually_ge_atTop (1368 * K / η)), hz.eventually (eventually_ge_atTop (72 * (5 * C + 1) / c))]
    with u hu0 hu1 herr hhalf hz2 hzC hzK hzb hzη hzc
  have hu : 0 < u := hu0
  have hule : u ≤ 1 := hu1.2.le
  -- all powers of the field in terms of `z`
  have hpow : ∀ (r : ℝ) (k : ℕ), r = -(1 / 120 : ℝ) * k → u ^ r = (u ^ (-(1 / 120 : ℝ))) ^ k := fun r k hr => by
    rw [hr, Real.rpow_mul hu.le, Real.rpow_natCast]
  have e21 := hpow (-(21 / 20)) 126 (by norm_num)
  have e11 := hpow (-(11 / 10)) 132 (by norm_num)
  have e6 := hpow (-(6 / 5)) 144 (by norm_num)
  have e5 := hpow (-(5 / 4)) 150 (by norm_num)
  have e9 := hpow (-(9 / 8)) 135 (by norm_num)
  have e4 := hpow (-(1 / 4)) 30 (by norm_num)
  have e23 : u ^ (2 / 3 : ℝ) * (u ^ (-(1 / 120 : ℝ))) ^ 80 = 1 := by
    rw [← hpow (-(2 / 3)) 80 (by norm_num), ← Real.rpow_add hu]; norm_num
  have hLlow : u ^ (-(6 / 5 : ℝ)) ≤ L0 u := Nat.le_ceil _
  have hLup : (L0 u : ℝ) ≤ u ^ (-(6 / 5 : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hDlow : u ^ (-(11 / 10 : ℝ)) ≤ D0 u := Nat.le_ceil _
  have hDup : (D0 u : ℝ) ≤ u ^ (-(11 / 10 : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have haU := aU_L0_le hu hule
  have haU2 : aU u ((2 * L0 u : ℕ) : ℝ) ≤ 2 * aU u (L0 u) := aU_double (Nat.zero_le _) hu hule
  have hcast : ((L0 u + 2 * D0 u : ℕ) : ℝ) = L0 u + 2 * D0 u := by push_cast; ring
  rw [hcast]
  have hw : 0 < u ^ (2 / 3 : ℝ) := by positivity
  rw [e21] at haU
  rw [e6] at hLlow hLup
  rw [e11] at hDlow hDup
  rw [e5, e9, e4]
  generalize u ^ (2 / 3 : ℝ) = w at *
  generalize u ^ (-(1 / 120 : ℝ)) = z at *
  generalize (L0 u : ℝ) = L at *
  generalize (D0 u : ℝ) = D at *
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hmono : ∀ {i j : ℕ}, i ≤ j → z ^ i ≤ z ^ j := fun h => pow_le_pow_right₀ hz1 h
  have hstep : ∀ {k : ℕ} {r : ℝ}, r ≤ z → r * z ^ k ≤ z ^ (k + 1) := fun {k r} h => by
    rw [pow_succ, mul_comm (z ^ k)]; exact mul_le_mul_of_nonneg_right h (by positivity)
  have hone : ∀ k : ℕ, 1 ≤ z ^ k := fun k => one_le_pow₀ hz1
  have hmu : mu = 8 := by norm_num [mu, kappa]
  rw [hmu]
  -- the time
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈(5 * C + 1) * z ^ 126⌉₊ := ⟨_, rfl⟩
  have hTlow : (5 * C + 1) * z ^ 126 ≤ T := by rw [hT]; exact Nat.le_ceil _
  have hTup : (T : ℝ) ≤ (5 * C + 1) * z ^ 126 + 1 := by rw [hT]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hT126 : z ^ 126 ≤ T := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) hC.le) (hone 126 |>.trans' zero_le_one)
    nlinarith
  have hT1 : (1 : ℝ) ≤ T := (hone 126).trans hT126
  -- the width
  have hw1 : (b + η) * w ≤ 1 := by
    have h1 : (b + η) * w ≤ z ^ 80 * w := mul_le_mul_of_nonneg_right (hzb.trans (by simpa using hmono (show 1 ≤ 80 by norm_num))) hw.le
    linarith [mul_comm (z ^ 80) w]
  have hwidth_low : z ^ 135 ≤ L + 2 * D := by
    have h1 := hmono (show 135 ≤ 144 by norm_num)
    have h2 := hone 132
    linarith
  have hwidth_up : L + 2 * D ≤ 4 * z ^ 150 := by
    have h1 := hmono (show 132 ≤ 144 by norm_num)
    have h2 := hone 144
    have h3 : 2 * z ^ 144 ≤ z ^ 145 := hstep hz2
    have h4 := hmono (show 145 ≤ 150 by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log (2 + (L + 2 * D)) := Real.log_nonneg (by linarith [hone 135])
  have hlog : Real.log (2 + (L + 2 * D)) ≤ 152 * z := by
    have h1 : 2 + (L + 2 * D) ≤ 6 * z ^ 150 := by linarith [hone 150]
    have h2 : Real.log (2 + (L + 2 * D)) ≤ Real.log 6 + 150 * Real.log z := by
      have h3 := Real.log_le_log (by linarith [hone 135]) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
      exact_mod_cast h3
    have h4 : Real.log 6 ≤ 2 := by
      have h5 : (6 : ℝ) ≤ Real.exp 2 := by
        have h6 := Real.exp_one_gt_d9
        have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h7]; nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).2 h5
    have h8 : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz0).trans (by linarith)
    linarith
  have hs : K * Real.log (2 + (L + 2 * D)) ≤ 152 * K * z := by
    have := mul_le_mul_of_nonneg_left hlog hK.le
    linarith
  have hs30 : K * Real.log (2 + (L + 2 * D)) ≤ z ^ 30 := by
    have h1 : 152 * K * z ^ 1 ≤ z ^ 2 := hstep hzK
    have h2 := hmono (show 2 ≤ 30 by norm_num)
    rw [pow_one] at h1
    linarith
  have hDz : z ≤ D := by
    have := hmono (show 1 ≤ 132 by norm_num)
    rw [pow_one] at this
    linarith
  refine ⟨T, by exact_mod_cast hT1, ?_, ?_, ?_, by linarith, hwidth_low, hwidth_up, hs30, ?_, ?_⟩
  · have h1 : C * aU u ((2 * L0 u : ℕ) : ℝ) ≤ 10 * C * z ^ 126 := by
      have h2 := mul_le_mul_of_nonneg_left (haU2.trans (mul_le_mul_of_nonneg_left haU (by norm_num : (0 : ℝ) ≤ 2))) hC.le
      linarith
    have h3 : 10 * C * z ^ 126 ≤ z ^ 127 := hstep hzC
    have h4 := hmono (show 127 ≤ 132 by norm_num)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left haU hC.le
    have h2 : 0 ≤ z ^ 126 := by positivity
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le) hhalf
    have := mul_le_mul_of_nonneg_left hDz hc.le
    linarith
  · have h1 := hmono (show 30 ≤ 126 by norm_num)
    linarith
  · refine le_trans ?_ herr
    rw [mul_add]
    refine add_le_add ?_ ?_
    · -- the heat trace above the shifted level
      rw [← mul_assoc, ← Real.exp_add, mul_comm Ch]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (heat_exponent_le hη hz1 hw e23 hw1 hT126 hs (mul_nonneg hK.le hlog0) hzη)) hCh.le
    · -- the error of the mixing
      have h2 : 0 ≤ L + 2 * D := le_trans (by positivity) hwidth_low
      have h4 := mixing_exponent_le hC hc hη hz1 hw hw1 hTup hDlow hzc (Nat.cast_nonneg T)
      have h3 : 4 + (1 + Cc * (L + 2 * D) ^ 2) ≤ 5 + 16 * Cc * z ^ 300 := by
        have h1 : (L + 2 * D) ^ 2 ≤ 16 * z ^ 300 := by
          calc (L + 2 * D) ^ 2 ≤ (4 * z ^ 150) ^ 2 := pow_le_pow_left₀ h2 hwidth_up 2
            _ = _ := by rw [mul_pow, ← pow_mul]; norm_num
        have := mul_le_mul_of_nonneg_left h1 hCc.le
        linarith
      have h5 : Real.exp ((8 + b * w) * (2 * T)) * ((4 + (1 + Cc * (L + 2 * D) ^ 2)) * (10 * (C * Real.exp (-c * D)))) =
          (4 + (1 + Cc * (L + 2 * D) ^ 2)) * (10 * C) * Real.exp ((8 + b * w) * (2 * T) + -c * D) := by
        rw [Real.exp_add]
        generalize Real.exp ((8 + b * w) * (2 * T)) = x
        generalize Real.exp (-c * D) = y
        generalize (4 + (1 + Cc * (L + 2 * D) ^ 2)) = v
        ring
      rw [h5]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)

end IsingParticleCounting
