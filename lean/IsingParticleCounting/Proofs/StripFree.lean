-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.StripHeat
public import IsingParticleCounting.Proofs.StripModes
public import IsingParticleCounting.Proofs.StripSimilar

@[expose] public section

/-!
# The energies of the strip without a field, the coarse count and the heat trace

Without a field the energies of the strip are the sums of the energies of even numbers of distinct modes. With the domination
`StripDom` this gives the bound `C (2W)²` for the number of energies up to `9`, and a bound for the heat trace at times of the order
of the logarithm of the width.
-/

namespace IsingParticleCounting

open Finset Filter Topology

/-- **The single energies.** For large `R` the energies without a field are the sums over the even subsets of `N + 1` numbers `e m`,
each at least `3`, and at least of the order `1 + (m + 1) R / N` if `N ≥ R`. -/
theorem exists_strip_modes : ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → ∃ e : Fin (N + 1) → ℝ,
    (∀ m, 3 ≤ e m) ∧ (R ≤ N → ∀ m : Fin (N + 1), c * (1 + ((m : ℕ) + 1) * R / N) ≤ e m) ∧
    ∀ f : ℝ → ℝ, ∑ i, f (stripEnergy 0 R N i) =
      ∑ S ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter (Even ·.card), f (∑ m ∈ S, e m) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 5, tendsto_kappaR.eventually (eventually_ge_nhds (show (3 : ℝ) < 4 by norm_num)),
    tendsto_kappaR.eventually (eventually_le_nhds (show (4 : ℝ) < 5 by norm_num))] with R hR hk3 hk5 N hN
  have hR1 : 1 ≤ R := by omega
  have hR5 : (5 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨f⟩ := exists_stripFrame hR1 hN
  have h3 : ∀ m, 3 ≤ f.e m := fun m => hk3.trans (f.lt_e m).le
  refine ⟨f.e, h3, fun hRN m => ?_, fun g => ?_⟩
  · obtain ⟨hk0, hkpi, hq⟩ := f.k_spec m
    have h1 := momentum_ge hR1 hk0 hkpi hq
    have hRN' : (R : ℝ) ≤ N := by exact_mod_cast hRN
    have h2 : f.k m / Real.pi ≤ f.e m / R := by
      refine Proofs.gamma_ge_k_div_pi (div_nonneg (by linarith [h3 m]) hR0.le) hk0.le hkpi.le ?_ ?_
      · rw [f.cosh_e]
        have h4 : Real.cosh (kappaR R / R) ≤ 2 := by
          have h5 : kappaR R / R ≤ 1 := by rw [div_le_one hR0]; linarith
          have h6 : 0 ≤ kappaR R / R := div_nonneg (by linarith) hR0.le
          refine (Real.cosh_le_exp_half_sq _).trans ?_
          have h7 : (kappaR R / R) ^ 2 / 2 ≤ Real.log 2 := by
            have := Real.log_two_gt_d9
            nlinarith
          calc Real.exp ((kappaR R / R) ^ 2 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h7
            _ = 2 := Real.exp_log (by norm_num)
        have h5 := Real.sin_sq_le_one (f.k m / 2)
        linarith
      · rw [f.cosh_e]
        linarith [Real.one_le_cosh (kappaR R / R)]
    have h4 : ((m : ℕ) + 1 : ℝ) * R / N ≤ 2 * f.e m := by
      rw [div_le_iff₀ hN0]
      rw [div_le_div_iff₀ Real.pi_pos hR0] at h2
      have h5 : (N : ℝ) + R / 4 + 3 ≤ 2 * N := by linarith
      have h6 : ((m : ℕ) + 1 : ℝ) * Real.pi ≤ f.k m * (2 * N) := h1.trans (mul_le_mul_of_nonneg_left h5 hk0.le)
      have h7 : ((m : ℕ) + 1 : ℝ) * R * Real.pi ≤ 2 * f.e m * N * Real.pi := by nlinarith
      exact le_of_mul_le_mul_right h7 Real.pi_pos
    linarith [h3 m]
  · rw [sum_stripEnergy_zero hR1 hN f g]
    refine (Finset.sum_subtype _ (fun S => ?_) fun S => g (∑ m ∈ S, f.e m)).symm
    simp

/-! ## Small powers and the widths -/

theorem exists_small_rpow_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ u₁ : ℝ, 0 < u₁ ∧ u₁ ≤ 1 ∧ ∀ u : ℝ, 0 < u → u ≤ u₁ → u ^ a ≤ ε := by
  refine ⟨min 1 (ε ^ (1 / a)), lt_min one_pos (Real.rpow_pos_of_pos hε _), min_le_left _ _, fun u hu hu1 => ?_⟩
  calc u ^ a ≤ (ε ^ (1 / a)) ^ a := Real.rpow_le_rpow hu.le (hu1.trans (min_le_right _ _)) ha.le
    _ = ε := by rw [← Real.rpow_mul hε.le, one_div_mul_cancel ha.ne', Real.rpow_one]

/-- The width is large if the field is small. -/
theorem four_le_width {u x : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 4) (h : u ^ (-(9 / 8 : ℝ)) ≤ x) : 4 ≤ x := by
  refine le_trans ?_ h
  have h1 : u ^ (-(1 : ℝ)) ≤ u ^ (-(9 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hu (by linarith) (by norm_num)
  refine le_trans ?_ h1
  rw [Real.rpow_neg_one, le_inv_comm₀ (by norm_num) hu]
  linarith

/-- `u + u² x ≤ 5 u^(3/4)` for `x ≤ 4 u^(-5/4)`. -/
theorem strip_error_le {u x : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (h : x ≤ 4 * u ^ (-(5 / 4 : ℝ))) : u + u ^ 2 * x ≤ 5 * u ^ (3 / 4 : ℝ) := by
  have h1 : u ≤ u ^ (3 / 4 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num)
  have h2 : u ^ 2 * u ^ (-(5 / 4 : ℝ)) = u ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu]; norm_num
  have h3 := mul_le_mul_of_nonneg_left h (sq_nonneg u)
  nlinarith

/-- The facts on the actual half-widths that hold for all large `R`. -/
theorem widths_eventually {W : ℝ} (hW : 2 ≤ W) {WR : ℕ → ℝ} {N : ℕ → ℕ} (h : StripWidths W WR N) :
    ∀ᶠ R : ℕ in atTop, 1 ≤ R ∧ 1 ≤ WR R ∧ WR R ≤ 2 * W ∧ |(N R : ℝ) - 2 * WR R * R| ≤ 1 ∧ 1 ≤ N R ∧ R ≤ N R ∧
      (N R : ℝ) / R ≤ 5 * W := by
  filter_upwards [eventually_ge_atTop 1, h.1.eventually (eventually_ge_nhds (show (1 : ℝ) < W by linarith)),
    h.1.eventually (eventually_le_nhds (show W < 2 * W by linarith)), h.2] with R hR h1 h2 h3
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h4 := abs_le.1 h3
  have h5 : (R : ℝ) ≤ N R := by nlinarith
  have h6 : R ≤ N R := by exact_mod_cast h5
  refine ⟨hR, h1, h2, h3, hR.trans h6, h6, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  have h7 : WR R * R ≤ 2 * W * R := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h8 : (1 : ℝ) ≤ W * R := by nlinarith
  nlinarith [h4.2]

/-! ## The coarse count -/

/-- The even sets of modes with the sum of the energies at most `10`: at most `1 + G²`, where `G` counts the modes up to `10`. -/
theorem card_even_le {n : ℕ} {e : Fin n → ℝ} (h3 : ∀ m, 3 ≤ e m) :
    ((univ : Finset (Fin n)).powerset.filter (Even ·.card)).sum (fun S => if ∑ m ∈ S, e m ≤ 10 then (1 : ℝ) else 0) ≤
      1 + ((univ.filter fun m => e m ≤ 10).card : ℝ) ^ 2 := by
  classical
  set G := univ.filter fun m => e m ≤ 10 with hG
  have h1 : ((univ : Finset (Fin n)).powerset.filter (Even ·.card)).filter (fun S => ∑ m ∈ S, e m ≤ 10) ⊆
      insert ∅ ((G ×ˢ G).image fun x => {x.1, x.2}) := by
    intro S hS
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hS
    obtain ⟨hev, hle⟩ := hS
    have hcard : (S.card : ℝ) * 3 ≤ 10 := by
      have := card_nsmul_le_sum S e 3 fun m _ => h3 m
      rw [nsmul_eq_mul] at this
      linarith
    have hcard' : S.card ≤ 3 := by
      have : (S.card : ℝ) < 4 := by linarith
      have : S.card < 4 := by exact_mod_cast this
      omega
    rw [mem_insert]
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · exact Or.inl (card_eq_zero.1 h0)
    · right
      have h2 : S.card = 2 := by obtain ⟨r, hr⟩ := hev; omega
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 h2
      rw [sum_pair hpq] at hle
      rw [mem_image]
      refine ⟨(p, q), ?_, rfl⟩
      rw [mem_product, hG]
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by linarith [h3 q], by linarith [h3 p]⟩
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have h2 := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1))
  rw [card_product] at h2
  have h3 : ((((univ : Finset (Fin n)).powerset.filter (Even ·.card)).filter (fun S => ∑ m ∈ S, e m ≤ 10)).card : ℝ) ≤
      ((G.card * G.card + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  refine h3.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The coarse count.** At most `C (2W)²` energies of the strip are at most `9`, for all widths from `u^(-9/8)` to `4 u^(-5/4)`. -/
theorem strip_count_coarse (hdom : StripDom) : ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ,
    u ^ (-(9 / 8 : ℝ)) ≤ 2 * W → 2 * W ≤ 4 * u ^ (-(5 / 4 : ℝ)) → ∀ (WR : ℕ → ℝ) (N : ℕ → ℕ), StripWidths W WR N →
      ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) 9 : ℝ) ≤ C * (2 * W) ^ 2 := by
  obtain ⟨c, hc, hmodes⟩ := exists_strip_modes
  obtain ⟨C₀, u₀, hC₀, hu₀, hdom⟩ := hdom
  obtain ⟨u₁, hu₁, hu₁1, hpow⟩ := exists_small_rpow_le (show (0 : ℝ) < 3 / 4 by norm_num) (show 0 < 1 / (10 * C₀) by positivity)
  refine ⟨1 + (25 / c) ^ 2, min u₀ (min u₁ (1 / 4)), by positivity, by positivity, fun u hu hu' W hW1 hW2 WR N hWN => ?_⟩
  have h1 : u ≤ u₀ := hu'.trans (min_le_left _ _)
  have h2 : u ≤ u₁ := hu'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : u ≤ 1 / 4 := hu'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hW : 4 ≤ 2 * W := four_le_width hu h3 hW1
  have herr : C₀ * (u + u ^ 2 * (2 * W)) ≤ 1 / 2 := by
    have h4 := strip_error_le hu (h2.trans hu₁1) hW2
    have h5 := hpow u hu h2
    calc C₀ * (u + u ^ 2 * (2 * W)) ≤ C₀ * (5 * (1 / (10 * C₀))) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))) hC₀.le
      _ = 1 / 2 := by field_simp; norm_num
  filter_upwards [hmodes, hdom u hu h1 W hW1 hW2 WR N hWN, widths_eventually (by linarith) hWN] with R hm hd hw
  obtain ⟨hR1, -, -, -, hN1, hRN, hNR⟩ := hw
  obtain ⟨e, he3, hec, hsum⟩ := hm (N R) hN1
  have hR0 : (0 : ℝ) < R := by positivity
  have hN0 : (0 : ℝ) < N R := by exact_mod_cast hN1
  -- compare with the energies without a field
  have h4 : (stripCount u R (N R) 9 : ℝ) ≤ ∑ i, if stripEnergy 0 R (N R) i ≤ 10 then (1 : ℝ) else 0 := by
    unfold stripCount
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine Nat.cast_le.2 (card_le_card fun i hi => ?_)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    linarith [hd i, hi.2]
  refine h4.trans ?_
  rw [hsum fun x => if x ≤ 10 then (1 : ℝ) else 0]
  refine (card_even_le he3).trans ?_
  -- the modes up to 10
  have h5 : ((univ.filter fun m => e m ≤ 10).card : ℝ) ≤ 25 / c * (2 * W) := by
    have h6 : (univ.filter fun m => e m ≤ 10).card ≤ ⌊10 / c * (N R / R)⌋₊ := by
      have h7 : (univ.filter fun m => e m ≤ 10).card = ((univ.filter fun m => e m ≤ 10).image fun m : Fin (N R + 1) => m.val).card :=
        (card_image_of_injective _ Fin.val_injective).symm
      rw [h7, ← card_range ⌊10 / c * (N R / R)⌋₊]
      refine card_le_card fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
      have h8 := (hec hRN m).trans (mem_filter.1 hm).2
      rw [mem_range, ← Nat.succ_le_iff]
      refine Nat.le_floor ?_
      push_cast
      have h9 : ((m : ℕ) + 1 : ℝ) * R / N R ≤ 10 / c := by
        rw [le_div_iff₀ hc]
        nlinarith
      rw [div_le_iff₀ hN0] at h9
      rw [← mul_div_assoc, le_div_iff₀ hR0]
      exact h9
    calc ((univ.filter fun m => e m ≤ 10).card : ℝ) ≤ (⌊10 / c * (N R / R)⌋₊ : ℝ) := by exact_mod_cast h6
      _ ≤ 10 / c * (N R / R) := Nat.floor_le (by positivity)
      _ ≤ 10 / c * (5 * W) := mul_le_mul_of_nonneg_left hNR (by positivity)
      _ = _ := by ring
  have h6 : ((univ.filter fun m => e m ≤ 10).card : ℝ) ^ 2 ≤ (25 / c * (2 * W)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 2
  rw [mul_pow] at h6
  nlinarith

/-- The second half of `StripCountStatement`: widths comparable to `u^(-6/5)`. -/
theorem strip_count_coarse' (hdom : StripDom) : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ →
    ∃ C : ℝ, ∃ u₀ > 0, ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, c₁ * u ^ (-(6 / 5 : ℝ)) ≤ 2 * W →
      2 * W ≤ c₂ * u ^ (-(6 / 5 : ℝ)) → ∀ (WR : ℕ → ℝ) (N : ℕ → ℕ), Tendsto WR atTop (𝓝 W) →
      (∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1) →
      ∀ᶠ R : ℕ in atTop, (stripCount u R (N R) 9 : ℝ) ≤ C * (2 * W) ^ 2 := by
  intro c₁ c₂ hc₁ hc₂
  obtain ⟨C, u₀, hC, hu₀, h⟩ := strip_count_coarse hdom
  obtain ⟨u₁, hu₁, -, h1⟩ := exists_small_rpow_le (show (0 : ℝ) < 3 / 40 by norm_num) hc₁
  obtain ⟨u₂, hu₂, -, h2⟩ := exists_small_rpow_le (show (0 : ℝ) < 1 / 20 by norm_num) (show 0 < 4 / c₂ by have := hc₁.trans_le hc₂; positivity)
  refine ⟨C, min u₀ (min u₁ u₂), lt_min hu₀ (lt_min hu₁ hu₂), fun u hu hu' W hW1 hW2 WR N hWR hN => ?_⟩
  have hc₂0 := hc₁.trans_le hc₂
  refine h u hu (hu'.trans (min_le_left _ _)) W ?_ ?_ WR N ⟨hWR, hN⟩
  · refine le_trans ?_ hW1
    have h3 := h1 u hu (hu'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc u ^ (-(9 / 8 : ℝ)) = u ^ (3 / 40 : ℝ) * u ^ (-(6 / 5 : ℝ)) := by rw [← Real.rpow_add hu]; norm_num
      _ ≤ c₁ * u ^ (-(6 / 5 : ℝ)) := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hu.le _)
  · refine hW2.trans ?_
    have h3 := h2 u hu (hu'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc c₂ * u ^ (-(6 / 5 : ℝ)) = c₂ * u ^ (1 / 20 : ℝ) * u ^ (-(5 / 4 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hu]; norm_num
      _ ≤ c₂ * (4 / c₂) * u ^ (-(5 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc₂0.le) (Real.rpow_nonneg hu.le _)
      _ = _ := by rw [mul_div_cancel₀ _ hc₂0.ne']

/-- A strip of an integer width. -/
theorem stripWidths_int (L : ℕ) : StripWidths ((L : ℝ) / 2) (fun _ => (L : ℝ) / 2) fun R => L * R := by
  refine ⟨tendsto_const_nhds, Eventually.of_forall fun R => ?_⟩
  push_cast
  rw [mul_div_cancel₀ _ (two_ne_zero), sub_self, abs_zero]
  exact zero_le_one

/-- **The coarse count for strips of an integer width.** -/
theorem stripCoarse_of (hdom : StripDom) : StripCoarse := by
  obtain ⟨C, u₀, hC, hu₀, h⟩ := strip_count_coarse hdom
  refine ⟨C, u₀, hC, hu₀, fun u hu hu' L hL1 hL2 => ?_⟩
  have h2 : 2 * ((L : ℝ) / 2) = L := by ring
  have h1 := h u hu hu' ((L : ℝ) / 2) (by rwa [h2]) (by rwa [h2]) _ _ (stripWidths_int L)
  rwa [h2] at h1

/-! ## The heat trace -/

/-- `∑_{m < n} e^{-y (m + 1)} ≤ 1/y`. -/
theorem sum_exp_neg_le {y : ℝ} (hy : 0 < y) (n : ℕ) : ∑ m : Fin n, Real.exp (-(y * ((m : ℕ) + 1))) ≤ 1 / y := by
  have h1 : ∀ n : ℕ, ∑ m ∈ range n, Real.exp (-(y * ((m : ℕ) + 1))) ≤ 1 / y * (1 - Real.exp (-(y * n))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h2 : Real.exp (-(y * n)) = Real.exp y * Real.exp (-(y * ((n : ℝ) + 1))) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h4 := Real.exp_pos (-(y * ((n : ℝ) + 1)))
      push_cast
      rw [h2] at ih
      have h5 : 1 / y * ((Real.exp y - 1) * Real.exp (-(y * ((n : ℝ) + 1)))) ≥ Real.exp (-(y * ((n : ℝ) + 1))) := by
        have h6 : y * Real.exp (-(y * ((n : ℝ) + 1))) ≤ (Real.exp y - 1) * Real.exp (-(y * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) h4.le
        rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hy]
        linarith
      calc _ ≤ 1 / y * (1 - Real.exp y * Real.exp (-(y * ((n : ℝ) + 1)))) + 1 / y * ((Real.exp y - 1) * Real.exp (-(y * ((n : ℝ) + 1)))) :=
            add_le_add ih h5
        _ = _ := by ring
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => Real.exp (-(y * ((m : ℝ) + 1)))) n]
  refine (h1 n).trans ?_
  have : 0 < 1 / y := by positivity
  nlinarith [Real.exp_pos (-(y * n))]

/-- **The heat trace of the strip.** -/
theorem stripHeat_of (hdom : StripDom) : StripHeat := by
  obtain ⟨c, hc, hmodes⟩ := exists_strip_modes
  obtain ⟨C₀, u₀, hC₀, hu₀, hdom⟩ := hdom
  set a : ℝ := 19 / 20 * c with ha
  have ha0 : 0 < a := by positivity
  refine ⟨Real.exp (5 * C₀ + 1), 1 / a, min u₀ (1 / 4), by positivity, by positivity, by positivity,
    fun u hu hu' L hL1 hL2 s hs1 hs2 => ?_⟩
  have hu1 : u ≤ 1 := by linarith [hu'.trans (min_le_right _ _)]
  have hL4 : (4 : ℝ) ≤ L := four_le_width hu (hu'.trans (min_le_right _ _)) hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have h2 : 2 * ((L : ℝ) / 2) = L := by ring
  -- the time
  have hlog1 : 1 ≤ Real.log (2 + L) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have has : Real.log (2 + L) ≤ a * s := by
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ ha0] at hs1
    linarith
  have hs0 : 0 < s := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have herr : s * (C₀ * (u + u ^ 2 * L)) ≤ 5 * C₀ := by
    have h3 := strip_error_le hu hu1 hL2
    have h4 : u ^ (-(1 / 4 : ℝ)) * u ^ (3 / 4 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hu]
      exact Real.rpow_le_one hu.le hu1 (by norm_num)
    calc s * (C₀ * (u + u ^ 2 * L)) ≤ u ^ (-(1 / 4 : ℝ)) * (C₀ * (5 * u ^ (3 / 4 : ℝ))) :=
          mul_le_mul hs2 (mul_le_mul_of_nonneg_left h3 hC₀.le) (by positivity) (by positivity)
      _ = 5 * C₀ * (u ^ (-(1 / 4 : ℝ)) * u ^ (3 / 4 : ℝ)) := by ring
      _ ≤ 5 * C₀ * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := mul_one _
  have hd0 := hdom u hu (hu'.trans (min_le_left _ _)) ((L : ℝ) / 2) (by rwa [h2]) (by rwa [h2]) _ _ (stripWidths_int L)
  filter_upwards [hmodes, hd0, eventually_ge_atTop 1] with R hm hd hR1
  have hR0 : (0 : ℝ) < R := by positivity
  have hL1' : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hRN : R ≤ L * R := Nat.le_mul_of_pos_left R hL1'
  obtain ⟨e, he3, hec, hsum⟩ := hm (L * R) (hR1.trans hRN)
  rw [h2] at hd
  have h5 : ∀ i, Real.exp (-s * stripEnergy u R (L * R) i) ≤
      Real.exp (5 * C₀) * Real.exp (-(19 / 20 * s * stripEnergy 0 R (L * R) i)) := by
    intro i
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hd i) hs0.le
    nlinarith
  refine (sum_le_sum fun i _ => h5 i).trans ?_
  rw [← mul_sum, hsum fun x => Real.exp (-(19 / 20 * s * x)), Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- all subsets
  have h6 : ∀ S : Finset (Fin (L * R + 1)), Real.exp (-(19 / 20 * s * ∑ m ∈ S, e m)) = ∏ m ∈ S, Real.exp (-(19 / 20 * s * e m)) := by
    intro S
    rw [← Real.exp_sum, sum_neg_distrib, mul_sum]
  calc ∑ S ∈ (univ : Finset (Fin (L * R + 1))).powerset.filter (Even ·.card), Real.exp (-(19 / 20 * s * ∑ m ∈ S, e m))
      ≤ ∑ S ∈ (univ : Finset (Fin (L * R + 1))).powerset, Real.exp (-(19 / 20 * s * ∑ m ∈ S, e m)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ m, (1 + Real.exp (-(19 / 20 * s * e m))) := by
        rw [prod_one_add]; exact sum_congr rfl fun S _ => h6 S
    _ ≤ ∏ m, Real.exp (Real.exp (-(19 / 20 * s * e m))) :=
        Finset.prod_le_prod₀ (fun m _ => by positivity) fun m _ => by linarith [Real.add_one_le_exp (Real.exp (-(19 / 20 * s * e m)))]
    _ = Real.exp (∑ m, Real.exp (-(19 / 20 * s * e m))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 ?_
  have h7 : ∀ m : Fin (L * R + 1), Real.exp (-(19 / 20 * s * e m)) ≤
      Real.exp (-(a * s)) * Real.exp (-(a * s / L * ((m : ℕ) + 1))) := by
    intro m
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h8 := hec hRN m
    have h9 : ((m : ℕ) + 1 : ℝ) * R / ((L * R : ℕ) : ℝ) = ((m : ℕ) + 1) / L := by
      push_cast
      field_simp
    rw [h9] at h8
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 19 / 20 * s by positivity)
    have h11 : 19 / 20 * s * (c * (1 + ((m : ℕ) + 1) / L)) = a * s + a * s / L * ((m : ℕ) + 1) := by
      rw [ha]; ring
    linarith
  refine (sum_le_sum fun m _ => h7 m).trans ?_
  rw [← mul_sum]
  have has0 : 0 < a * s := by positivity
  have h8 := sum_exp_neg_le (show 0 < a * s / L by positivity) (L * R + 1)
  have h9 : Real.exp (-(a * s)) ≤ 1 / (2 + L) := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by linarith) ?_
    rw [← Real.log_le_iff_le_exp (by linarith)]
    exact has
  calc Real.exp (-(a * s)) * ∑ m : Fin (L * R + 1), Real.exp (-(a * s / L * ((m : ℕ) + 1)))
      ≤ 1 / (2 + L) * (1 / (a * s / L)) := mul_le_mul h9 h8 (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)
    _ = L / ((2 + L) * (a * s)) := by field_simp
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 1 ≤ a * s := hlog1.trans has
        nlinarith

end IsingParticleCounting
