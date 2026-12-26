-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.RowLow

@[expose] public section

/-!
# The trace norm of the low-energy projection on an interval

For an interval `I` of the length `L` the trace norm of `P E_I` is at most `exp (K a_u(L))`. The statement is in the dual form: a bound of the
traces of `Y P E_I` by the norm of `Y`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

section Telescope
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {ι : Type*} [Fintype ι]

theorem ftr_add (e : ι → X) (A B : X →L[ℂ] X) : ftr e (A + B) = ftr e A + ftr e B := by
  simp only [ftr, add_apply, inner_add_right, Finset.sum_add_distrib]

/-- Telescoping along an increasing sequence of projections. -/
theorem ftr_telescope (e : ι → X) (A T : X →L[ℂ] X) (E : ℕ → X →L[ℂ] X) (hE : ∀ s f, E (s + 1) (E s f) = E s f) (s₀ k : ℕ) :
    ftr e (A ∘L T) = ftr e (A ∘L E s₀ ∘L T) +
      ∑ s ∈ Finset.range k, ftr e (A ∘L E (s₀ + s + 1) ∘L (T - E (s₀ + s) ∘L T)) + ftr e (A ∘L (T - E (s₀ + k) ∘L T)) := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, add_zero, ← ftr_add]
    congr 1
    ext f
    simp
  | succ k ih =>
    rw [ih, Finset.sum_range_succ]
    have h1 : ftr e (A ∘L (T - E (s₀ + k) ∘L T)) =
        ftr e (A ∘L E (s₀ + k + 1) ∘L (T - E (s₀ + k) ∘L T)) + ftr e (A ∘L (T - E (s₀ + (k + 1)) ∘L T)) := by
      rw [← ftr_add]
      congr 1
      refine ContinuousLinearMap.ext fun f => ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply]
      rw [map_sub (E (s₀ + k + 1)), hE (s₀ + k) (T f), show s₀ + (k + 1) = s₀ + k + 1 from rfl, ← map_add]
      congr 1
      abel
    rw [h1]
    ring

end Telescope

variable {u : ℝ} {R : ℕ}

theorem aU_one_le (hu : 0 < u) (hu1 : u ≤ 1) {p : ℝ} (hp : 0 ≤ p) : 1 ≤ aU u p := by
  have h1 : 1 ≤ u ^ (-(21 / 20 : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (by norm_num)
  have h2 : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
  unfold aU
  linarith

theorem aU_grow (u : ℝ) {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) : aU u (p + 2 * s) ≤ aU u p + Real.log (1 + s) := by
  unfold aU
  have h1 : Real.log (2 + (p + 2 * s)) ≤ Real.log (2 + p) + Real.log (1 + s) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  linarith

/-- The interval `[i, i + L)`, enlarged by `s` on both sides. -/
def wide (R : ℕ) (i : ℤ) (L s : ℕ) : Finset ℤ := Finset.Ico ((i - s) * R) ((i + L + s) * R)

theorem wide_zero (R : ℕ) (i : ℤ) (L : ℕ) : wide R i L 0 = seg R i (i + L) := by simp [wide, seg]

theorem wide_length {R : ℕ} (hR : 1 ≤ R) (i : ℤ) (L s : ℕ) :
    (((i + L + s) * R - (i - s) * R : ℤ) : ℝ) / R = (L : ℝ) + 2 * s := by
  have : (R : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem wide_mono (R : ℕ) (i : ℤ) (L : ℕ) {s s' : ℕ} (h : s ≤ s') : wide R i L s ⊆ wide R i L s' := by
  refine Finset.Ico_subset_Ico ?_ ?_ <;> refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg R) <;> omega

theorem wide_le (R : ℕ) (i : ℤ) (L s : ℕ) : (i - s) * (R : ℤ) ≤ (i + L + s) * R :=
  mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R)

/-- The Hilbert--Schmidt norm of `P` on the enlarged interval. -/
theorem sqrt_hs_lowProj_wide_le {C c : ℝ} (hC : 0 < C) (hu : 0 < u) (hu1 : u ≤ 1) (hR : 1 ≤ R) (h : RowEstimates C c u R) {a : ℝ}
    (ha : a ≤ 9) (i : ℤ) (L s : ℕ) :
    Real.sqrt (fhs (cells u R (wide R i L s)) (lowProj u R a)) ≤ 2 * Real.exp (9 * (C * (aU u L + Real.log (1 + s)) + 1)) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hx0 : 0 ≤ C * aU u ((L : ℝ) + 2 * s) := by
    have := aU_one_le hu hu1 (p := (L : ℝ) + 2 * s) (by positivity)
    positivity
  set t := ⌈C * aU u ((L : ℝ) + 2 * s)⌉₊ with ht
  have ht1 : C * aU u ((L : ℝ) + 2 * s) ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ C * aU u ((L : ℝ) + 2 * s) + 1 := (Nat.ceil_lt_add_one hx0).le
  have htR : (((t * R : ℕ) : ℝ)) / R = t := by push_cast; field_simp
  have h1 := hsSq_lowProj_le hu.le h.kernel (wide_le R i L s) (n := t * R) (by rw [wide_length hR, htR]; exact ht1) a
  rw [htR] at h1
  have h2 : a * t ≤ 9 * (C * (aU u L + Real.log (1 + s)) + 1) := by
    have h3 := aU_grow u (p := L) (s := s) (by positivity) (by positivity)
    have h4 : (t : ℝ) ≤ C * (aU u L + Real.log (1 + s)) + 1 := by nlinarith
    calc a * t ≤ 9 * t := mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ _ := by linarith
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [show (4 : ℝ) * Real.exp (a * t) ^ 2 = (2 * Real.exp (a * t)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by norm_num)

/-- The weights `(2 + s)^(9 C) e^{-cs}` are summable. -/
theorem summable_weights {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    Summable fun s : ℕ => Real.exp (9 * C * Real.log (2 + s) - c * s) := by
  set ε := c / (18 * C) with hε
  have hε0 : 0 < ε := by positivity
  have hgeo : Summable fun s : ℕ => Real.exp (c - 9 * C * (1 + Real.log ε)) * Real.exp (-(c / 2)) ^ s :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun s => ?_) hgeo
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := Real.log_le_sub_one_of_pos (show 0 < ε * (2 + (s : ℝ)) by positivity)
  rw [Real.log_mul hε0.ne' (by positivity)] at h1
  have h2 : 9 * C * Real.log (2 + s) ≤ 9 * C * (ε * (2 + s) - 1 - Real.log ε) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 9 * C * ε = c / 2 := by rw [hε]; field_simp; norm_num
  have h4 : 9 * C * (ε * (2 + s) - 1 - Real.log ε) = c / 2 * (2 + s) - 9 * C * (1 + Real.log ε) := by rw [← h3]; ring
  rw [h4] at h2
  linarith

theorem tendsto_wide {R : ℕ} (hR : 1 ≤ R) (i : ℤ) (L s₀ : ℕ) : Tendsto (fun k : ℕ => wide R i L (s₀ + k)) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ x ∈ A, |x| ≤ b := ⟨A.sup Int.natAbs, fun x hx => by
    have := Finset.le_sup (f := Int.natAbs) hx
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this⟩
  filter_upwards [eventually_ge_atTop (b + i.natAbs + 1)] with k hk x hx
  have h1 := abs_le.1 (hb x hx)
  have hR' : (1 : ℤ) ≤ R := by exact_mod_cast hR
  rw [wide, Finset.mem_Ico]
  constructor
  · have : i - ((s₀ + k : ℕ) : ℤ) ≤ -(b : ℤ) := by omega
    nlinarith
  · have : (b : ℤ) + 1 ≤ i + L + ((s₀ + k : ℕ) : ℤ) := by omega
    nlinarith

/-- **Lemma 3.1.** The trace norm of `P E_I` for an interval `I` of the integer length `L`, in dual form. -/
theorem exists_nuclear_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ K : ℝ, 0 < K ∧ ∀ (u : ℝ) (R : ℕ), 0 < u → u ≤ 1 → 1 ≤ R →
    RowEstimates C c u R → ∀ (a : ℝ), 0 < a → a ≤ 9 → ∀ (i : ℤ) (L : ℕ) (Y : RowSpace u R →L[ℂ] RowSpace u R),
      ‖ftr (cells u R (seg R i (i + L))) (Y ∘L lowProj u R a)‖ ≤ ‖Y‖ * Real.exp (K * aU u L) := by
  classical
  set W := ∑' s : ℕ, Real.exp (9 * C * Real.log (2 + s) - c * s) with hW
  have hW0 : 0 ≤ W := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨27 * C + 9 * C ^ 2 + 18 + (4 + 2 * C * W), by positivity, fun u R hu hu1 hR h a ha ha9 i L Y => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set a0 := aU u L with ha0
  have ha1 : 1 ≤ a0 := aU_one_le hu hu1 (by positivity)
  set t := ⌈C * a0⌉₊ with ht
  have ht1 : C * a0 ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) ≤ C * a0 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htR : (((t * R : ℕ) : ℝ)) / R = t := by push_cast; field_simp
  set T := transfer u R (t * R) with hT
  set Q := liftOp u R a (t * R) with hQ
  set P := lowProj u R a with hP
  set e := cells u R (seg R i (i + L)) with he
  have hlen0 : (((i + L) * R - i * R : ℤ) : ℝ) / R = L := by
    have := wide_length hR i L 0
    simpa using this
  have hI : (i * (R : ℤ)) ≤ (i + L) * R := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg R)
  have hQn : ‖Q‖ ≤ Real.exp (9 * (C * a0 + 1)) := by
    refine (norm_liftOp_le hu.le R a (t * R)).trans (Real.exp_le_exp.2 ?_)
    rw [htR]
    calc a * t ≤ 9 * t := mul_le_mul_of_nonneg_right ha9 (by positivity)
      _ ≤ _ := by linarith
  have hTe : Real.sqrt (fhs e T) ≤ 2 := by
    have h1 := hsSq_transfer_le hu.le h.kernel hI (n := t * R) (by rw [hlen0, htR]; exact ht1)
    calc Real.sqrt (fhs e T) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h1
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set A := (Y ∘L Q) ∘L P with hA
  have hYP : Y ∘L P = A ∘L T := congrArg (fun B => Y ∘L B) (lowProj_eq_lift hu.le R a (t * R))
  have hAs : ∀ s : ℕ, Real.sqrt (fhs (cells u R (wide R i L s)) A) ≤
      ‖Y‖ * (2 * Real.exp (9 * (C * a0 + 1) + 9 * (C * (a0 + Real.log (1 + s)) + 1))) := by
    intro s
    calc Real.sqrt (fhs (cells u R (wide R i L s)) A)
        ≤ Real.sqrt ((‖Y‖ * ‖Q‖) ^ 2 * fhs (cells u R (wide R i L s)) P) := Real.sqrt_le_sqrt ((fhs_comp_le _ _ _).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le Y Q) 2) (fhs_nonneg _ _)))
      _ = ‖Y‖ * ‖Q‖ * Real.sqrt (fhs (cells u R (wide R i L s)) P) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ ‖Y‖ * Real.exp (9 * (C * a0 + 1)) * (2 * Real.exp (9 * (C * (a0 + Real.log (1 + s)) + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQn (norm_nonneg _)) (sqrt_hs_lowProj_wide_le hC hu hu1 hR h ha9 i L s)
            (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  let E : ℕ → RowSpace u R →L[ℂ] RowSpace u R := fun s => rowExp u R (wide R i L s : Set ℤ)
  have hE : ∀ s f, E (s + 1) (E s f) = E s f := fun s f =>
    rowExp_rowExp_of_subset (by exact_mod_cast wide_mono R i L (Nat.le_succ s)) f
  have horth : Orthonormal ℂ e := (isFrame_cells hu.le R _).orth
  -- the first term
  have hterm0 : ‖ftr e (A ∘L E t ∘L T)‖ ≤ ‖Y‖ * (4 * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0)) := by
    refine ((isFrame_cells hu.le R (wide R i L t)).norm_ftr_le horth A T).trans ?_
    calc Real.sqrt (fhs (cells u R (wide R i L t)) A) * Real.sqrt (fhs e T)
        ≤ ‖Y‖ * (2 * Real.exp (9 * (C * a0 + 1) + 9 * (C * (a0 + Real.log (1 + t)) + 1))) * 2 :=
          mul_le_mul (hAs t) hTe (Real.sqrt_nonneg _) (by positivity)
      _ = ‖Y‖ * (4 * Real.exp (9 * (C * a0 + 1) + 9 * (C * (a0 + Real.log (1 + t)) + 1))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)) (norm_nonneg _)
          have h1 : Real.log (1 + t) ≤ C * a0 + 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by positivity)
            linarith
          have h2 : C * Real.log (1 + t) ≤ C * (C * a0 + 1) := mul_le_mul_of_nonneg_left h1 hC.le
          nlinarith [mul_le_mul_of_nonneg_left ha1 hC.le]
  -- the terms of the sum
  have hterm : ∀ s : ℕ, ‖ftr e (A ∘L E (t + s + 1) ∘L (T - E (t + s) ∘L T))‖ ≤
      ‖Y‖ * (2 * C * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0)) * Real.exp (9 * C * Real.log (2 + (t + s : ℕ)) - c * (t + s : ℕ)) := by
    intro s
    set r := t + s with hr
    have htr : (t : ℝ) ≤ r := by rw [hr]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have htail : Real.sqrt (fhs e (T - E r ∘L T)) ≤ C * Real.exp (-c * r) := by
      have h1 := h.tail (i * R) ((i + L) * R) (t * R) r (wide R i L r : Set ℤ) hI (by rw [hlen0, htR]; exact ht1)
        (by rw [hlen0]; exact ht1.trans htr) (fun x ⟨y, hy, hxy⟩ => by
          rw [Finset.mem_Ico] at hy
          have h2 : |x - y| ≤ (r : ℤ) * R := by exact_mod_cast hxy
          have h3 := abs_le.1 h2
          rw [Finset.mem_coe, wide, Finset.mem_Ico]
          constructor <;> nlinarith [h3.1, h3.2, hy.1, hy.2])
      calc Real.sqrt (fhs e (T - E r ∘L T)) ≤ Real.sqrt ((C * Real.exp (-c * r)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = _ := Real.sqrt_sq (by positivity)
    refine ((isFrame_cells hu.le R (wide R i L (r + 1))).norm_ftr_le horth A _).trans ?_
    calc Real.sqrt (fhs (cells u R (wide R i L (r + 1))) A) * Real.sqrt (fhs e (T - E r ∘L T))
        ≤ ‖Y‖ * (2 * Real.exp (9 * (C * a0 + 1) + 9 * (C * (a0 + Real.log (1 + (r + 1 : ℕ))) + 1))) * (C * Real.exp (-c * r)) :=
          mul_le_mul (hAs (r + 1)) htail (Real.sqrt_nonneg _) (by positivity)
      _ = ‖Y‖ * (2 * C * Real.exp (18 * C * a0 + 18)) * Real.exp (9 * C * Real.log (2 + r) - c * r) := by
          have h1 : (1 : ℝ) + ((r + 1 : ℕ) : ℝ) = 2 + r := by push_cast; ring
          rw [h1]
          have h2 : Real.exp (9 * (C * a0 + 1) + 9 * (C * (a0 + Real.log (2 + r)) + 1)) * Real.exp (-c * r) =
              Real.exp (18 * C * a0 + 18) * Real.exp (9 * C * Real.log (2 + r) - c * r) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          linear_combination (2 * ‖Y‖ * C) * h2
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (by positivity)) (norm_nonneg _)) (Real.exp_pos _).le
          nlinarith [mul_pos hC (zero_lt_one.trans_le ha1), sq_nonneg C, mul_nonneg (sq_nonneg C) (zero_le_one.trans ha1)]
  have hsumm := summable_weights hC hc
  have hsum : ∀ k : ℕ, ∑ s ∈ Finset.range k, Real.exp (9 * C * Real.log (2 + (t + s : ℕ)) - c * (t + s : ℕ)) ≤ W := fun k => by
    have h1 := (hsumm.comp_injective (add_right_injective t)).sum_le_tsum (Finset.range k) (fun _ _ => (Real.exp_pos _).le)
    refine h1.trans ?_
    exact (hsumm.comp_injective (add_right_injective t)).tsum_le_tsum_of_inj (fun s => t + s) (add_right_injective t)
      (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) hsumm
  -- the last term
  have hlast : Tendsto (fun k : ℕ => ‖ftr e (A ∘L (T - E (t + k) ∘L T))‖) atTop (𝓝 0) := by
    have h1 : ∀ η, Tendsto (fun k : ℕ => ⟪e η, (A ∘L (T - E (t + k) ∘L T)) (e η)⟫_ℂ) atTop (𝓝 0) := fun η => by
      have h2 := (tendsto_rowExp hu.le R (T (e η))).comp (tendsto_wide hR i L t)
      have h3 : Tendsto (fun k : ℕ => A (T (e η) - E (t + k) (T (e η)))) atTop (𝓝 0) := by
        have h4 := (A.continuous.tendsto _).comp (tendsto_const_nhds (x := T (e η)) |>.sub h2)
        rw [sub_self, map_zero] at h4
        exact h4
      have h5 := (tendsto_const_nhds (x := e η)).inner h3 (𝕜 := ℂ)
      simpa using h5
    have h6 := tendsto_finsetSum Finset.univ fun η _ => h1 η
    have h7 := h6.norm
    simpa [ftr] using h7
  have hall : ∀ k : ℕ, ‖ftr e (Y ∘L P)‖ ≤ ‖Y‖ * ((4 + 2 * C * W) * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0)) +
      ‖ftr e (A ∘L (T - E (t + k) ∘L T))‖ := by
    intro k
    rw [hYP, ftr_telescope e A T E hE t k]
    have h1 : ‖∑ s ∈ Finset.range k, ftr e (A ∘L E (t + s + 1) ∘L (T - E (t + s) ∘L T))‖ ≤
        ‖Y‖ * (2 * C * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0)) * W := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun s _ => hterm s).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum k) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
    linarith [hterm0, h1]
  have hfin := ge_of_tendsto (hlast.const_add (‖Y‖ * ((4 + 2 * C * W) * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0))))
    (Eventually.of_forall hall)
  rw [add_zero] at hfin
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h1 : 4 + 2 * C * W ≤ Real.exp ((4 + 2 * C * W) * a0) := by
    have h2 := Real.add_one_le_exp ((4 + 2 * C * W) * a0)
    have h3 : 4 + 2 * C * W ≤ (4 + 2 * C * W) * a0 := le_mul_of_one_le_right (by positivity) ha1
    linarith
  calc (4 + 2 * C * W) * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0)
      ≤ Real.exp ((4 + 2 * C * W) * a0) * Real.exp ((27 * C + 9 * C ^ 2 + 18) * a0) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end IsingParticleCounting
