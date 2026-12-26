-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.EndsTest

@[expose] public section

/-!
# Two separated ends of an interval on low energies

The operator `(E_J - E_A)(E_J - E_B) P_R(9)` is exponentially small in the overlap `d` of `A` and `B`. The time of the test is a small
multiple of `d`: two excitations decay with the rate `14` in the square, and a vector of low energy grows at most with the rate `9`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The sum of the two error terms. -/
theorem ends_numbers {C₂ c₂ δ d r μ η N : ℝ} (hC₂ : 0 < C₂) (hδ : 0 < δ) (hδc : 100 * δ ≤ c₂) (hd : 0 < d) (hμ : μ ≤ 4 * (δ * d))
    (hr1 : 7 / 40 * (δ * d) ≤ r) (hr2 : r ≤ 7 / 20 * (δ * d)) (hη0 : 0 ≤ η) (hη : η ≤ Real.exp (-(21 / 2 * r))) (hN : 0 ≤ N) :
    Real.sqrt (3 * (3 * (C₂ * Real.exp (-c₂ * d) * (Real.exp (9 * μ) * N) ^ 2)) / Real.exp (-(14 * (δ * d)))) +
      Real.sqrt (13 * (2 * (C₂ * Real.exp (-c₂ * d))) + 6 * η ^ 2 + 2 * Real.exp (-(14 * (δ * d)))) * (Real.exp (9 * r) * N) ≤
      (35 * C₂ + 10) * Real.exp (-(δ / 4) * d) * N := by
  have hδd : 0 < δ * d := mul_pos hδ hd
  have hcd : 100 * (δ * d) ≤ c₂ * d := by nlinarith
  set E := Real.exp (-(δ / 4) * d) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : E ^ 2 = Real.exp (-(δ * d / 2)) := by
    rw [hE, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h1 : Real.sqrt (3 * (3 * (C₂ * Real.exp (-c₂ * d) * (Real.exp (9 * μ) * N) ^ 2)) / Real.exp (-(14 * (δ * d)))) ≤ (9 * C₂ + 1) * E * N := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : 3 * (3 * (C₂ * Real.exp (-c₂ * d) * (Real.exp (9 * μ) * N) ^ 2)) / Real.exp (-(14 * (δ * d))) =
        9 * C₂ * Real.exp (-c₂ * d + 18 * μ + 14 * (δ * d)) * N ^ 2 := by
      have h3 : Real.exp (9 * μ) ^ 2 = Real.exp (18 * μ) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [Real.exp_add, Real.exp_add, mul_pow, h3, Real.exp_neg (14 * (δ * d))]
      field_simp
      ring
    have h4 : Real.exp (-c₂ * d + 18 * μ + 14 * (δ * d)) ≤ E ^ 2 := by
      rw [hE2]
      exact Real.exp_le_exp.2 (by linarith)
    rw [h2]
    calc 9 * C₂ * Real.exp (-c₂ * d + 18 * μ + 14 * (δ * d)) * N ^ 2 ≤ 9 * C₂ * E ^ 2 * N ^ 2 := by gcongr
      _ ≤ (9 * C₂ + 1) ^ 2 * E ^ 2 * N ^ 2 := by
          gcongr
          nlinarith
      _ = _ := by ring
  have h2 : Real.sqrt (13 * (2 * (C₂ * Real.exp (-c₂ * d))) + 6 * η ^ 2 + 2 * Real.exp (-(14 * (δ * d)))) ≤
      (26 * C₂ + 9) * E * Real.exp (-(9 * r)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    set Q := Real.exp (-(δ * d / 2) - 18 * r) with hQ
    have hQ0 : 0 < Q := Real.exp_pos _
    have hQe : (E * Real.exp (-(9 * r))) ^ 2 = Q := by
      rw [mul_pow, hE2, ← Real.exp_natCast_mul, ← Real.exp_add, hQ]
      congr 1
      push_cast
      ring
    have a1 : Real.exp (-c₂ * d) ≤ Q := Real.exp_le_exp.2 (by linarith)
    have a2 : η ^ 2 ≤ Q := by
      refine (pow_le_pow_left₀ hη0 hη 2).trans ?_
      rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith
    have a3 : Real.exp (-(14 * (δ * d))) ≤ Q := Real.exp_le_exp.2 (by linarith)
    calc _ ≤ 13 * (2 * (C₂ * Q)) + 6 * Q + 2 * Q := by gcongr
      _ ≤ (26 * C₂ + 9) ^ 2 * Q := by nlinarith [mul_pos hC₂ hQ0, mul_pos hC₂ (mul_pos hC₂ hQ0)]
      _ = _ := by rw [← hQe]; ring
  have h3 : Real.exp (-(9 * r)) * Real.exp (9 * r) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ (9 * C₂ + 1) * E * N + (26 * C₂ + 9) * E * Real.exp (-(9 * r)) * (Real.exp (9 * r) * N) :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = (9 * C₂ + 1) * E * N + (26 * C₂ + 9) * E * (Real.exp (-(9 * r)) * Real.exp (9 * r)) * N := by ring
    _ = _ := by rw [h3]; ring

theorem norm_le_of_forall_inner {q : RowSpace u R} {M : ℝ} (h : ∀ w : RowSpace u R, ‖w‖ ≤ 1 → ‖⟪w, q⟫_ℂ‖ ≤ M) : ‖q‖ ≤ M := by
  by_cases hq : q = 0
  · have := h 0 (by simp)
    simpa [hq] using this
  · have h0 : 0 < ‖q‖ := norm_pos_iff.2 hq
    have h1 := h (((‖q‖⁻¹ : ℝ) : ℂ) • q) (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne'])
    rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h0.le),
      inner_self_eq_norm_sq_to_K, norm_pow] at h1
    have h2 : ‖((‖q‖ : ℝ) : ℂ)‖ = ‖q‖ := by rw [Complex.norm_real, norm_norm]
    have h3 : ‖q‖⁻¹ * ‖q‖ ^ 2 = ‖q‖ := by field_simp
    calc ‖q‖ = ‖q‖⁻¹ * ‖((‖q‖ : ℝ) : ℂ)‖ ^ 2 := by rw [h2, h3]
      _ ≤ M := h1

theorem aU_mono {p L : ℝ} (hp : 0 ≤ p) (h : p ≤ L) : aU u p ≤ aU u L := by
  unfold aU
  have := Real.log_le_log (by linarith : 0 < 2 + p) (by linarith : 2 + p ≤ 2 + L)
  linarith

/-- The numbers of lattice steps: the time `n₁ / R` is about `7 / 20 D`, the time `a / R` is long enough for the bound of the kernel, the
rest `b / R` is at least three quarters of the whole time, and `m / R` is between `3 D` and `4 D`. -/
theorem ends_times {C₀ A D : ℝ} (hC₀ : 1 ≤ C₀) (hA : 1 ≤ A) (hR : 0 < R) (hD : (4 * C₀ + 5) * A ≤ 7 / 20 * D) :
    ∃ n₁ a b m : ℕ, n₁ + n₁ = 2 * a + b ∧ n₁ + n₁ ≠ 0 ∧ C₀ * A ≤ (a : ℝ) / R ∧ 7 / 40 * D ≤ (n₁ : ℝ) / R ∧ (n₁ : ℝ) / R ≤ 7 / 20 * D ∧
      3 / 2 * ((n₁ : ℝ) / R) ≤ (b : ℝ) / R ∧ 3 ≤ 7 * ((b : ℝ) / R) ∧ 3 * D ≤ (m : ℝ) / R ∧ (m : ℝ) / R ≤ 4 * D := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hCA : 1 ≤ C₀ * A := one_le_mul_of_one_le_of_one_le hC₀ hA
  have hD9 : 9 ≤ 7 / 20 * D := by nlinarith
  have hD0 : 0 < D := by linarith
  have hDR : D ≤ D * R := le_mul_of_one_le_right hD0.le hR1
  have hn₁le : (⌊7 / 20 * D * R⌋₊ : ℝ) ≤ 7 / 20 * D * R := Nat.floor_le (by positivity)
  have hn₁ge := Nat.lt_floor_add_one (7 / 20 * D * R)
  have hale := (Nat.ceil_lt_add_one (show 0 ≤ C₀ * A * R by positivity)).le
  have hage : C₀ * A * R ≤ (⌈C₀ * A * R⌉₊ : ℝ) := Nat.le_ceil _
  have hmle := (Nat.ceil_lt_add_one (show 0 ≤ 3 * D * R by positivity)).le
  have hmge : 3 * D * R ≤ (⌈3 * D * R⌉₊ : ℝ) := Nat.le_ceil _
  set n₁ : ℕ := ⌊7 / 20 * D * R⌋₊
  set a : ℕ := ⌈C₀ * A * R⌉₊
  set m : ℕ := ⌈3 * D * R⌉₊
  have hbig : (4 * C₀ + 5) * A * R ≤ 7 / 20 * D * R := mul_le_mul_of_nonneg_right hD hR'.le
  have hAR : 1 ≤ A * R := one_le_mul_of_one_le_of_one_le hA hR1
  have hCAR : 1 ≤ C₀ * A * R := one_le_mul_of_one_le_of_one_le hCA hR1
  have h4a : (4 * a : ℝ) ≤ n₁ := by linarith
  have h4a' : 4 * a ≤ n₁ := by exact_mod_cast h4a
  have hapos : 1 ≤ a := by exact_mod_cast hCAR.trans hage
  have hb : n₁ + n₁ = 2 * a + (n₁ + n₁ - 2 * a) := by omega
  have hbR : (n₁ : ℝ) + n₁ = 2 * a + (n₁ + n₁ - 2 * a : ℕ) := by exact_mod_cast hb
  have hb1 : 3 / 2 * ((n₁ : ℝ) / R) ≤ ((n₁ + n₁ - 2 * a : ℕ) : ℝ) / R := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hR'.le
  have hn2 : 7 / 40 * D ≤ (n₁ : ℝ) / R := by
    rw [le_div_iff₀ hR']
    linarith
  refine ⟨n₁, a, n₁ + n₁ - 2 * a, m, hb, by omega, (le_div_iff₀ hR').2 hage, hn2, (div_le_iff₀ hR').2 hn₁le, hb1, by linarith,
    (le_div_iff₀ hR').2 hmge, (div_le_iff₀ hR').2 (by linarith)⟩

/-- **Part (iii): two separated ends.** -/
theorem endsBound_of_pins {C₀ C₁ c₁ C₂ c₂ δ C c : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hR : 0 < R) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hc₂ : 0 < c₂) (hδ : 0 < δ) (hδc : 100 * δ ≤ c₂) (hC₀1 : 1 ≤ C₀) (hC₀ : 3 * C₁ ≤ C₀) (hC₀' : C₁ ≤ c₁ * C₀) (hC1 : 3 * C₂ ≤ C)
    (hC2 : 16 * C₂ ≤ c₂ * C) (hC3 : 4 * C₀ + 5 ≤ 7 / 20 * (δ * C)) (hC4 : 35 * C₂ + 10 ≤ C) (hc : c ≤ δ / 4)
    (hgap : RowGap u R) (hr : RatioMixing C₁ c₁ u R) (hP : PinEvents C₂ c₂ δ u R (law u R)) : EndsBound C c u R := by
  classical
  intro i j k l hil hlk hkj hd
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hij : i ≤ j := (hil.trans hlk).trans hkj
  have hL := length_nonneg hij R
  set L : ℝ := ((j - i : ℤ) : ℝ) / R with hLdef
  set d : ℝ := ((k - l : ℤ) : ℝ) / R with hddef
  have hC0 : 0 < C := by linarith
  have ha1 := one_le_aU hu hu1 hL
  have hCd : C ≤ d := (le_mul_aU hu hu1 hC0.le hL).trans hd
  have hd0 : 0 < d := hC0.trans_le hCd
  have hδd : 0 < δ * d := mul_pos hδ hd0
  -- the three parts
  set X := Finset.Ico i l with hX
  set F := Finset.Ico l k with hF
  set Z := Finset.Ico k j with hZ
  have hXF : Disjoint X F := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [hX, Finset.mem_Ico] at h1; rw [hF, Finset.mem_Ico] at h2; omega
  have hXZ : Disjoint X Z := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [hX, Finset.mem_Ico] at h1; rw [hZ, Finset.mem_Ico] at h2; omega
  have hFZ : Disjoint F Z := Finset.disjoint_left.2 fun x h1 h2 => by
    rw [hF, Finset.mem_Ico] at h1; rw [hZ, Finset.mem_Ico] at h2; omega
  have eA : X ∪ F = Finset.Ico i k := Finset.Ico_union_Ico_eq_Ico hil hlk
  have eB : F ∪ Z = Finset.Ico l j := Finset.Ico_union_Ico_eq_Ico hlk hkj
  have eJ : X ∪ F ∪ Z = Finset.Ico i j := by rw [eA]; exact Finset.Ico_union_Ico_eq_Ico (hil.trans hlk) hkj
  -- the times
  obtain ⟨n₁, a, b, m, hb, hn0, hage, hr1, hr2, hbr, hb3, hmge, hmle⟩ := ends_times (D := δ * d) hC₀1 ha1 hR (by
    calc (4 * C₀ + 5) * aU u L ≤ 7 / 20 * (δ * C) * aU u L := mul_le_mul_of_nonneg_right hC3 (by linarith)
      _ = 7 / 20 * (δ * (C * aU u L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hδ.le) (by norm_num))
  set r : ℝ := (n₁ : ℝ) / R with hr'
  set η : ℝ := Real.exp (-(7 * ((b : ℝ) / R))) with hη
  have hηr : η ≤ Real.exp (-(21 / 2 * r)) := Real.exp_le_exp.2 (by linarith)
  have hη4 : η ≤ 1 / 4 := by
    have h2 := Real.add_one_le_exp (7 * ((b : ℝ) / R))
    rw [hη, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  -- the constants of the events
  set γ : ℝ := C₂ * Real.exp (-c₂ * d) with hγ
  have hγ0 : 0 < γ := mul_pos hC₂ (Real.exp_pos _)
  have hγ16 : γ ≤ 1 / 16 := by
    have := mul_exp_neg_le_one hc₂ hC2 hCd
    rw [hγ]
    linarith
  set θ : ℝ := Real.exp (-(14 * (δ * d))) with hθ
  have hθ1 : θ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  -- pairs of rows
  have hpair : ∀ i' j' : ℤ, i' ≤ j' → j' - i' ≤ j - i → PairBound u R a (Finset.Ico i' j') := fun i' j' h1 h2 => by
    refine pairBound_of_ratio hu hu1 hR hC₁ hc₁ hC₀ hC₀' hr h1 ?_
    have h3 : aU u (((j' - i' : ℤ) : ℝ) / R) ≤ aU u L :=
      aU_mono (length_nonneg h1 R) (div_le_div_of_nonneg_right (by exact_mod_cast h2) hR'.le)
    exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans hage
  -- coverings and distances
  have hcov1 : ∀ t : ℤ, CoveredBy R (coverNum L) (rowSites t X : Set Site) := fun t =>
    (coveredBy_rowSites hR i j t).mono fun x hx => by
      rw [Finset.mem_coe, mem_rowSites] at hx ⊢
      rw [hX, Finset.mem_Ico] at hx
      exact ⟨Finset.mem_Ico.2 ⟨hx.1.1, by omega⟩, hx.2⟩
  have hcov2 : ∀ n : ℕ, CoveredBy R (coverNum L + coverNum L) (pairSites n X : Set Site) := fun n => by
    have h1 := (hcov1 0).union (hcov1 n)
    rwa [← Finset.coe_union] at h1
  have hnum := coverNum_le hL
  have hp : ∀ p : ℕ, (p : ℝ) ≤ 2 * (L + 2) → C₂ * aU u p ≤ d := fun p h => by
    have h2 := aU_le_three_mul hu hL (Nat.cast_nonneg _) h
    calc C₂ * aU u p ≤ C₂ * (3 * aU u L) := mul_le_mul_of_nonneg_left h2 hC₂.le
      _ = 3 * C₂ * aU u L := by ring
      _ ≤ C * aU u L := mul_le_mul_of_nonneg_right hC1 (by linarith)
      _ ≤ d := hd
  have hp1 := hp (coverNum L) (hnum.trans (by linarith))
  have hp2 := hp (coverNum L + coverNum L) (by push_cast; linarith)
  have hfar : ∀ x y : Site, x.1 ∈ X → y.1 ∈ Z → d ≤ siteDist R x y := fun x y hx hy => by
    rw [hX, Finset.mem_Ico] at hx
    rw [hZ, Finset.mem_Ico] at hy
    refine le_trans ?_ (siteDist_ge_space R x y)
    refine div_le_div_of_nonneg_right ?_ hR'.le
    have h1 : k - l ≤ |x.1 - y.1| := by rw [abs_sub_comm]; exact le_trans (by omega) (le_abs_self _)
    exact_mod_cast h1
  -- the exceptional events
  obtain ⟨B₁, hB₁, hG₁, hR₁⟩ := hP _ (rowSites 0 X) (rowSites 0 F) 0 0 d (hcov1 0) (fun x hx => Or.inl (mem_rowSites.1 hx).2) hp1
  obtain ⟨B₂, hB₂, hG₂, hR₂⟩ := hP _ (rowSites ((n₁ + n₁ : ℕ) : ℤ) X) (rowSites ((n₁ + n₁ : ℕ) : ℤ) F) ((n₁ + n₁ : ℕ) : ℤ) 0 d (hcov1 _)
    (fun x hx => Or.inl (mem_rowSites.1 hx).2) hp1
  obtain ⟨B₃, hB₃, hG₃, hR₃⟩ := hP _ (pairSites (n₁ + n₁) X) (pairSites (n₁ + n₁) F) 0 ((n₁ + n₁ : ℕ) : ℤ) d (hcov2 _)
    (fun x hx => (mem_pairSites.1 hx).2) hp2
  have hH := twoEnds_rows (B₁ := B₁) (B₂ := B₂) (B₃ := B₃) (γ := γ) hu.le hgap hXF hXZ hFZ hb hn0 (by rw [eJ]; exact hpair i j hij le_rfl)
    (by rw [eA]; exact hpair i k (hil.trans hlk) (by omega)) (by rw [eB]; exact hpair l j (hlk.trans hkj) (by omega))
    (hpair l k hlk (by omega)) (by linarith) hB₁ hB₂ hB₃
    (fun σ hσ => hG₁ _ (fun x hx y hy => hfar x y (mem_rowSites.1 hx).1 (mem_rowSites.1 hy).1) σ hσ)
    (fun σ hσ => hG₂ _ (fun x hx y hy => hfar x y (mem_rowSites.1 hx).1 (mem_rowSites.1 hy).1) σ hσ)
    (fun σ hσ => hG₃ _ (fun x hx y hy => hfar x y (mem_pairSites.1 hx).1 (mem_pairSites.1 hy).1) σ hσ)
  -- the test
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0.le (Real.exp_pos _).le) fun g => ?_
  set f := lowProj u R 9 g with hf
  have hfl : f ∈ lowSpace u R 9 := lowProj_mem 9 g
  have hfg : ‖f‖ ≤ ‖g‖ := norm_lowProj_le 9 g
  have hrare := sum_badPair_le hu.le R hXF hXZ hFZ hn0 hγ0.le hB₁ hB₂ hB₃ hR₁ hR₂ hR₃ (by rw [mul_assoc]; exact hmge) hfl
  have hmain : ‖(rowExp u R (X ∪ F ∪ Z : Finset ℤ) - rowExp u R (X ∪ F : Finset ℤ))
      ((rowExp u R (X ∪ F ∪ Z : Finset ℤ) - rowExp u R (F ∪ Z : Finset ℤ)) f)‖ ≤ (35 * C₂ + 10) * Real.exp (-(δ / 4) * d) * ‖f‖ := by
    refine norm_le_of_forall_inner fun w hw => ?_
    refine (norm_inner_ends_le hu.le R hXF hXZ hFZ hH hη4 (by positivity) (by linarith) (Real.exp_pos _) hθ1 hfl hrare.1 hrare.2 hw).trans ?_
    exact ends_numbers hC₂ hδ hδc hd0 hmle hr1 hr2 (Real.exp_pos _).le hηr (norm_nonneg f)
  rw [eJ, eA, eB] at hmain
  refine hmain.trans ?_
  have h1 : Real.exp (-(δ / 4) * d) ≤ Real.exp (-c * d) := Real.exp_le_exp.2 (by nlinarith)
  exact mul_le_mul (mul_le_mul hC4 h1 (Real.exp_pos _).le hC0.le) hfg (norm_nonneg _) (mul_nonneg hC0.le (Real.exp_pos _).le)

end IsingParticleCounting
