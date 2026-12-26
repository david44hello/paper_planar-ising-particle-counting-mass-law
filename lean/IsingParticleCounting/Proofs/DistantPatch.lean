-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.DistantStep

@[expose] public section

/-!
# A distant set and a unit patch: the recursion

The bound `Y(s) ≤ C (r e^r κ + Y(r) Y(s - r - 2))`, where `Y(s)` is the relative error for a unit patch and any set at distance `s`, and
`κ` the one for two unit patches at distance `r`.
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config}

/-- **One step of the recursion for a distant set.** -/
theorem FKGLaw.patchRatio_step {R : ℕ} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} (hL : LocalBound C₀ R μ) (hR : 1 ≤ R)
    {r s y y' κ : ℝ} (hr : 1 ≤ r) (hs : r + 3 ≤ s) (hY : PatchRatio R μ r y) (hY' : PatchRatio R μ (s - r - 2) y')
    (hK : TwoPatchRatio R μ r κ) : PatchRatio R μ s (224 * Real.exp C₀ * (r * Real.exp r * κ + y * y')) := by
  classical
  intro U V hU hUV e c
  have := h.prob
  have hC0 := hL.nonneg h hR
  have hy0 := hY.nonneg h
  have hy0' := hY'.nonneg h
  have hκ0 := hK.nonneg h
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hUVd : Disjoint U V := hUV.disjoint (by linarith)
  rw [h.ratio_iff hUVd]
  have hpU := h.pos U fun _ => e
  have hpV := h.pos V fun _ => c
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · have e0 : cpr μ V (fun _ => c) ∅ (fun _ => e) = 1 := by
      rw [cpr, Finset.union_empty, pr_congr μ (η := fun _ => c) fun x hx => Finset.piecewise_eq_of_mem _ _ _ hx,
        div_self (h.pr_ne_zero _ _)]
    rw [e0, pr_empty]
    simp only [sub_self, abs_zero]
    positivity
  -- the centre and the separator
  obtain ⟨B, A, hBU, hAU, hA1, hBA⟩ := exists_pieces hR hU
  obtain ⟨a, haA, haU⟩ : ∃ a ∈ A, ∀ x ∈ U, latDist a x ≤ R := by
    have hB0 : B 0 = U := by rw [← hBU]; simp
    have := hBA 0 (by rw [hB0]; exact hUne)
    rwa [hB0] at this
  set k : ℕ := ⌊(r + 1) * R⌋₊ with hk
  have hk1 : (k : ℝ) ≤ (r + 1) * R := Nat.floor_le (by positivity)
  have hk2 : (r + 1) * R < k + 1 := Nat.lt_floor_add_one _
  have hRk : (R : ℤ) ≤ k := by
    have : (R : ℝ) < k + 1 := lt_of_le_of_lt (by nlinarith) hk2
    have h1 : (R : ℤ) < k + 1 := by exact_mod_cast this
    omega
  obtain ⟨J, b₀, hJ, hb1, hbd, hbs⟩ := exists_shell_cover hR A k
  obtain ⟨b, hbJ, hbT⟩ := exists_sequence J b₀
  set q := J.card with hq
  set T := J.biUnion b₀ with hT
  have hJs : (q : ℝ) ≤ 28 * r := by
    have h2 : (q : ℝ) ≤ (A.card : ℝ) * (4 * ((2 * (k + 1) / R + 1 : ℕ) : ℝ)) := by exact_mod_cast hJ
    have h3 := sidePatches_le hR hk1
    have h4 : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA1
    refine h2.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_)
    linarith
  -- distances
  have hbU : ∀ i < q, FarApart R r (U : Set Site) (b i) := by
    intro i hi x hx y hy
    obtain ⟨j, hj, hij⟩ := hbJ i hi
    rw [hij] at hy
    have := siteDist_shell_ge hR hk2 ((hbd j hj y hy).1 a haA) (haU x hx)
    linarith
  have hbV : ∀ i < q, FarApart R (s - r - 2) (b i : Set Site) V := by
    intro i hi y hy v hv
    obtain ⟨j, hj, hij⟩ := hbJ i hi
    rw [hij] at hy
    obtain ⟨a', ha'A, ha'⟩ := (hbd j hj y hy).2
    have := siteDist_shell_far hR hk1 ha' (hUV a' (hAU ha'A) v hv)
    linarith
  have hbp : ∀ i < q, CoveredBy R 1 (b i : Set Site) := fun i hi => by
    obtain ⟨j, hj, hij⟩ := hbJ i hi
    rw [hij]; exact hb1 j hj
  have hUb : ∀ i < q, Disjoint U (b i) := fun i hi => (hbU i hi).disjoint (by linarith)
  have hVb : ∀ i < q, Disjoint V (b i) := fun i hi => ((hbV i hi).disjoint (by linarith)).symm
  -- the revealed sets
  let P : ℕ → Finset Site := fun j => (Finset.range (min j q)).biUnion b
  have hPmono : Monotone P := fun i j hij => Finset.biUnion_subset_biUnion_of_subset_left b
    (Finset.range_subset_range.2 (min_le_min_right q hij))
  have hP0 : P 0 = ∅ := by simp [P]
  have hPq : P q = T := by simp only [P, min_self]; exact hbT
  have hPj : ∀ j ≤ q, P j = (Finset.range j).biUnion b := fun j hj => by simp only [P, min_eq_left hj]
  have hPs : ∀ j < q, P (j + 1) = P j ∪ b j := fun j hj => by
    rw [hPj (j + 1) hj, hPj j hj.le, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
  have hUP : ∀ j, FarApart R r (U : Set Site) (P j) := fun j x hx y hy => by
    obtain ⟨i, hi, hyi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    exact hbU i (lt_of_lt_of_le (Finset.mem_range.1 hi) (min_le_right _ _)) x hx y hyi
  have hUPd : ∀ j, Disjoint U (P j) := fun j => (hUP j).disjoint (by linarith)
  have hVP : ∀ j, Disjoint V (P j) := fun j => (Finset.disjoint_biUnion_right _ _ _).2 fun i hi =>
    hVb i (lt_of_lt_of_le (Finset.mem_range.1 hi) (min_le_right _ _))
  -- the two densities
  let W : ℕ → Config → ℝ := fun j σ => cpr μ (P j) σ V (fun _ => c) / pr μ V fun _ => c
  let φ : ℕ → Config → ℝ := fun j σ => cpr μ (P j) σ U (fun _ => e) / pr μ U fun _ => e
  have hWd : ∀ j, DependsOn (W j) (P j : Set Site) := fun j => dependsOn_op (fun t => t / pr μ V fun _ => c) (dependsOn_cpr_left μ (P j) V _)
  have hφd : ∀ j, DependsOn (φ j) (P j : Set Site) := fun j => dependsOn_op (fun t => t / pr μ U fun _ => e) (dependsOn_cpr_left μ (P j) U _)
  have hint : ∀ (j : ℕ) (G : Config → ℝ), DependsOn G (P j : Set Site) →
      ∫ σ, G σ * W j σ ∂μ = (∫ σ in cyl V fun _ => c, G σ ∂μ) / pr μ V fun _ => c := by
    intro j G hG
    rw [← h.integral_mul_cpr (hVP j) _ hG, ← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ => (mul_div_assoc _ _ _).symm)
  have hmart : ∀ j < q, ∀ G : Config → ℝ, DependsOn G (P j : Set Site) → ∫ σ, G σ * W (j + 1) σ ∂μ = ∫ σ, G σ * W j σ ∂μ := by
    intro j _ G hG
    rw [hint j G hG, hint (j + 1) G (dependsOn_mono (hPmono (Nat.le_succ j)) hG)]
  have hstep : ∀ j < q, ∀ σ, W (j + 1) σ ≤ Real.exp C₀ * W j σ := by
    intro j hj σ
    simp only [W, hPs j hj, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((h.cpr_union_le (P j) σ (hVb j hj).symm _).trans ?_) hpV.le
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hL.patch hR _ _ (hbp j hj) (by linarith) (hbV j hj)))
      (cpr_nonneg _ _ _ _ _)
  have hφy : ∀ j ≤ q, ∀ σ, |φ j σ - 1| ≤ y := by
    intro j _ σ
    have h1 := h.abs_cpr_sub_le (U := U) e (fun c' => (h.ratio_iff (hUPd j) e c').1 (hY U (P j) hU (hUP j) e c')) σ
    simp only [φ]
    rw [div_sub_one hpU.ne', abs_div, abs_of_pos hpU, div_le_iff₀ hpU]
    exact h1
  have hκ : ∀ j < q, ∫ σ, |φ (j + 1) σ - φ j σ| ∂μ ≤ 2 * κ := by
    intro j hj
    simp only [φ, hPj (j + 1) hj, hPj j hj.le]
    refine (h.sum_increments_seq j (fun i hi => hUb i (by omega)) e).trans ?_
    rw [div_le_iff₀ hpU]
    have h1 := abs_le.1 ((h.ratio_iff (hUb j hj) e true).1 (hK U (b j) hU (hbp j hj) (hbU j hj) e true))
    have h2 := abs_le.1 ((h.ratio_iff (hUb j hj) e false).1 (hK U (b j) hU (hbp j hj) (hbU j hj) e false))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hδ : ∀ j < q, ∫ σ, |W (j + 1) σ - W j σ| ∂μ ≤ 2 * y' := by
    intro j hj
    simp only [W, hPj (j + 1) hj, hPj j hj.le]
    refine (h.sum_increments_seq j (fun i hi => hVb i (by omega)) c).trans ?_
    rw [div_le_iff₀ hpV]
    have key : ∀ c' : Bool, |cpr μ (b j) (fun _ => c') V (fun _ => c) - pr μ V fun _ => c| ≤ y' * pr μ V fun _ => c := by
      intro c'
      refine (h.ratio_iff (hVb j hj) c c').1 ?_
      have h3 := hY' (b j) V (hbp j hj) (hbV j hj) c' c
      have h4 : pr μ (b j ∪ V) (two (b j) c' c) = pr μ (V ∪ b j) (two V c c') := by
        rw [Finset.union_comm V]
        exact pr_congr μ fun x hx => two_comm (hVb j hj).symm c' c x hx
      rw [h4, mul_comm (pr μ (b j) fun _ => c')] at h3
      exact h3
    have h1 := abs_le.1 (key true)
    have h2 := abs_le.1 (key false)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hW0 : ∀ σ, W 0 σ = 1 := fun σ => by simp only [W, hP0, h.cpr_empty, div_self hpV.ne']
  have hφ0 : ∀ σ, φ 0 σ = 1 := fun σ => by simp only [φ, hP0, h.cpr_empty, div_self hpU.ne']
  have key := reveal_bound hPmono q hWd hφd (fun j σ => div_pos (h.cpr_pos _ _ _ _) hpV) hW0 hφ0 hmart hC0
    (α := r / 2) (ρ := r) (by linarith) (by linarith) hstep hφy hκ hδ
  -- the Markov property
  have hsep : ∀ σ, pr μ (T ∪ U ∪ V) σ * pr μ T σ = pr μ (T ∪ U) σ * pr μ (T ∪ V) σ :=
    hM {x | ∃ a ∈ A, latDist x a ≤ k} T U V
      (fun x hx => ⟨a, haA, by rw [latDist_comm]; exact (haU x hx).trans hRk⟩)
      (fun v hv => by
        rintro ⟨a', ha'A, ha'⟩
        have h1 := hUV a' (hAU ha'A) v hv
        rw [siteDist_comm, siteDist_eq, le_div_iff₀ hR0] at h1
        have h2 : (latDist v a' : ℝ) ≤ k := by exact_mod_cast ha'
        nlinarith)
      fun x y hxy hx hy => Or.inr (hbs x y hxy hx hy)
  have hUT : Disjoint U T := hPq ▸ hUPd q
  have hmark : cpr μ V (fun _ => c) U (fun _ => e) = cex μ V (fun _ => c) fun σ => cpr μ T σ U fun _ => e := by
    rw [← h.cex_cpr V (fun _ => c) hUT fun _ => e]
    refine h.cex_congr_fun fun σ _ => ?_
    rw [Finset.union_comm V T, h.cpr_eq_of_sep hUVd hsep]
  have hmain : ∫ σ, φ q σ * W q σ ∂μ = cpr μ V (fun _ => c) U (fun _ => e) / pr μ U fun _ => e := by
    rw [hint q _ (hφd q), hmark, cex]
    simp only [φ, hPq]
    rw [integral_div, div_right_comm]
  rw [hmain, div_sub_one hpU.ne', abs_div, abs_of_pos hpU, div_le_iff₀ hpU] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hpU.le)
  have hexp : 1 + C₀ ≤ Real.exp C₀ := by linarith [Real.add_one_le_exp C₀]
  have h1 : (q : ℝ) * (Real.exp C₀ * Real.exp r * (2 * κ)) ≤ 28 * r * (Real.exp C₀ * Real.exp r * (2 * κ)) :=
    mul_le_mul_of_nonneg_right hJs (by positivity)
  have h2 : (1 + C₀) * ((q : ℝ) * (2 * y')) / (r - r / 2) ≤ 112 * Real.exp C₀ * y' := by
    rw [div_le_iff₀ (by linarith)]
    calc (1 + C₀) * ((q : ℝ) * (2 * y')) ≤ Real.exp C₀ * (28 * r * (2 * y')) :=
          mul_le_mul hexp (mul_le_mul_of_nonneg_right hJs (by positivity)) (by positivity) (Real.exp_pos _).le
      _ = 112 * Real.exp C₀ * y' * (r - r / 2) := by ring
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * y)
  have h4 : 0 ≤ r * Real.exp r * κ * Real.exp C₀ := by positivity
  linarith

end IsingParticleCounting
