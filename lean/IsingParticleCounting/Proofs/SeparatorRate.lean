-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorMany

@[expose] public section

/-!
# A rate of decay that does not depend on the field

Reveal the spins on a separating boundary patch by patch. The conditional probability of a constant assignment on a unit patch `U`
changes in the mean by at most the two-patch bound `K` in each step. If the density on the whole separator given a constant sign on
`V` is bounded, the same is true given this sign. So `Y(s) ≤ C s K(s/3)` (`FKGLaw.patchRatio_improve`).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {S : Type*} [DecidableEq S]

/-- The mean absolute change of the relative conditional probability of a constant assignment on `U`, when the sets `b j`, `j ∈ J`,
are revealed one after the other. -/
theorem FKGLaw.cex_abs_ratio_sub_one_le {μ : Measure (S → Bool)} (h : FKGLaw μ) {ι : Type*} (J : Finset ι) (b : ι → Finset S)
    (U : Finset S) (e : Bool) {κ : ℝ} (hU : ∀ j ∈ J, Disjoint U (b j))
    (hκ : ∀ j ∈ J, ∀ c : Bool, |cpr μ (b j) (fun _ => c) U (fun _ => e) - pr μ U fun _ => e| ≤ κ * pr μ U fun _ => e) :
    ∫ σ, |cpr μ (J.biUnion b) σ U (fun _ => e) / pr μ U (fun _ => e) - 1| ∂μ ≤ J.card * (2 * κ) := by
  classical
  have := h.prob
  have hp := h.pos U fun _ => e
  induction J using Finset.induction_on with
  | empty =>
    have e0 : ∀ σ, cpr μ ∅ σ U (fun _ => e) / pr μ U (fun _ => e) - 1 = 0 := fun σ => by
      rw [h.cpr_empty, div_self hp.ne', sub_self]
    simp [e0]
  | insert j J hj ih =>
    have ih' := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi)) fun i hi => hκ i (Finset.mem_insert_of_mem hi)
    have hjU := hU j (Finset.mem_insert_self _ _)
    have hPU : Disjoint U (J.biUnion b) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun i hi => hU i (Finset.mem_insert_of_mem hi)
    have hinc := h.sum_increments hPU hjU e
    have hstep : |cpr μ (b j) (fun _ => true) U (fun _ => e) - cpr μ (b j) (fun _ => false) U (fun _ => e)| /
        pr μ U (fun _ => e) ≤ 2 * κ := by
      rw [div_le_iff₀ hp]
      have h1 := abs_le.1 (hκ j (Finset.mem_insert_self _ _) true)
      have h2 := abs_le.1 (hκ j (Finset.mem_insert_self _ _) false)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [Finset.biUnion_insert, Finset.union_comm (b j), Finset.card_insert_of_notMem hj]
    set P := J.biUnion b
    have d1 := dependsOn_mono (B := P ∪ b j) subset_rfl (dependsOn_cpr_left μ (P ∪ b j) U fun _ => e)
    have d2 := dependsOn_mono (Finset.subset_union_left (s₂ := b j)) (dependsOn_cpr_left μ P U fun _ => e)
    have i1 : Integrable (fun σ => |cpr μ (P ∪ b j) σ U (fun _ => e) / pr μ U (fun _ => e) -
        cpr μ P σ U (fun _ => e) / pr μ U (fun _ => e)|) μ :=
      integrable_of_dependsOn μ (dependsOn_op₂ (fun s t => |s / pr μ U (fun _ => e) - t / pr μ U (fun _ => e)|) d1 d2)
    have i2 : Integrable (fun σ => |cpr μ P σ U (fun _ => e) / pr μ U (fun _ => e) - 1|) μ :=
      integrable_of_dependsOn μ (dependsOn_op (fun t => |t / pr μ U (fun _ => e) - 1|) d2)
    have i3 : Integrable (fun σ => |cpr μ (P ∪ b j) σ U (fun _ => e) / pr μ U (fun _ => e) - 1|) μ :=
      integrable_of_dependsOn μ (dependsOn_op (fun t => |t / pr μ U (fun _ => e) - 1|) d1)
    have h3 := integral_mono i3 (i1.add i2) fun σ => abs_sub_le (cpr μ (P ∪ b j) σ U (fun _ => e) / pr μ U (fun _ => e))
      (cpr μ P σ U (fun _ => e) / pr μ U (fun _ => e)) 1
    have h4 := integral_add i1 i2
    simp only [Pi.add_apply] at h3 h4
    rw [h4] at h3
    push_cast
    linarith

/-- A bounded cross ratio bounds conditional means of nonnegative functions by the means without condition. -/
theorem FKGLaw.cex_le_exp_mul {μ : Measure (S → Bool)} (h : FKGLaw μ) {T V : Finset S} (hTV : Disjoint T V) (w : S → Bool)
    {G : ℝ} (hG : Gam μ ∅ w T V ≤ G) {f : (S → Bool) → ℝ} (hf : DependsOn f (T : Set S)) (h0 : ∀ σ, 0 ≤ f σ) :
    cex μ V w f ≤ Real.exp G * ∫ σ, f σ ∂μ := by
  have hprob : ∀ ξ, cpr μ V w T ξ ≤ Real.exp G * cpr μ ∅ w T ξ := by
    intro ξ
    have h1 := (h.density_bounds ∅ w hTV ξ w).2
    rw [h.cpr_pair ∅ w hTV, Finset.empty_union, Finset.piecewise_empty] at h1
    have hV := h.cpr_pos ∅ w V w
    refine le_of_mul_le_mul_left (h1.trans ?_) hV
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hG) (mul_pos (h.cpr_pos ∅ w T ξ) hV).le
    refine h2.trans (le_of_eq ?_)
    ring
  have hs : T \ V = T \ ∅ := by rw [Finset.sdiff_eq_self_of_disjoint hTV, Finset.sdiff_empty]
  rw [← h.cex_empty w f, h.cex_eq_sum V w T (dependsOn_mono Finset.subset_union_right hf),
    h.cex_eq_sum ∅ w T (dependsOn_mono Finset.subset_union_right hf), hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have e : f (V.piecewise w ξ) = f (Finset.piecewise ∅ w ξ) := by
    refine hf fun x hx => ?_
    simp [Finset.disjoint_left.1 hTV hx]
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hprob ξ) (h0 _)

/-- **Improvement of the rate.** The bound `Y(s) ≤ 20 s K(s/3)` for `s ≥ 60`, if `Y(s/18) ≤ y` and `1200 e^{C₀} s³ y ≤ 1/4`. -/
theorem FKGLaw.patchRatio_improve {R : ℕ} {μ : Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ}
    (hL : LocalBound C₀ R μ) (hR : 1 ≤ R) {s y κ : ℝ} (hs : 60 ≤ s) (hY : PatchRatio R μ (s / 18) y)
    (hK : TwoPatchRatio R μ (s / 3) κ) (hsmall : 1200 * Real.exp C₀ * s ^ 3 * y ≤ 1 / 4) :
    PatchRatio R μ s (20 * s * κ) := by
  classical
  intro U V hU hUV e c
  have := h.prob
  have hy0 := hY.nonneg h
  have hκ0 : 0 ≤ κ := by
    have key := hK ∅ ∅ ⟨fun _ => (0, 0), fun x hx => by simp at hx⟩ ⟨fun _ => (0, 0), fun x hx => by simp at hx⟩
      (fun x hx => by simp at hx) true true
    simpa [pr_empty] using key
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hUVd : Disjoint U V := hUV.disjoint (by linarith)
  rw [h.ratio_iff hUVd]
  have hpU := h.pos U fun _ => e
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
  set k : ℕ := ⌊s / 2 * R⌋₊ with hk
  have hk1 : (k : ℝ) ≤ s / 2 * R := Nat.floor_le (by positivity)
  have hk2 : s / 2 * R < k + 1 := Nat.lt_floor_add_one _
  have hRk : (R : ℤ) ≤ k := by
    have : (R : ℝ) < k + 1 := lt_of_le_of_lt (by nlinarith) hk2
    have h1 : (R : ℤ) < k + 1 := by exact_mod_cast this
    omega
  obtain ⟨J, b, hJ, hb1, hbd, hbs⟩ := exists_shell_cover hR A k
  set T := J.biUnion b with hT
  have hJs : (J.card : ℝ) ≤ 5 * s := by
    have h2 : (J.card : ℝ) ≤ (A.card : ℝ) * (4 * ((2 * (k + 1) / R + 1 : ℕ) : ℝ)) := by exact_mod_cast hJ
    have h3 := sidePatches_le hR hk1
    have h4 : (A.card : ℝ) ≤ 1 := by exact_mod_cast hA1
    refine h2.trans ((mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_)
    linarith
  -- distances
  have hbU : ∀ j ∈ J, FarApart R (s / 3) (U : Set Site) (b j) := by
    intro j hj x hx y hy
    have := siteDist_shell_ge hR hk2 ((hbd j hj y hy).1 a haA) (haU x hx)
    linarith
  have hTV : FarApart R (s / 3) (T : Set Site) V := by
    intro y hy v hv
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    obtain ⟨a', ha'A, ha'⟩ := (hbd j hj y hyj).2
    have := siteDist_shell_far hR hk1 ha' (hUV a' (hAU ha'A) v hv)
    linarith
  have hs3 : 0 < s / 3 := by linarith
  have hUT : Disjoint U T := (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => (hbU j hj).disjoint hs3
  have hTVd : Disjoint T V := hTV.disjoint hs3
  -- the density on the whole separator
  have hG : Gam μ ∅ (fun _ => c) T V ≤ 1 / 4 := by
    have h1 : 144 * Real.exp C₀ * (J.card : ℝ) ^ 2 * (s / 3) * y ≤ 1200 * Real.exp C₀ * s ^ 3 * y := by
      have h2 : (J.card : ℝ) ^ 2 ≤ (5 * s) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hJs 2
      have h3 : 0 ≤ 48 * Real.exp C₀ * s * y := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      calc 144 * Real.exp C₀ * (J.card : ℝ) ^ 2 * (s / 3) * y = 48 * Real.exp C₀ * s * y * (J.card : ℝ) ^ 2 := by ring
        _ ≤ 48 * Real.exp C₀ * s * y * (5 * s) ^ 2 := h4
        _ = 1200 * Real.exp C₀ * s ^ 3 * y := by ring
    have hY' : PatchRatio R μ (s / 3 / 6) y := by
      have e6 : s / 3 / 6 = s / 18 := by ring
      rw [e6]; exact hY
    exact (h.mix_many hM hL hR (N := ∅) (by linarith) (CoveredBy.biUnion J b hb1) hTV (Finset.empty_subset _) _ hY'
      (h1.trans hsmall)).trans (h1.trans hsmall)
  have hexp : Real.exp (1 / 4) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
    linarith
  -- the mean of the relative conditional probability given the separator
  let f : Config → ℝ := fun σ => |cpr μ T σ U (fun _ => e) / pr μ U (fun _ => e) - 1|
  have hfd : DependsOn f (T : Set Site) :=
    dependsOn_op (fun t => |t / pr μ U (fun _ => e) - 1|) (dependsOn_cpr_left μ T U fun _ => e)
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ => abs_nonneg _
  have hmean : ∫ σ, f σ ∂μ ≤ J.card * (2 * κ) :=
    h.cex_abs_ratio_sub_one_le J b U e (fun j hj => (hbU j hj).disjoint hs3) fun j hj c' =>
      (h.ratio_iff ((hbU j hj).disjoint hs3) e c').1 (hK U (b j) hU (hb1 j hj) (hbU j hj) e c')
  have hcond : cex μ V (fun _ => c) f ≤ 2 * (J.card * (2 * κ)) := by
    refine (h.cex_le_exp_mul hTVd (fun _ => c) hG hfd hf0).trans ?_
    exact mul_le_mul hexp hmean (integral_nonneg hf0) (by norm_num)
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
  have hmark : cpr μ V (fun _ => c) U (fun _ => e) = cex μ V (fun _ => c) fun σ => cpr μ T σ U fun _ => e := by
    rw [← h.cex_cpr V (fun _ => c) hUT fun _ => e]
    refine h.cex_congr_fun fun σ _ => ?_
    rw [Finset.union_comm V T, h.cpr_eq_of_sep hUVd hsep]
  have hdiff : cpr μ V (fun _ => c) U (fun _ => e) - pr μ U (fun _ => e) =
      pr μ U (fun _ => e) * cex μ V (fun _ => c) fun σ => cpr μ T σ U (fun _ => e) / pr μ U (fun _ => e) - 1 := by
    have hd := dependsOn_cpr_left μ T U fun _ => e
    rw [← h.cex_const_mul, hmark]
    have h1 := h.cex_sub V (fun _ => c) hd (g := fun _ => pr μ U fun _ => e) fun _ _ _ => rfl
    rw [h.cex_const] at h1
    rw [← h1]
    refine congrArg _ (funext fun σ => ?_)
    field_simp
  rw [hdiff, abs_mul, abs_of_pos hpU, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hpU.le
  refine (h.abs_cex_le V _ _).trans (hcond.trans ?_)
  have := mul_le_mul_of_nonneg_right hJs hκ0
  linarith

end IsingParticleCounting
