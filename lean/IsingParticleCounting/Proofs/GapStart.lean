-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Start
public import IsingParticleCounting.Proofs.FKGCrossRatio
public import IsingParticleCounting.Proofs.FKGPin
public import IsingParticleCounting.Proofs.RowGap

@[expose] public section

/-!
# Two distant patches

The gap of the row bounds the dependence of two patches: two rows between them, each one unit away from its patch, carry conditional
densities that are bounded by the local bound, and the semigroup acts over the remaining time.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-! ### Functions of two rows -/

/-- The powers of the transfer operator on the functions with mean zero. -/
theorem norm_transfer_le_of_gap (hu : 0 ≤ u) (hgap : RowGap u R) (n : ℕ) {f : RowSpace u R} (hf : ⟪rowVac u R, f⟫_ℂ = 0) :
    ‖transfer u R n f‖ ≤ Real.exp (-(7 / R)) ^ n * ‖f‖ := by
  have horth : ∀ k : ℕ, ⟪rowVac u R, transfer u R k f⟫_ℂ = 0 := fun k => by
    rw [← inner_transfer_symm hu, transfer_rowVac hu, hf]
  induction n with
  | zero => rw [transfer_zero hu, pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [add_comm n 1, transfer_add hu, ContinuousLinearMap.comp_apply, pow_add, pow_one, mul_assoc]
    exact (hgap _ (horth n)).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

/-- The covariance of two bounded functions of the rows at the times `t` and `t + n`. -/
theorem abs_cov_rows_le (hu : 0 ≤ u) (hgap : RowGap u R) (t : ℤ) (n : ℕ) {φ ψ : (ℤ → Bool) → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {A B : ℝ} (hA : ∀ x, |φ x| ≤ A) (hB : ∀ x, |ψ x| ≤ B) :
    |∫ σ, φ (rowAt t σ) * ψ (rowAt (t + n) σ) ∂(law u R) -
      (∫ σ, φ (rowAt t σ) ∂(law u R)) * ∫ σ, ψ (rowAt (t + n) σ) ∂(law u R)| ≤ Real.exp (-(7 / R)) ^ n * (A * B) := by
  have hprob := isProbabilityMeasure_rowLaw hu R
  have hm : ∀ {χ : (ℤ → Bool) → ℝ}, Continuous χ → ∀ {K : ℝ}, (∀ x, |χ x| ≤ K) → MemLp (fun x => (χ x : ℂ)) 2 (rowLaw u R) := by
    intro χ hχ K hK
    refine MemLp.of_bound (Complex.continuous_ofReal.comp hχ).aestronglyMeasurable K (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_real]; exact hK x
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => true)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => true)
  set f : RowSpace u R := (hm hφ hA).toLp _ with hf
  set g : RowSpace u R := (hm hψ hB).toLp _ with hg
  have hnorm : ∀ {χ : (ℤ → Bool) → ℝ} (hχ : Continuous χ) {K : ℝ} (hK : ∀ x, |χ x| ≤ K), 0 ≤ K → ‖(hm hχ hK).toLp _‖ ≤ K := by
    intro χ hχ K hK hK0
    have h1 := Lp.norm_le_of_ae_bound (p := 2) (μ := rowLaw u R) (f := (hm hχ hK).toLp _) hK0
      ((hm hχ hK).coeFn_toLp.mono fun x hx => by rw [hx, Complex.norm_real]; exact hK x)
    simpa [measureUnivNNReal] using h1
  have hread : ∀ (s : ℤ) {χ : (ℤ → Bool) → ℝ} (hχ : Continuous χ) {K : ℝ} (hK : ∀ x, |χ x| ≤ K),
      readRow u R s ((hm hχ hK).toLp _) =ᵐ[law u R] fun σ => (χ (rowAt s σ) : ℂ) := by
    intro s χ hχ K hK
    filter_upwards [coeFn_readRow hu R s ((hm hχ hK).toLp _),
      (measurePreserving_rowAt hu R s).quasiMeasurePreserving.ae (hm hχ hK).coeFn_toLp] with σ h1 h2
    rw [h1, h2]
  -- the three integrals as scalar products
  have h1 : ⟪f, transfer u R n g⟫_ℂ = ((∫ σ, φ (rowAt t σ) * ψ (rowAt (t + n) σ) ∂(law u R) : ℝ) : ℂ) := by
    rw [inner_transfer, ← inner_readRow_shift hu R 0 n t, zero_add, add_comm (n : ℤ) t, L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hread t hφ hA, hread (t + n) hψ hB] with σ e1 e2
    rw [e1, e2]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  have h2 : ∀ (s : ℤ) {χ : (ℤ → Bool) → ℝ} (hχ : Continuous χ) {K : ℝ} (hK : ∀ x, |χ x| ≤ K),
      ⟪rowVac u R, (hm hχ hK).toLp _⟫_ℂ = ((∫ σ, χ (rowAt s σ) ∂(law u R) : ℝ) : ℂ) := by
    intro s χ hχ K hK
    rw [inner_rowVac hu, integral_congr_ae (hm hχ hK).coeFn_toLp, integral_complex_ofReal, ← (measurePreserving_rowAt hu R s).map_eq,
      integral_map (measurable_rowAt s).aemeasurable hχ.aestronglyMeasurable]
  have hee : ⟪rowVac u R, rowVac u R⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, norm_rowVac hu]; norm_num
  set g₀ : RowSpace u R := g - ⟪rowVac u R, g⟫_ℂ • rowVac u R with hg₀
  have h3 : ⟪rowVac u R, g₀⟫_ℂ = 0 := by rw [hg₀, inner_sub_right, inner_smul_right, hee, mul_one, sub_self]
  have h4 : ‖g₀‖ ≤ B := by
    have h5 := norm_add_sq (𝕜 := ℂ) g₀ (⟪rowVac u R, g⟫_ℂ • rowVac u R)
    rw [inner_smul_right, ← inner_conj_symm g₀, h3, map_zero, mul_zero, map_zero, mul_zero, add_zero, hg₀, sub_add_cancel, ← hg₀] at h5
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (hnorm hψ hB hB0)
    rw [h5]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h6 : ⟪f, transfer u R n g₀⟫_ℂ = ((∫ σ, φ (rowAt t σ) * ψ (rowAt (t + n) σ) ∂(law u R) -
      (∫ σ, φ (rowAt t σ) ∂(law u R)) * ∫ σ, ψ (rowAt (t + n) σ) ∂(law u R) : ℝ) : ℂ) := by
    rw [hg₀, map_sub, map_smul, transfer_rowVac hu, inner_sub_right, inner_smul_right, h1, hg, h2 (t + n) hψ hB, ← inner_conj_symm f, hf,
      h2 t hφ hA, Complex.conj_ofReal]
    push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← h6]
  refine (norm_inner_le_norm _ _).trans ?_
  have h7 := norm_transfer_le_of_gap hu hgap n h3
  calc ‖f‖ * ‖transfer u R n g₀‖ ≤ A * (Real.exp (-(7 / R)) ^ n * B) :=
        mul_le_mul (hnorm hφ hA hA0) (h7.trans (mul_le_mul_of_nonneg_left h4 (by positivity))) (norm_nonneg _) hA0
    _ = _ := by ring

/-! ### Two sets on the two sides of two rows -/

/-- The conditional probability of an assignment on `U` given the spins on a set `N` with a bounded cross ratio. -/
theorem cex_ind_le {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) {U N : Finset S} (hd : Disjoint U N) {C : ℝ}
    (hG : ∀ n, Gam μ ∅ n U N ≤ C) (ξ σ : S → Bool) :
    |cex μ N σ ((cyl U ξ).indicator fun _ => 1)| ≤ Real.exp C * pr μ U ξ := by
  have h1 : cex μ N σ ((cyl U ξ).indicator fun _ => 1) = cpr μ N σ U ξ := by
    rw [h.cpr_eq_cex, Finset.sdiff_eq_self_of_disjoint hd]
  rw [h1, abs_of_nonneg (cpr_nonneg _ _ _ _ _)]
  have h2 := (h.density_bounds ∅ σ hd ξ σ).2
  rw [h.cpr_empty, h.cpr_empty, h.cpr_empty] at h2
  have h4 : pr μ (N ∪ U) (N.piecewise σ ξ) = pr μ (U ∪ N) (U.piecewise ξ σ) := by
    rw [Finset.union_comm]
    refine pr_congr μ fun x hx => ?_
    rcases Finset.mem_union.1 hx with hx | hx
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hd hx)]
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hd hx)]
  rw [cpr, h4, div_le_iff₀ (h.pos _ _)]
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hG σ)) (mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _))

/-- The configuration with the row `x` at all times. -/
theorem allRows_rowAt (t : ℤ) (σ : Config) {x : Site} (hx : x.2 = t) : allRows (rowAt t σ) x = σ x := by
  subst hx; rfl

theorem continuous_cex_row (μ : Measure Config) (N : Finset Site) (F : Config → ℝ) : Continuous fun x : ℤ → Bool => cex μ N (allRows x) F := by
  refine LatticeGibbs.Local.continuous ⟨N.image Prod.fst, fun x y hxy => cex_congr_left μ (fun z hz => ?_) F⟩
  exact hxy _ (Finset.mem_image_of_mem _ hz)

/-- Two sets on the two sides of the rows at the times `t` and `t + n`. -/
theorem abs_cov_sides_le (hu : 0 ≤ u) (hgap : RowGap u R) {U V : Finset Site} (t : ℤ) {n : ℕ} (hn : 1 ≤ n) (hU : ∀ x ∈ U, x.2 < t)
    (hV : ∀ x ∈ V, t + n < x.2) {C : ℝ} (hGU : ∀ N : Finset Site, (∀ x ∈ N, x.2 = t) → ∀ m, Gam (law u R) ∅ m U N ≤ C)
    (hGV : ∀ N : Finset Site, (∀ x ∈ N, x.2 = t + n) → ∀ m, Gam (law u R) ∅ m V N ≤ C) (ξ ζ : Config) :
    |∫ σ, (cyl U ξ).indicator (fun _ => (1 : ℝ)) σ * (cyl V ζ).indicator (fun _ => (1 : ℝ)) σ ∂(law u R) -
      pr (law u R) U ξ * pr (law u R) V ζ| ≤
      Real.exp (-(7 / R)) ^ n * (Real.exp C * pr (law u R) U ξ * (Real.exp C * pr (law u R) V ζ)) := by
  classical
  have hF := law_fkg hu R
  have := hF.prob
  set F : Config → ℝ := (cyl U ξ).indicator fun _ => 1 with hFdef
  set G : Config → ℝ := (cyl V ζ).indicator fun _ => 1 with hGdef
  have dF : DependsOn F (U : Set Site) := dependsOn_indicator_cyl U ξ
  have dG : DependsOn G (V : Set Site) := dependsOn_indicator_cyl V ζ
  have hG0 : ∀ σ, 0 ≤ G σ := fun σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ
  have hG1 : ∀ σ, G σ ≤ 1 := fun σ => Set.indicator_le_self' (fun _ _ => zero_le_one) σ
  have hint : ∀ (A : Finset Site) (χ : Config), ∫ σ, (cyl A χ).indicator (fun _ => (1 : ℝ)) σ ∂(law u R) = pr (law u R) A χ := fun A χ => by
    rw [integral_indicator_const _ (measurableSet_cyl _ _), smul_eq_mul, mul_one]; rfl
  have hadj : ∀ s : ℤ, ∀ x y : Site, Adj x y → x ∈ {x : Site | x.2 < s} → y ∉ {x : Site | x.2 < s} →
      x ∈ {x : Site | x.2 = s} ∨ y ∈ {x : Site | x.2 = s} := fun s x y hxy hx hy => Or.inr (by
    unfold Adj at hxy
    simp only [Set.mem_ofPred_eq, not_lt] at hx hy ⊢
    have h3 := le_abs_self (y.2 - x.2)
    rw [abs_sub_comm] at h3
    have h4 := abs_nonneg (x.1 - y.1)
    omega)
  -- the bound for the two conditional probabilities given finite parts of the two rows
  have hfin : ∀ N N' : Finset Site, (∀ x ∈ N, x.2 = t) → (∀ x ∈ N', x.2 = t + n) →
      |∫ σ, cex (law u R) N σ F * cex (law u R) N' σ G ∂(law u R) - pr (law u R) U ξ * pr (law u R) V ζ| ≤
        Real.exp (-(7 / R)) ^ n * (Real.exp C * pr (law u R) U ξ * (Real.exp C * pr (law u R) V ζ)) := by
    intro N N' hN hN'
    have h1 := abs_cov_rows_le hu hgap t n (continuous_cex_row (law u R) N F) (continuous_cex_row (law u R) N' G)
      (fun x => cex_ind_le hF (Finset.disjoint_left.2 fun z hz hz' => by have := hU z hz; have := hN z hz'; omega) (hGU N hN) ξ _)
      (fun x => cex_ind_le hF (Finset.disjoint_left.2 fun z hz hz' => by have := hV z hz; have := hN' z hz'; omega) (hGV N' hN') ζ _)
    have e1 : ∀ σ, cex (law u R) N (allRows (rowAt t σ)) F = cex (law u R) N σ F := fun σ =>
      cex_congr_left _ (fun x hx => allRows_rowAt t σ (hN x hx)) F
    have e2 : ∀ σ, cex (law u R) N' (allRows (rowAt (t + n) σ)) G = cex (law u R) N' σ G := fun σ =>
      cex_congr_left _ (fun x hx => allRows_rowAt (t + n) σ (hN' x hx)) G
    simp only [e1, e2] at h1
    have m1 : ∫ σ, cex (law u R) N σ F ∂(law u R) = pr (law u R) U ξ := by
      rw [← hint U ξ]
      have := integral_cex_mul hF N dF (G := fun _ => 1) (fun _ _ _ => rfl)
      simpa only [mul_one] using this
    have m2 : ∫ σ, cex (law u R) N' σ G ∂(law u R) = pr (law u R) V ζ := by
      rw [← hint V ζ]
      have := integral_cex_mul hF N' dG (G := fun _ => 1) (fun _ _ _ => rfl)
      simpa only [mul_one] using this
    rwa [m1, m2] at h1
  -- the second row
  have hsnd : ∀ N : Finset Site, (∀ x ∈ N, x.2 = t) →
      |∫ σ, cex (law u R) N σ F * G σ ∂(law u R) - pr (law u R) U ξ * pr (law u R) V ζ| ≤
        Real.exp (-(7 / R)) ^ n * (Real.exp C * pr (law u R) U ξ * (Real.exp C * pr (law u R) V ζ)) := by
    intro N hN
    have h1 := tendsto_integral_cex_mul_cex_of_local (D := {x : Site | x.2 < t + n}) (S := {x : Site | x.2 = t + n}) hF (law_markov hu R)
      (law_plusState hu R) (hadj (t + n)) (fun x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; omega) (dependsOn_cex (law u R) N F)
      (fun x hx => by have := hN x hx; simp only [Set.mem_ofPred_eq]; omega) (V := V)
      (fun x hx => by have := hV x hx; simp only [Set.mem_ofPred_eq]; omega) dG hG0 hG1
    refine le_of_tendsto ((h1.sub_const _).abs) (Eventually.of_forall fun Λ => ?_)
    have h2 := integral_cex_mul hF (sep {x : Site | x.2 = t + n} Λ) (dependsOn_cex (law u R) N F)
      (dependsOn_cex (law u R) (sep {x : Site | x.2 = t + n} Λ) G)
    rw [h2]
    exact hfin N _ hN fun x hx => (mem_sep.1 hx).2
  have h1 := tendsto_integral_cex_mul_cex_of_local (D := {x : Site | x.2 < t}) (S := {x : Site | x.2 = t}) hF (law_markov hu R)
    (law_plusState hu R) (hadj t) (fun x hx => by simp only [Set.mem_ofPred_eq] at hx ⊢; omega) dF
    (fun x hx => by have := hU x hx; simp only [Set.mem_ofPred_eq]; omega) (V := V)
    (fun x hx => by have := hV x hx; simp only [Set.mem_ofPred_eq]; omega) dG hG0 hG1
  refine le_of_tendsto ((h1.sub_const _).abs) (Eventually.of_forall fun Λ => ?_)
  have h2 := integral_cex_mul hF (sep {x : Site | x.2 = t} Λ) dG (dependsOn_cex (law u R) (sep {x : Site | x.2 = t} Λ) F)
  have h3 := hsnd (sep {x : Site | x.2 = t} Λ) fun x hx => (mem_sep.1 hx).2
  simp only [mul_comm (cex (law u R) (sep {x : Site | x.2 = t} Λ) _ G), mul_comm (G _)] at h2
  rw [h2]
  exact h3

/-! ### The geometry of two patches -/

theorem siteDist_le_one (hR : 1 ≤ R) {x y : Site} (h1 : |x.1 - y.1| ≤ R) (h2 : |x.2 - y.2| ≤ R) : siteDist R x y ≤ 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [siteDist, div_le_one hR0]
  exact_mod_cast max_le h1 h2

theorem integral_two (μ : Measure Config) [IsProbabilityMeasure μ] {U V : Finset Site} (hd : Disjoint U V) (b c : Bool) :
    ∫ σ, (cyl U fun _ => b).indicator (fun _ => (1 : ℝ)) σ * (cyl V fun _ => c).indicator (fun _ => (1 : ℝ)) σ ∂μ =
      pr μ (U ∪ V) (two U b c) := by
  have h1 : ∀ σ : Config, (cyl U fun _ => b).indicator (fun _ => (1 : ℝ)) σ * (cyl V fun _ => c).indicator (fun _ => (1 : ℝ)) σ =
      (cyl (U ∪ V) (two U b c)).indicator (fun _ => (1 : ℝ)) σ := by
    intro σ
    rw [two, cyl_union, Finset.sdiff_eq_self_of_disjoint hd.symm]
    by_cases h2 : σ ∈ cyl U fun _ => b <;> by_cases h3 : σ ∈ cyl V fun _ => c <;> simp [h2, h3]
  rw [integral_congr_ae (Eventually.of_forall h1), integral_indicator_const _ (measurableSet_cyl _ _), smul_eq_mul, mul_one]
  rfl

/-- Two patches that are separated in time. -/
theorem two_patches_time (hu : 0 ≤ u) (hR : 1 ≤ R) (hgap : RowGap u R) {C : ℝ} (hL : LocalBound C R (law u R)) {U V : Finset Site}
    {x₀ y₀ : Site} (hU : ∀ x ∈ U, |x₀.1 - x.1| ≤ R ∧ |x₀.2 - x.2| ≤ R) (hV : ∀ y ∈ V, |y₀.1 - y.1| ≤ R ∧ |y₀.2 - y.2| ≤ R)
    {s : ℝ} (hs : 5 ≤ s) (hsep : s * R ≤ ((y₀.2 - x₀.2 : ℤ) : ℝ)) (b c : Bool) :
    |pr (law u R) (U ∪ V) (two U b c) - pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)| ≤
      Real.exp (2 * C + 28) * Real.exp (-7 * s) * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) := by
  have := isProbabilityMeasure_law hu R
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hinv : ((R : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hR)
  have h5 : (5 * R : ℤ) ≤ y₀.2 - x₀.2 := by
    have : ((5 * R : ℤ) : ℝ) ≤ ((y₀.2 - x₀.2 : ℤ) : ℝ) := by
      push_cast at hsep ⊢
      nlinarith
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = y₀.2 - x₀.2 - 4 * R := ⟨(y₀.2 - x₀.2 - 4 * R).toNat, by omega⟩
  have hRZ : (1 : ℤ) ≤ R := by exact_mod_cast hR
  have hUt : ∀ x ∈ U, x.2 < x₀.2 + 2 * R := fun x hx => by have := abs_le.1 (hU x hx).2; omega
  have hVt : ∀ x ∈ V, x₀.2 + 2 * R + n < x.2 := fun x hx => by have := abs_le.1 (hV x hx).2; omega
  have hfar : ∀ x z : Site, (R : ℤ) ≤ |x.2 - z.2| → (1 : ℝ) / 2 ≤ siteDist R x z := fun x z hxz => by
    rw [siteDist, le_div_iff₀ hR0]
    have h1 : ((R : ℤ) : ℝ) ≤ ((max |x.1 - z.1| |x.2 - z.2| : ℤ) : ℝ) := by exact_mod_cast hxz.trans (le_max_right _ _)
    have h2 : ((R : ℤ) : ℝ) = R := by norm_cast
    linarith
  have key := abs_cov_sides_le hu hgap (x₀.2 + 2 * R) (n := n) (by omega) hUt hVt (C := C)
    (fun N hN m => hL 1 x₀ ∅ U N m hinv le_rfl (fun y hy => siteDist_le_one hR (hU y hy).1 (hU y hy).2) fun x hx z hz => hfar x z (by
      have h1 := abs_le.1 (hU x hx).2
      have h2 := hN z hz
      have h3 := neg_le_abs (x.2 - z.2)
      omega))
    (fun N hN m => hL 1 y₀ ∅ V N m hinv le_rfl (fun y hy => siteDist_le_one hR (hV y hy).1 (hV y hy).2) fun x hx z hz => hfar x z (by
      have h1 := abs_le.1 (hV x hx).2
      have h2 := hN z hz
      have h3 := le_abs_self (x.2 - z.2)
      omega)) (fun _ => b) fun _ => c
  have hd : Disjoint U V := Finset.disjoint_left.2 fun x hx hy => by have h1 := hUt x hx; have h2 := hVt x hy; omega
  rw [integral_two _ hd] at key
  refine key.trans ?_
  have hpp : 0 ≤ pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c) := mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _)
  have hexp : Real.exp (-(7 / R)) ^ n * (Real.exp C * Real.exp C) ≤ Real.exp (2 * C + 28) * Real.exp (-7 * s) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : (n : ℝ) = ((y₀.2 - x₀.2 : ℤ) : ℝ) - 4 * R := by exact_mod_cast hn
    have h2 : s - 4 ≤ (n : ℝ) / R := by rw [le_div_iff₀ hR0, h1]; linarith
    have h3 : (n : ℝ) * -(7 / R) = -7 * (n / R) := by ring
    rw [h3]
    linarith
  calc _ = Real.exp (-(7 / R)) ^ n * (Real.exp C * Real.exp C) * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp hpp

/-- The exchange of space and time. -/
def swapSites : Site ≃ Site := Equiv.prodComm ℤ ℤ

theorem adj_swapSites (x y : Site) : Adj (swapSites x) (swapSites y) ↔ Adj x y := by
  change |x.2 - y.2| + |x.1 - y.1| = 1 ↔ |x.1 - y.1| + |x.2 - y.2| = 1
  rw [add_comm]

theorem pr_swap (hu : 0 ≤ u) (R : ℕ) (A : Finset Site) (ξ : Config) :
    pr (law u R) (A.map swapSites.toEmbedding) ξ = pr (law u R) A fun x => ξ (swapSites x) := by
  have h1 := (law_symm hu R swapSites adj_swapSites).measureReal_preimage
    (measurableSet_cyl A fun x => ξ (swapSites x)).nullMeasurableSet
  rw [pr, pr, ← h1]
  congr 1
  ext σ
  simp only [mem_cyl, Set.mem_preimage, Finset.mem_map_equiv]
  constructor
  · intro h x hx
    exact h (swapSites x) (by rwa [Equiv.symm_apply_apply])
  · intro h x hx
    have := h _ hx
    rwa [Equiv.apply_symm_apply] at this

/-- **Two patches**: the rate `7` for all distances `s ≥ 1`. -/
theorem twoPatch_of_local (hu : 0 ≤ u) (hR : 1 ≤ R) (hgap : RowGap u R) {C : ℝ} (hC : 0 ≤ C) (hL : LocalBound C R (law u R)) {s : ℝ}
    (hs : 1 ≤ s) : TwoPatchRatio R (law u R) s (Real.exp (2 * C + 40) * Real.exp (-7 * s)) := by
  intro U V hUc hVc hUV b c
  have hF := law_fkg hu R
  have := hF.prob
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hpp : 0 ≤ pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c) := mul_nonneg (pr_nonneg _ _ _) (pr_nonneg _ _ _)
  have hrhs : 0 ≤ Real.exp (2 * C + 40) * Real.exp (-7 * s) * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) := by positivity
  have hself : ∀ x : Site, siteDist R x x = 0 := fun x => by simp [siteDist]
  have hd : Disjoint U V := Finset.disjoint_left.2 fun x hx hy => by have := hUV x hx x hy; rw [hself] at this; linarith
  have hV2 : pr (law u R) (U ∪ V) (two U b c) = pr (law u R) (V ∪ U) (two V c b) := by
    rw [Finset.union_comm]
    refine pr_congr _ fun x hx => ?_
    unfold two
    rcases Finset.mem_union.1 hx with hx | hx
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.1 hd hx)]
    · rw [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hd hx)]
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [Finset.empty_union, pr_empty, one_mul, two, Finset.piecewise_empty, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (pr_nonneg _ _ _)
  rcases V.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · rw [hV2, Finset.empty_union, pr_empty, mul_one, two, Finset.piecewise_empty, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (pr_nonneg _ _ _)
  -- the size of a patch
  have hsize : ∀ {W : Finset Site}, CoveredBy R 1 (W : Set Site) → ∀ {z : Site}, z ∈ W → ∀ y ∈ W, |z.1 - y.1| ≤ R ∧ |z.2 - y.2| ≤ R := by
    rintro W ⟨e, he⟩ z hz y hy
    obtain ⟨i, h1, h2⟩ := he z hz
    obtain ⟨j, h3, h4⟩ := he y hy
    obtain rfl : i = j := Subsingleton.elim i j
    have hdiv : ∀ p q : ℤ, ∀ a : ℝ, |(p : ℝ) / R - a| ≤ 1 / 2 → |(q : ℝ) / R - a| ≤ 1 / 2 → |p - q| ≤ (R : ℤ) := by
      intro p q a hp hq
      have h5 : |((p - q : ℤ) : ℝ)| ≤ R := by
        have h6 : ((p - q : ℤ) : ℝ) = (((p : ℝ) / R - a) - ((q : ℝ) / R - a)) * R := by push_cast; field_simp; ring
        rw [h6, abs_mul, abs_of_pos hR0]
        have h7 := abs_sub ((p : ℝ) / R - a) ((q : ℝ) / R - a)
        nlinarith
      exact_mod_cast h5
    exact ⟨hdiv _ _ _ h1 h3, hdiv _ _ _ h2 h4⟩
  have hUs := hsize hUc hx₀
  have hVs := hsize hVc hy₀
  rcases le_or_gt s 5 with hs5 | hs5
  · -- small distances: the local bound
    have hG := hL 1 x₀ ∅ U V (fun _ => true) (inv_le_one_of_one_le₀ (by exact_mod_cast hR)) le_rfl
      (fun y hy => siteDist_le_one hR (hUs y hy).1 (hUs y hy).2) fun x hx y hy => le_trans (by linarith) (hUV x hx y hy)
    have hb := hF.density_bounds ∅ (fun _ => true) hd (fun _ => b) fun _ => c
    rw [hF.cpr_empty, hF.cpr_empty, hF.cpr_empty] at hb
    change _ ≤ pr (law u R) (U ∪ V) (two U b c) ∧ pr (law u R) (U ∪ V) (two U b c) ≤ _ at hb
    have h1 : Real.exp (Gam (law u R) ∅ (fun _ => true) U V) ≤ Real.exp C := Real.exp_le_exp.2 hG
    have h2 : 0 ≤ Real.exp (-Gam (law u R) ∅ (fun _ => true) U V) := (Real.exp_pos _).le
    have h3 : 1 ≤ Real.exp C := Real.one_le_exp hC
    have h4 : |pr (law u R) (U ∪ V) (two U b c) - pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)| ≤
        Real.exp C * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) := by
      rw [abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 hpp, mul_nonneg h2 hpp, mul_le_mul_of_nonneg_right h3 hpp]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ hpp)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · -- large distances: one of the coordinates separates the patches
    have hle : Real.exp (2 * C + 28) * Real.exp (-7 * s) * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) ≤
        Real.exp (2 * C + 40) * Real.exp (-7 * s) * (pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le) hpp
    refine le_trans ?_ hle
    have hfar := hUV x₀ hx₀ y₀ hy₀
    rw [siteDist, le_div_iff₀ hR0] at hfar
    have hcomm : pr (law u R) U (fun _ => b) * pr (law u R) V (fun _ => c) = pr (law u R) V (fun _ => c) * pr (law u R) U (fun _ => b) :=
      mul_comm _ _
    -- the exchanged patches
    have hsw : ∀ {W : Finset Site} {z : Site}, (∀ y ∈ W, |z.1 - y.1| ≤ R ∧ |z.2 - y.2| ≤ R) →
        ∀ y ∈ W.map swapSites.toEmbedding, |(swapSites z).1 - y.1| ≤ R ∧ |(swapSites z).2 - y.2| ≤ R := by
      intro W z h y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨(h w hw).2, (h w hw).1⟩
    have hpU : ∀ (W : Finset Site) (d : Bool), pr (law u R) (W.map swapSites.toEmbedding) (fun _ => d) = pr (law u R) W fun _ => d :=
      fun W d => pr_swap hu R W _
    have hpUV : ∀ (W Z : Finset Site) (d e : Bool), pr (law u R) (W.map swapSites.toEmbedding ∪ Z.map swapSites.toEmbedding)
        (two (W.map swapSites.toEmbedding) d e) = pr (law u R) (W ∪ Z) (two W d e) := by
      intro W Z d e
      rw [← Finset.map_union, pr_swap hu]
      refine pr_congr _ fun x _ => ?_
      unfold two
      by_cases hx : x ∈ W
      · rw [Finset.piecewise_eq_of_mem _ _ _ hx, 
          Finset.piecewise_eq_of_mem _ _ _ (show swapSites x ∈ W.map swapSites.toEmbedding from Finset.mem_map_of_mem _ hx)]
      · rw [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ fun hc => hx (by
          simpa using hc)]
    rcases le_total |x₀.1 - y₀.1| |x₀.2 - y₀.2| with hm | hm
    · rw [max_eq_right hm] at hfar
      rcases abs_choice (x₀.2 - y₀.2) with ha | ha <;> rw [ha] at hfar
      · rw [hV2, hcomm]
        exact two_patches_time hu hR hgap hL hVs hUs hs5.le hfar c b
      · rw [neg_sub] at hfar
        exact two_patches_time hu hR hgap hL hUs hVs hs5.le hfar b c
    · rw [max_eq_left hm] at hfar
      rcases abs_choice (x₀.1 - y₀.1) with ha | ha <;> rw [ha] at hfar
      · rw [hV2, hcomm]
        have := two_patches_time hu hR hgap hL (hsw hVs) (hsw hUs) hs5.le hfar c b
        rwa [hpUV, hpU, hpU] at this
      · rw [neg_sub] at hfar
        have := two_patches_time hu hR hgap hL (hsw hUs) (hsw hVs) hs5.le hfar b c
        rwa [hpUV, hpU, hpU] at this

/-- **The row gap and the ratio for two patches**, from the local bound. -/
theorem gapStart_of (C₀ : ℝ) (h : UniformLocalBound C₀) : ∃ C₁ : ℝ, 0 < C₁ ∧ GapStart C₁ := by
  refine ⟨Real.exp (2 * max C₀ 0 + 40), Real.exp_pos _, fun u hu hu1 => ?_⟩
  filter_upwards [h u hu hu1, rowGap_eventually u hu hu1, eventually_ge_atTop 1] with R h0 hgap hR
  exact ⟨hgap, fun s hs => twoPatch_of_local hu.le hR hgap (le_max_right _ _)
    (fun r x N U V n h1 h2 h3 h4 => (h0 r x N U V n h1 h2 h3 h4).trans (le_max_left _ _)) hs⟩

end IsingParticleCounting
