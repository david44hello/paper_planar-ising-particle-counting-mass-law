-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.State
public import IsingParticleCounting.Proofs.FKGAssociation
public import IsingParticleCounting.Proofs.RowSpace
public import IsingParticleCounting.Proofs.StripPath
public import IsingParticleCounting.Proofs.StripSecond

@[expose] public section

/-!
# The decay of covariances in time

Without a field the covariance of two spins at the time distance `n` is at most `e^{-4 (β - β*) n}` in a long strip. Covariances of boxes
with plus spins outside increase with the box, and the field lowers them, so the bound holds in the infinite volume. Sums of spins dominate
every function of finitely many spins, so the bound holds for these with a constant.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs TransferGap
open scoped Matrix

/-- **Long rectangles tend to the stationary strip**, for functions of the two rows at the times `t` and `t + n`. -/
theorem tendsto_boxMean_rect {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (a t : ℤ) {N : ℕ} (hN : 1 ≤ N) (f g : (Fin N → Bool) → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ => boxMean (nnCoupling β) .plus (fun _ => h) (rect a (t - (M : ℤ)) N (M + n + 1 + M))
      (fun σ => f (rowPiece a N t σ) * g (rowPiece a N (t + (n : ℤ)) σ))) atTop
      (𝓝 (∑ η, (rowStrip N hβ h).π η * f η * (((rowStrip N hβ h).P ^ n) *ᵥ g) η)) := by
  have h1 := (rowStrip N hβ h).tendsto_two_rows f g n (fun _ => true) fun _ => true
  rw [rowStrip_V] at h1
  refine h1.congr fun M => ?_
  rw [← boxMean_rect β h a (t - (M : ℤ)) hN f g M n M hn]
  congr 1
  funext σ
  rw [show t - (M : ℤ) + (M : ℕ) = t by ring, show t - (M : ℤ) + ((M + n : ℕ) : ℤ) = t + (n : ℤ) by push_cast; ring]

theorem norm_embed_le_one {α ι : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype ι] (s : Strip α ι) {f : α → ℝ}
    (hf : ∀ a, f a * f a = 1) : ‖s.embed f‖ ≤ 1 := by
  have h1 := s.rowCov_self_zero f
  rw [Strip.rowCov, pow_zero, Matrix.one_mulVec] at h1
  have h2 : ∑ a, s.π a * f a * f a = 1 := by
    rw [← s.sum_π]; exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, hf, mul_one]
  rw [h2] at h1
  nlinarith [norm_nonneg (s.embed f), mul_self_nonneg (∑ a, s.π a * f a)]

/-- The covariance of two spins in a box with plus spins outside and no field. -/
theorem cov_box_le {β : ℝ} (hβ : betaC < β) {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) {n : ℕ} (hn : 1 ≤ n)
    (hxy : y.2 = x.2 + n) :
    cov (boxMean (nnCoupling β) .plus (fun _ => 0) Λ) (coord x) (coord y) ≤ Real.exp (-(4 * (β - betaStar β))) ^ n := by
  have hβ0 : 0 ≤ β := (betaC_pos.trans hβ).le
  set K : ℕ := Λ.sup fun z => z.1.natAbs + z.2.natAbs with hK
  have hKz : ∀ z ∈ Λ, z.1.natAbs + z.2.natAbs ≤ K := fun z hz => Finset.le_sup (f := fun z : Site => z.1.natAbs + z.2.natAbs) hz
  have hxK := hKz x hx
  have hyK := hKz y hy
  set a : ℤ := -(K : ℤ) with ha
  set N : ℕ := 2 * K + 1 with hN
  have hN1 : 1 ≤ N := by omega
  set s := rowStrip N hβ0 0 with hs
  set f : (Fin N → Bool) → ℝ := fun η => spin (η ⟨(x.1 + K).toNat, by omega⟩) with hf
  set g : (Fin N → Bool) → ℝ := fun η => spin (η ⟨(y.1 + K).toNat, by omega⟩) with hg
  have hfx : ∀ σ : Config, f (rowPiece a N x.2 σ) = coord x σ := fun σ => by
    simp only [hf, rowPiece, coord]
    congr 2
    exact Prod.ext (by dsimp only; omega) rfl
  have hgy : ∀ σ : Config, g (rowPiece a N (x.2 + (n : ℤ)) σ) = coord y σ := fun σ => by
    simp only [hg, rowPiece, coord]
    congr 2
    exact Prod.ext (by dsimp only; omega) hxy.symm
  have h12 := tendsto_boxMean_rect hβ0 0 a x.2 hN1 f g hn
  have h1 := tendsto_boxMean_rect hβ0 0 a x.2 hN1 f (fun _ => 1) hn
  have h2 := tendsto_boxMean_rect hβ0 0 a x.2 hN1 (fun _ => 1) g hn
  simp only [hfx, hgy, mul_one, one_mul] at h12 h1 h2
  rw [← hs] at h12 h1 h2
  have hP1 : ∀ η, ((s.P ^ n) *ᵥ fun _ => 1) η = 1 := by
    intro η
    have h3 : (s.P ^ n) *ᵥ (1 : (Fin N → Bool) → ℝ) = 1 := by
      have := (Matrix.mem_rowStochastic.1 (Submonoid.pow_mem _ s.P_mem_rowStochastic n)).2
      exact this
    exact congrFun h3 η
  have hlim := h12.sub (h1.mul h2)
  have hval : (∑ η, s.π η * f η * ((s.P ^ n) *ᵥ g) η) -
      (∑ η, s.π η * f η * ((s.P ^ n) *ᵥ fun _ => 1) η) * (∑ η, s.π η * ((s.P ^ n) *ᵥ g) η) = s.rowCov f g n := by
    simp only [hP1, mul_one]
    rw [Strip.rowCov, s.mean_pow_mulVec]
  rw [hval] at hlim
  have hbound : s.rowCov f g n ≤ Real.exp (-(4 * (β - betaStar β))) ^ n := by
    have hsq : ∀ b : Bool, spin b * spin b = 1 := fun b => by cases b <;> norm_num [spin]
    have hef := norm_embed_le_one s (f := f) fun η => hsq _
    have heg := norm_embed_le_one s (f := g) fun η => hsq _
    refine (le_abs_self _).trans ((s.rowCov_mixed f g n).trans ?_)
    have h3 : ‖s.embed f‖ * ‖s.embed g‖ ≤ 1 := mul_le_one₀ hef (norm_nonneg _) heg
    have h4 : ‖s.centered‖ ^ n ≤ Real.exp (-(4 * (β - betaStar β))) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_centered_rowStrip_le hN1 hβ) n
    calc ‖s.embed f‖ * ‖s.embed g‖ * ‖s.centered‖ ^ n ≤ 1 * ‖s.centered‖ ^ n := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h4
  refine (ge_of_tendsto hlim ?_).trans hbound
  filter_upwards [eventually_ge_atTop (2 * K)] with M hM
  refine plus_cov_mono (fun _ _ _ => spinCov_antitone) (ferro_nnCoupling hβ0) (fun _ => le_rfl) (fun z hz => ?_) hx hy
  have := hKz z hz
  rw [mem_rect]
  push_cast
  omega

variable {u : ℝ} {R : ℕ}

/-- The covariance of two spins at the time distance `n` in the infinite volume. -/
theorem cov_law_le (hu : 0 ≤ u) (hR : 1 ≤ R) (x y : Site) {n : ℕ} (hn : 1 ≤ n) (hxy : y.2 = x.2 + n) :
    ∫ σ, coord x σ * coord y σ ∂(law u R) - (∫ σ, coord x σ ∂(law u R)) * ∫ σ, coord y σ ∂(law u R) ≤
      Real.exp (-(4 * (betaR R - betaStar (betaR R)))) ^ n := by
  have hβ : betaC < betaR R := by
    unfold betaR; have : (0 : ℝ) < 1 / R := by positivity
    linarith
  obtain ⟨μ, hμ, he⟩ := exists_law hu R
  have hJ := ferro_nnCoupling (betaR_nonneg R)
  rw [he, ← hμ.state_eq_integral (coord_local x), ← hμ.state_eq_integral (coord_local y),
    ← hμ.state_eq_integral ((coord_local x).prod (coord_local y))]
  refine (ghs_cov_antitone (h := fun _ => 0) hJ (fun _ => le_rfl) (fun _ => field_nonneg hu R) .plus x y).trans ?_
  refine le_of_tendsto ((hJ.localConvergence (fun _ => le_rfl) .plus).cov_limit (coord_local x) (coord_local y)) ?_
  filter_upwards [eventually_ge_atTop ({x, y} : Finset Site)] with Λ hΛ
  exact cov_box_le hβ (hΛ (by simp)) (hΛ (by simp)) hn hxy

/-! ### Sums of spins dominate -/

section Dominate
variable {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)}

omit [DecidableEq S] in
theorem dependsOn_sum_coord (A : Finset S) : DependsOn (fun σ : S → Bool => ∑ x ∈ A, coord x σ) (A : Set S) := fun σ τ h =>
  Finset.sum_congr rfl fun x hx => congrArg spin (h x hx)

theorem monotone_sum_coord_add {A : Finset S} {F : (S → Bool) → ℝ} (hF : DependsOn F (A : Set S)) (h1 : ∀ σ, |F σ| ≤ 1) :
    Monotone fun σ => ∑ x ∈ A, coord x σ + F σ := by
  intro σ τ hστ
  dsimp only
  by_cases heq : ∀ x ∈ A, σ x = τ x
  · rw [hF heq]
    exact le_of_eq (congrArg (· + F τ) (dependsOn_sum_coord A heq))
  · push Not at heq
    obtain ⟨x, hx, hne⟩ := heq
    have hx2 : coord x σ + 2 ≤ coord x τ := by
      have h2 : σ x = false := by
        by_contra hc
        have h4 : σ x = true := by simpa using hc
        have hle := hστ x
        rw [h4] at hle
        exact hne (h4.trans (Bool.eq_true_of_true_le hle).symm)
      have h3 : τ x = true := by
        by_contra hc
        exact hne (h2.trans (by simpa using hc : τ x = false).symm)
      simp only [coord, h2, h3, spin]
      norm_num
    have hsum : ∑ z ∈ A, coord z σ + 2 ≤ ∑ z ∈ A, coord z τ := by
      rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase A (fun z => coord z τ) hx]
      have := Finset.sum_le_sum fun z (_ : z ∈ A.erase x) => coord_mono z hστ
      linarith
    have h4 := abs_le.1 (h1 σ)
    have h5 := abs_le.1 (h1 τ)
    linarith

/-- The covariance of two functions of finitely many spins, through the covariances of the spins. -/
theorem abs_cov_le_of_spins (h : FKGLaw μ) {A B : Finset S} {F G : (S → Bool) → ℝ} (hF : DependsOn F (A : Set S))
    (hG : DependsOn G (B : Set S)) (hF1 : ∀ σ, |F σ| ≤ 1) (hG1 : ∀ σ, |G σ| ≤ 1) {δ : ℝ}
    (hδ : ∀ x ∈ A, ∀ y ∈ B, ∫ σ, coord x σ * coord y σ ∂μ - (∫ σ, coord x σ ∂μ) * ∫ σ, coord y σ ∂μ ≤ δ) :
    |∫ σ, F σ * G σ ∂μ - (∫ σ, F σ ∂μ) * ∫ σ, G σ ∂μ| ≤ A.card * B.card * δ := by
  have := h.prob
  set X : (S → Bool) → ℝ := fun σ => ∑ x ∈ A, coord x σ with hX
  set Y : (S → Bool) → ℝ := fun σ => ∑ x ∈ B, coord x σ with hY
  have dX : DependsOn X (A : Set S) := dependsOn_sum_coord A
  have dY : DependsOn Y (B : Set S) := dependsOn_sum_coord B
  have hneg : ∀ {C : Finset S} {H : (S → Bool) → ℝ}, DependsOn H (C : Set S) → DependsOn (fun σ => -H σ) (C : Set S) :=
    fun hH σ τ hs => congrArg Neg.neg (hH hs)
  have hadd : ∀ {C : Finset S} {H K : (S → Bool) → ℝ}, DependsOn H (C : Set S) → DependsOn K (C : Set S) →
      DependsOn (fun σ => H σ + K σ) (C : Set S) := fun hH hK σ τ hs => congrArg₂ (· + ·) (hH hs) (hK hs)
  have hint : ∀ {C : Finset S} {H : (S → Bool) → ℝ}, DependsOn H (C : Set S) → Integrable H μ := fun hH => integrable_of_dependsOn μ hH
  have hmul : ∀ {H K : (S → Bool) → ℝ}, DependsOn H (A : Set S) → DependsOn K (B : Set S) → Integrable (fun σ => H σ * K σ) μ := by
    intro H K hH hK
    refine integrable_of_dependsOn μ (A := A ∪ B) fun σ τ hs => congrArg₂ (· * ·) (hH fun x hx => hs x ?_) (hK fun x hx => hs x ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hx))
  -- association for the four increasing functions
  have hassoc : ∀ {H K : (S → Bool) → ℝ}, DependsOn H (A : Set S) → DependsOn K (B : Set S) → (∀ σ, |H σ| ≤ 1) → (∀ σ, |K σ| ≤ 1) →
      ((∫ σ, X σ ∂μ) + ∫ σ, H σ ∂μ) * ((∫ σ, Y σ ∂μ) + ∫ σ, K σ ∂μ) ≤
        (∫ σ, X σ * Y σ ∂μ) + (∫ σ, X σ * K σ ∂μ) + (∫ σ, H σ * Y σ ∂μ) + ∫ σ, H σ * K σ ∂μ := by
    intro H K hH hK h1 h2
    have h3 := h.association (monotone_sum_coord_add hH h1) (monotone_sum_coord_add hK h2) (hadd dX hH) (hadd dY hK) ∅ fun _ => true
    have hempty : ∀ L : (S → Bool) → ℝ, cex μ ∅ (fun _ => true) L = ∫ σ, L σ ∂μ := by
      intro L
      have hc : cyl (∅ : Finset S) (fun _ : S => true) = Set.univ := Set.eq_univ_of_forall fun σ x hx => absurd hx (Finset.notMem_empty x)
      rw [cex, pr, hc, Measure.restrict_univ, probReal_univ, div_one]
    rw [hempty, hempty, hempty, integral_add (hint dX) (hint hH), integral_add (hint dY) (hint hK)] at h3
    have i1 : Integrable (fun σ => X σ * Y σ + X σ * K σ) μ := (hmul dX dY).add (hmul dX hK)
    have i2 : Integrable (fun σ => X σ * Y σ + X σ * K σ + H σ * Y σ) μ := i1.add (hmul hH dY)
    rw [← integral_add (hmul dX dY) (hmul dX hK), ← integral_add i1 (hmul hH dY), ← integral_add i2 (hmul hH hK)]
    refine h3.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun σ => ?_)))
    dsimp only
    ring
  have hn1 : ∀ {H : (S → Bool) → ℝ}, (∀ σ, |H σ| ≤ 1) → ∀ σ, |-H σ| ≤ 1 := fun hH σ => by rw [abs_neg]; exact hH σ
  have a1 := hassoc hF hG hF1 hG1
  have a2 := hassoc (hneg hF) (hneg hG) (hn1 hF1) (hn1 hG1)
  have a3 := hassoc hF (hneg hG) hF1 (hn1 hG1)
  have a4 := hassoc (hneg hF) hG (hn1 hF1) hG1
  simp only [neg_mul, mul_neg, neg_neg, integral_neg] at a1 a2 a3 a4
  -- the covariance of the two sums
  have hsum : (∫ σ, X σ * Y σ ∂μ) - (∫ σ, X σ ∂μ) * ∫ σ, Y σ ∂μ ≤ A.card * B.card * δ := by
    have dc : ∀ {C : Finset S}, ∀ x ∈ C, DependsOn (coord x) (C : Set S) := fun x hx σ τ hs => congrArg spin (hs x hx)
    have e1 : ∫ σ, X σ * Y σ ∂μ = ∑ x ∈ A, ∑ y ∈ B, ∫ σ, coord x σ * coord y σ ∂μ := by
      have : ∀ σ, X σ * Y σ = ∑ x ∈ A, ∑ y ∈ B, coord x σ * coord y σ := fun σ => Finset.sum_mul_sum _ _ _ _
      rw [integral_congr_ae (Eventually.of_forall this), integral_finsetSum _ fun x hx => integrable_finsetSum _ fun y hy => hmul (dc x hx) (dc y hy)]
      exact Finset.sum_congr rfl fun x hx => integral_finsetSum _ fun y hy => hmul (dc x hx) (dc y hy)
    have e2 : ∫ σ, X σ ∂μ = ∑ x ∈ A, ∫ σ, coord x σ ∂μ := integral_finsetSum _ fun x hx => hint (dc x hx)
    have e3 : ∫ σ, Y σ ∂μ = ∑ y ∈ B, ∫ σ, coord y σ ∂μ := integral_finsetSum _ fun y hy => hint (dc y hy)
    rw [e1, e2, e3, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ x ∈ A, (∑ y ∈ B, ∫ σ, coord x σ * coord y σ ∂μ - ∑ y ∈ B, (∫ σ, coord x σ ∂μ) * ∫ σ, coord y σ ∂μ)
        ≤ ∑ x ∈ A, ∑ y ∈ B, δ := Finset.sum_le_sum fun x hx => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun y hy => hδ x hx y hy
      _ = A.card * B.card * δ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  rw [abs_le]
  constructor <;> nlinarith

end Dominate

end IsingParticleCounting
