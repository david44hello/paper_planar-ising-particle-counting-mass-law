-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Defs.PinEvents
public import IsingParticleCounting.Proofs.FKGCrossRatio
public import IsingParticleCounting.Proofs.SeparatorPins
public import IsingParticleCounting.Proofs.KernelPair

@[expose] public section

/-!
# The tail of the kernel of the row semigroup

The conditional law of the spins on an interval at the time `n / R`, given the row at time zero, depends on the spins at distance more than
`s` from the interval only up to an exponentially small error in the Hilbert--Schmidt norm.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-! ### Conditional probabilities and conditional expectations -/

/-- If the cross ratio of `U` and `V` is close to one, the spins on `V` do not change the conditional probabilities on `U` much. -/
theorem abs_cpr_sub_le {S : Type*} [DecidableEq S] {μ : Measure (S → Bool)} (h : FKGLaw μ) (N : Finset S) (σ : S → Bool) {U V : Finset S}
    (hUV : Disjoint U V) (ξ : S → Bool) :
    |cpr μ (N ∪ V) σ U ξ - cpr μ N σ U ξ| ≤ (Real.exp (Gam μ N σ U V) - 1) * cpr μ N σ U ξ := by
  have h1 := h.density_bounds N σ hUV ξ σ
  rw [h.cpr_pair N σ hUV ξ σ, Finset.piecewise_same] at h1
  have h2 := h.cpr_pos N σ V σ
  have h3 := h.cpr_pos N σ U ξ
  have h4 := h.Gam_nonneg N σ U V
  set q := cpr μ (N ∪ V) σ U ξ
  set q₀ := cpr μ N σ U ξ
  set r := cpr μ N σ V σ
  set Γ := Gam μ N σ U V
  have h5 : Real.exp (-Γ) * q₀ ≤ q := le_of_mul_le_mul_right (by linarith [h1.1]) h2
  have h6 : q ≤ Real.exp Γ * q₀ := le_of_mul_le_mul_right (by linarith [h1.2]) h2
  have h7 : 2 ≤ Real.exp Γ + Real.exp (-Γ) := by linarith [Real.add_one_le_exp Γ, Real.add_one_le_exp (-Γ)]
  rw [abs_le]
  constructor <;> nlinarith

theorem cellOne_congr (hu : 0 ≤ u) (R : ℕ) {I : Finset ℤ} {ξ η : ℤ → Bool} (h : ∀ x ∈ I, ξ x = η x) : cellOne u R I ξ = cellOne u R I η := by
  refine Lp.ext ?_
  filter_upwards [coeFn_cellOne hu R I ξ, coeFn_cellOne hu R I η] with x h1 h2
  rw [h1, h2, cyl_congr h]

/-- The conditional expectation given the spins on a finite set as a function. -/
theorem coeFn_rowExp (hu : 0 ≤ u) (R : ℕ) (W : Finset ℤ) (f : RowSpace u R) :
    ∀ᵐ x ∂(rowLaw u R), rowExp u R W f x = ⟪cellOne u R W x, f⟫_ℂ / (cellPr u R W x : ℂ) := by
  classical
  rw [rowExp_eq_sum_cellOne hu]
  filter_upwards [coeFn_sum_smul Finset.univ (fun η : W → Bool => ⟪cellOne u R W (extendOff W η), f⟫_ℂ / (cellPr u R W (extendOff W η) : ℂ))
    (fun η => cellOne u R W (extendOff W η)), eventually_all.2 fun η : W → Bool => coeFn_cellOne hu R W (extendOff W η)] with x h1 h2
  rw [h1, Finset.sum_eq_single fun i : W => x i]
  · have h3 : ∀ i ∈ W, extendOff W (fun i : W => x i) i = x i := fun i hi => extendOff_apply W (fun i : W => x i) ⟨i, hi⟩
    rw [h2, Set.indicator_of_mem (mem_cyl_extendOff.2 rfl), mul_one, cellOne_congr hu R h3, cellPr_congr h3]
  · intro η _ hη
    rw [h2, Set.indicator_of_notMem fun h => hη (mem_cyl_extendOff.1 h).symm, mul_zero]
  · simp

theorem cyl_rowSites (n : ℤ) (W : Finset ℤ) (σ : Config) : cyl (rowSites n W) σ = rowAt n ⁻¹' cyl W (rowAt n σ) := by
  rw [rowAt_preimage_cyl]
  exact cyl_congr fun x hx => by
    have := (mem_rowSites.1 hx).2
    rw [allRows, rowAt, ← this]

theorem disjoint_rowSites {m n : ℤ} (h : m ≠ n) (I J : Finset ℤ) : Disjoint (rowSites m I) (rowSites n J) :=
  Finset.disjoint_left.2 fun _ h1 h2 => h ((mem_rowSites.1 h1).2.symm.trans (mem_rowSites.1 h2).2)

/-- The function `E_W e^{-tH} 1_ξ` is the conditional probability of `ξ` given the spins on `W`. -/
theorem inner_cellOne_transfer (hu : 0 ≤ u) (R : ℕ) {n : ℕ} (hn : n ≠ 0) (W I : Finset ℤ) (ξ : ℤ → Bool) (σ : Config) :
    ⟪cellOne u R W (rowAt 0 σ), transfer u R n (cellOne u R I ξ)⟫_ℂ / (cellPr u R W (rowAt 0 σ) : ℂ) =
      ((cpr (law u R) (rowSites 0 W) σ (rowSites n I) (allRows ξ) : ℝ) : ℂ) := by
  have hd : rowSites n I \ rowSites 0 W = rowSites n I :=
    Finset.sdiff_eq_self_of_disjoint (disjoint_rowSites (by exact_mod_cast hn) I W)
  rw [inner_transfer, inner_readRow_cellOne_cellOne hu, cpr, pr, pr, cyl_union, hd, cyl_rowSites, ← rowAt_preimage_cyl, ← cellPr_eq hu]
  push_cast
  rfl

theorem cpr_le_of_pairBound (hu : 0 ≤ u) (R : ℕ) {n : ℕ} (hn : n ≠ 0) (W I : Finset ℤ) (hP : PairBound u R n I) (ξ : ℤ → Bool) (σ : Config) :
    cpr (law u R) (rowSites 0 W) σ (rowSites n I) (allRows ξ) ≤ 2 * cellPr u R I ξ := by
  have hd : rowSites n I \ rowSites 0 W = rowSites n I :=
    Finset.sdiff_eq_self_of_disjoint (disjoint_rowSites (by exact_mod_cast hn) I W)
  rw [cpr, div_le_iff₀ ((law_fkg hu R).pos _ _), pr, pr, cyl_union, hd, cyl_rowSites, ← rowAt_preimage_cyl, ← cellPr_eq hu]
  exact hP ξ _ (measurableSet_cyl _ _)

theorem norm_sq_eq_integral_law (hu : 0 ≤ u) (R : ℕ) (n : ℤ) (f : RowSpace u R) : ‖f‖ ^ 2 = ∫ σ, ‖f (rowAt n σ)‖ ^ 2 ∂(law u R) := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪readRow u R n f, readRow u R n f⟫_ℂ := by
    rw [inner_readRow hu, inner_self_eq_norm_sq_to_K]; simp
  refine Complex.ofReal_injective (h1.trans ?_)
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_readRow hu R n f] with σ hσ
  rw [hσ, inner_self_eq_norm_sq_to_K]
  simp

theorem inner_rowExp_sub (I : Set ℤ) (f : RowSpace u R) : ⟪rowExp u R I f, f - rowExp u R I f⟫_ℂ = 0 := inner_sub_rowExp I f (rowExp_apply_mem I f)

theorem norm_sub_rowExp_le (I : Set ℤ) (f : RowSpace u R) : ‖f - rowExp u R I f‖ ≤ ‖f‖ := by
  have h1 := norm_add_sq (𝕜 := ℂ) (rowExp u R I f) (f - rowExp u R I f)
  rw [inner_rowExp_sub, add_sub_cancel] at h1
  simp at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  nlinarith [sq_nonneg ‖rowExp u R I f‖]

/-- A larger conditioning set reduces the error. -/
theorem norm_sub_rowExp_anti {I I' : Set ℤ} (h : I ⊆ I') (f : RowSpace u R) : ‖f - rowExp u R I' f‖ ≤ ‖f - rowExp u R I f‖ := by
  have h1 := norm_sub_rowExp_le I' (f - rowExp u R I f)
  rwa [map_sub, rowExp_rowExp_of_subset h, sub_sub_sub_cancel_right] at h1

/-! ### The estimate for finite sets -/

theorem integral_pinEvent {B : Set Config} {N : Finset Site} {C₂ c₂ δ D : ℝ} (hu : 0 ≤ u) (R : ℕ)
    (h : ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → FarApart R (3 * δ * D) (A₀ : Set Site) N →
        ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex (law u R) A₂ σ w ^ 2 ∂(law u R) ≤ C₂ * Real.exp (-c₂ * D) * ∫ σ, w σ ^ 2 ∂(law u R)) :
    ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ ∂(law u R) ≤ C₂ * Real.exp (-c₂ * D) := by
  have := isProbabilityMeasure_law hu R
  have h1 := h ∅ ∅ (fun _ => 1) (fun _ _ _ => rfl) fun x hx => by simp at hx
  simp only [(law_fkg hu R).cex_const, one_pow, mul_one, integral_const, probReal_univ, smul_eq_mul] at h1
  exact h1

/-- The Hilbert--Schmidt norm of `(E_W - E_{N₀}) e^{-tH} E_I`, if the set of the spins on `N₀` for which the rest of `W` matters is rare. -/
theorem sum_norm_rowExp_sub_le (hu : 0 ≤ u) (R : ℕ) {n : ℕ} (hn : n ≠ 0) {W N₀ I : Finset ℤ} (hW : N₀ ⊆ W) (hP : PairBound u R n I)
    {B : Set Config} (hB : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (rowSites 0 N₀ : Set Site)) {γ : ℝ} (hγ1 : γ ≤ 1)
    (hG : ∀ σ : Config, σ ∉ B → Gam (law u R) (rowSites 0 N₀) σ (rowSites n I) (rowSites 0 (W \ N₀)) ≤ γ)
    (hBγ : ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ ∂(law u R) ≤ γ) :
    ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ * ‖rowExp u R W (transfer u R n (cellOne u R I (extendOff I η))) -
      rowExp u R N₀ (transfer u R n (cellOne u R I (extendOff I η)))‖ ^ 2 ≤ 20 * γ := by
  classical
  have hfkg := law_fkg hu R
  have := hfkg.prob
  have hγ0 : 0 ≤ γ := (integral_nonneg fun σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ).trans hBγ
  set U := rowSites n I
  set N := rowSites 0 N₀
  set V := rowSites 0 (W \ N₀)
  have hNV : N ∪ V = rowSites 0 W := by
    ext x
    simp only [N, V, Finset.mem_union, mem_rowSites, Finset.mem_sdiff]
    have := @hW x.1
    tauto
  have hUV : Disjoint U V := disjoint_rowSites (by exact_mod_cast hn) I _
  let Δ : (ℤ → Bool) → Config → ℝ := fun ξ σ => cpr (law u R) (rowSites 0 W) σ U (allRows ξ) - cpr (law u R) N σ U (allRows ξ)
  have hΔd : ∀ ξ, DependsOn (Δ ξ) (rowSites 0 W : Set Site) := fun ξ =>
    dependsOn_op₂ (· - ·) (dependsOn_cpr_left _ _ _ _)
      (dependsOn_mono (hNV ▸ Finset.subset_union_left) (dependsOn_cpr_left _ _ _ _))
  have hnorm : ∀ ξ, ‖rowExp u R W (transfer u R n (cellOne u R I ξ)) - rowExp u R N₀ (transfer u R n (cellOne u R I ξ))‖ ^ 2 =
      ∫ σ, Δ ξ σ ^ 2 ∂(law u R) := fun ξ => by
    rw [norm_sq_eq_integral_law hu R 0]
    refine integral_congr_ae ?_
    filter_upwards [(measurePreserving_rowAt hu R 0).quasiMeasurePreserving.ae (coeFn_rowExp hu R W (transfer u R n (cellOne u R I ξ))),
      (measurePreserving_rowAt hu R 0).quasiMeasurePreserving.ae (coeFn_rowExp hu R N₀ (transfer u R n (cellOne u R I ξ))),
      (measurePreserving_rowAt hu R 0).quasiMeasurePreserving.ae (Lp.coeFn_sub (rowExp u R W (transfer u R n (cellOne u R I ξ)))
        (rowExp u R N₀ (transfer u R n (cellOne u R I ξ))))] with σ h1 h2 h3
    rw [h3, Pi.sub_apply, h1, h2, inner_cellOne_transfer hu R hn, inner_cellOne_transfer hu R hn, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hint : ∀ ξ, Integrable (fun σ => Δ ξ σ ^ 2) (law u R) := fun ξ => integrable_of_dependsOn _ (dependsOn_op (· ^ 2) (hΔd ξ))
  have hBint : Integrable (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (law u R) := integrable_of_dependsOn _ hB
  have hpt : ∀ σ, ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ * Δ (extendOff I η) σ ^ 2 ≤
      16 * γ + 4 * B.indicator (fun _ => (1 : ℝ)) σ := by
    intro σ
    have hterm : ∀ ξ, ∀ a : ℝ, 0 ≤ a → |Δ ξ σ| ≤ a * (2 * cellPr u R I ξ) → (cellPr u R I ξ)⁻¹ * Δ ξ σ ^ 2 ≤ 4 * a ^ 2 * cellPr u R I ξ := by
      intro ξ a ha hle
      have hp := cellPr_pos hu R I ξ
      have h1 : Δ ξ σ ^ 2 ≤ (a * (2 * cellPr u R I ξ)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [inv_mul_le_iff₀ hp]
      nlinarith
    have hsum : ∀ a : ℝ, 0 ≤ a → (∀ ξ, |Δ ξ σ| ≤ a * (2 * cellPr u R I ξ)) →
        ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ * Δ (extendOff I η) σ ^ 2 ≤ 4 * a ^ 2 := by
      intro a ha hle
      refine (Finset.sum_le_sum fun η _ => hterm _ a ha (hle _)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, sum_cellPr hu, mul_one]
    by_cases hσ : σ ∈ B
    · rw [Set.indicator_of_mem hσ]
      refine (hsum 1 zero_le_one fun ξ => ?_).trans (by linarith)
      have h1 := cpr_le_of_pairBound hu R hn W I hP ξ σ
      have h2 := cpr_le_of_pairBound hu R hn N₀ I hP ξ σ
      have h3 := hfkg.cpr_pos (rowSites 0 W) σ U (allRows ξ)
      have h4 := hfkg.cpr_pos N σ U (allRows ξ)
      rw [abs_le]
      constructor <;> simp only [Δ] <;> linarith
    · rw [Set.indicator_of_notMem hσ]
      have h0 := hfkg.Gam_nonneg N σ U V
      have h1 : Real.exp (Gam (law u R) N σ U V) - 1 ≤ 2 * γ := by
        have h2 := Real.abs_exp_sub_one_le (x := γ) (by rwa [abs_of_nonneg hγ0])
        rw [abs_of_nonneg hγ0] at h2
        linarith [Real.exp_le_exp.2 (hG σ hσ), le_abs_self (Real.exp γ - 1)]
      refine (hsum (2 * γ) (by linarith) fun ξ => ?_).trans (by nlinarith)
      have h3 := abs_cpr_sub_le hfkg N σ hUV (allRows ξ)
      rw [hNV] at h3
      refine h3.trans ?_
      have h4 := hfkg.cpr_pos N σ U (allRows ξ)
      exact mul_le_mul h1 (cpr_le_of_pairBound hu R hn N₀ I hP ξ σ) h4.le (by linarith)
  calc _ = ∫ σ, ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ * Δ (extendOff I η) σ ^ 2 ∂(law u R) := by
        rw [integral_finsetSum _ fun η _ => (hint _).const_mul _]
        exact Finset.sum_congr rfl fun η _ => by rw [hnorm, integral_const_mul]
    _ ≤ ∫ σ, (16 * γ + 4 * B.indicator (fun _ => (1 : ℝ)) σ) ∂(law u R) :=
        integral_mono (integrable_finsetSum _ fun η _ => (hint _).const_mul _) ((integrable_const _).add (hBint.const_mul 4)) hpt
    _ ≤ _ := by
        rw [integral_add (integrable_const _) (hBint.const_mul 4), integral_const, probReal_univ, one_smul, integral_const_mul]
        linarith

/-- **Part (ii), the tail.** -/
theorem tailBound_of_pins {C₁ c₁ C₂ c₂ δ C c : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hR : 0 < R) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hc₂ : 0 < c₂) (hC : 3 * C₁ ≤ C) (hC' : C₁ ≤ c₁ * C) (hC3 : 3 * C₂ ≤ C) (hC4 : C₂ ≤ c₂ * C) (hC5 : 20 + C₂ ≤ C) (hc : 2 * c ≤ c₂)
    (hr : RatioMixing C₁ c₁ u R) (hP : PinEvents C₂ c₂ δ u R (law u R)) : TailBound C c u R := by
  classical
  intro i j n s I' hij hn hs hI'
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hL := length_nonneg hij R
  have hCs := (le_mul_aU hu hu1 (show 0 ≤ C by linarith) hL).trans hs
  have hCn := (le_mul_aU hu hu1 (show 0 ≤ C by linarith) hL).trans hn
  have hs0 : 0 < s := by linarith
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hCn
    linarith
  set I := Finset.Ico i j with hI
  have hpair : PairBound u R n I := pairBound_of_ratio hu hu1 hR hC₁ hc₁ hC hC' hr hij hn
  -- the closed neighbourhood of the interval
  have hfin : {x : ℤ | ∃ y ∈ I, ((|x - y| : ℤ) : ℝ) ≤ s * R}.Finite := by
    refine (Set.finite_Icc (i - ⌈s * R⌉) (j + ⌈s * R⌉)).subset ?_
    rintro x ⟨y, hy, hxy⟩
    have h1 : |x - y| ≤ ⌈s * R⌉ := by exact_mod_cast hxy.trans (Int.le_ceil _)
    have h2 := Finset.mem_Ico.1 hy
    have h3 := abs_le.1 h1
    exact ⟨by linarith [h3.1, h2.1], by linarith [h3.2, h2.2]⟩
  set N₀ := hfin.toFinset with hN₀
  have hN₀m : ∀ x, x ∈ N₀ ↔ ∃ y ∈ I, ((|x - y| : ℤ) : ℝ) ≤ s * R := fun x => by rw [hN₀, Set.Finite.mem_toFinset]; rfl
  obtain ⟨B, hB1, hB2, hB3⟩ := hP (coverNum ((j - i : ℤ) / R)) (rowSites n I) (rowSites 0 N₀) 0 0 s (coveredBy_rowSites hR i j n)
    (fun x hx => Or.inl (mem_rowSites.1 hx).2) (by
      have h2 := aU_le_three_mul hu hL (Nat.cast_nonneg _) ((coverNum_le hL).trans (by linarith))
      have h3 := one_le_aU hu hu1 hL
      nlinarith)
  have hB4 := integral_pinEvent hu.le R hB3
  set γ := C₂ * Real.exp (-c₂ * s) with hγ
  have hγ1 : γ ≤ 1 := mul_exp_neg_le_one hc₂ hC4 hCs
  have hγ0 : 0 < γ := mul_pos hC₂ (Real.exp_pos _)
  -- finite sets
  have hfinite : ∀ W : Finset ℤ, N₀ ⊆ W → ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ *
      ‖rowExp u R W (transfer u R n (cellOne u R I (extendOff I η))) - rowExp u R N₀ (transfer u R n (cellOne u R I (extendOff I η)))‖ ^ 2 ≤
        20 * γ := fun W hW => by
    refine sum_norm_rowExp_sub_le hu.le R hn0 hW hpair hB1 hγ1 (fun σ hσ => hB2 _ ?_ σ hσ) hB4
    intro x hx y hy
    have h1 := (mem_rowSites.1 (Finset.mem_coe.1 hx)).1
    have h2 := (Finset.mem_sdiff.1 (mem_rowSites.1 (Finset.mem_coe.1 hy)).1).2
    rw [hN₀m] at h2
    push Not at h2
    have h3 := h2 x.1 h1
    refine le_trans ?_ (siteDist_ge_space R x y)
    rw [le_div_iff₀ hR', abs_sub_comm]
    exact h3.le
  -- the limit
  have hlim : ∑ η : I → Bool, (cellPr u R I (extendOff I η))⁻¹ *
      ‖transfer u R n (cellOne u R I (extendOff I η)) - rowExp u R N₀ (transfer u R n (cellOne u R I (extendOff I η)))‖ ^ 2 ≤ 20 * γ := by
    refine le_of_tendsto (tendsto_finsetSum _ fun η _ => ?_) ((eventually_ge_atTop N₀).mono hfinite)
    exact (((tendsto_rowExp hu.le R _).sub_const _).norm.pow 2).const_mul _
  have hsub : (N₀ : Set ℤ) ⊆ I' := fun x hx => hI' x ((hN₀m x).1 hx)
  rw [hsSq_eq_cellOne hu.le]
  refine (Finset.sum_le_sum fun η _ => ?_).trans (hlim.trans ?_)
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (inv_nonneg.2 (cellPr_pos hu.le R _ _).le)
    exact norm_sub_rowExp_anti hsub _
  · have h1 : (C * Real.exp (-c * s)) ^ 2 = C ^ 2 * Real.exp (-(2 * c) * s) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      congr 2
      push_cast
      ring
    have h2 : Real.exp (-c₂ * s) ≤ Real.exp (-(2 * c) * s) := Real.exp_le_exp.2 (by nlinarith)
    have h3 : 20 * C₂ ≤ C ^ 2 := by nlinarith
    rw [h1, hγ, ← mul_assoc]
    exact mul_le_mul h3 h2 (Real.exp_pos _).le (sq_nonneg C)

end IsingParticleCounting
