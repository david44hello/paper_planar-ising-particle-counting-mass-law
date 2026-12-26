-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.PinEvents
public import IsingParticleCounting.Proofs.FKGCrossRatio
public import IsingParticleCounting.Proofs.PinsDefect
public import IsingParticleCounting.Proofs.LocalShift

@[expose] public section

/-!
# Local vectors depend on a bounded part of the row

For most values of the pins on a part `N` of the row the spins on `U` are nearly independent of all far spins (`PinEvents`). So the
conditional mean of a function of the spins on `U` given the row depends nearly on the spins on `N` only. The exceptional pins have a small
probability, and the functions have bounded fourth moments.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-- The logarithm of the ratio of a joint conditional probability and of the product is at most `ε`, for all assignments. -/
def RatioNear (μ : Measure Config) (N U V : Finset Site) (n : Config) (ε : ℝ) : Prop :=
  ∀ ξ : Config, |Real.log (cpr μ N n (U ∪ V) ξ / (cpr μ N n U ξ * cpr μ N n V ξ))| ≤ ε

theorem abs_sub_one_le_of_abs_log {x ε : ℝ} (hx : 0 < x) (h : |Real.log x| ≤ ε) : |x - 1| ≤ Real.exp ε - 1 := by
  rw [abs_le] at h
  have h1 : x ≤ Real.exp ε := (Real.log_le_iff_le_exp hx).1 h.2
  have h2 : Real.exp (-ε) ≤ x := (Real.le_log_iff_exp_le hx).1 h.1
  have h3 := Real.add_one_le_exp ε
  have h4 := Real.add_one_le_exp (-ε)
  rw [abs_le]
  have h5 : 2 ≤ Real.exp ε + Real.exp (-ε) := by
    have := Real.add_one_le_exp ε
    have h6 : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg (Real.exp ε - Real.exp (-ε)), Real.exp_pos ε, Real.exp_pos (-ε), sq_nonneg (Real.exp ε - 1)]
  constructor <;> linarith

/-- Further pins on `V` change the conditional mean of a function of the spins on `U` by a small relative amount. -/
theorem abs_cex_union_sub_le {μ : Measure Config} (h : FKGLaw μ) {N U V : Finset Site} (hUN : Disjoint U N) (hUV : Disjoint U V)
    (n : Config) {ε : ℝ} (hr : RatioNear μ N U V n ε) {φ : Config → ℝ} (hφ : DependsOn φ (U : Set Site)) :
    |cex μ (N ∪ V) n φ - cex μ N n φ| ≤ (Real.exp ε - 1) * cex μ N n fun σ => |φ σ| := by
  have hUNV : Disjoint U (N ∪ V) := Finset.disjoint_union_right.2 ⟨hUN, hUV⟩
  have hval : ∀ (M : Finset Site), Disjoint U M → ∀ ξ, φ (M.piecewise n ξ) = φ ξ := fun M hM ξ => hφ fun x hx => by
    simp [Finset.disjoint_left.1 hM hx]
  have hφ' : DependsOn (fun σ => |φ σ|) (U : Set Site) := dependsOn_op _ hφ
  rw [h.cex_eq_sum (N ∪ V) n U (dependsOn_mono Finset.subset_union_right hφ), h.cex_eq_sum N n U (dependsOn_mono Finset.subset_union_right hφ),
    h.cex_eq_sum N n U (dependsOn_mono Finset.subset_union_right hφ'), Finset.sdiff_eq_self_of_disjoint hUNV,
    Finset.sdiff_eq_self_of_disjoint hUN, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ξ _ => ?_)
  rw [hval _ hUNV, hval _ hUN, ← sub_mul, abs_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  set χ : Config := V.piecewise n ξ with hχ
  have e1 : cpr μ N n U χ = cpr μ N n U ξ := cpr_congr μ (fun _ _ => rfl) fun x hx _ => by
    simp [hχ, Finset.disjoint_left.1 hUV hx]
  have e2 : cpr μ N n (U ∪ V) χ = cpr μ N n V χ * cpr μ (N ∪ V) n U ξ := by
    rw [Finset.union_comm U V, h.cpr_union]
    congr 1
    refine cpr_congr μ (fun x hx => ?_) fun x hx _ => by simp [hχ, Finset.disjoint_left.1 hUV hx]
    by_cases hxN : x ∈ N
    · simp [hxN]
    · simp [hχ, hxN, (Finset.mem_union.1 hx).resolve_left hxN]
  have p1 := h.cpr_pos N n U ξ
  have p2 := h.cpr_pos N n V χ
  have p3 := h.cpr_pos (N ∪ V) n U ξ
  have h1 := hr χ
  rw [e1, e2, mul_comm (cpr μ N n U ξ), mul_div_mul_left _ _ p2.ne'] at h1
  have h2 := abs_sub_one_le_of_abs_log (div_pos p3 p1) h1
  calc |cpr μ (N ∪ V) n U ξ - cpr μ N n U ξ| = |cpr μ (N ∪ V) n U ξ / cpr μ N n U ξ - 1| * cpr μ N n U ξ := by
        rw [← abs_of_pos p1, ← abs_mul, abs_of_pos p1, sub_mul, div_mul_cancel₀ _ p1.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 p1.le

/-- A bound of the cross ratio of constant signs bounds the ratios for all assignments. -/
theorem ratioNear_of_Gam {μ : Measure Config} (h : FKGLaw μ) {N U V : Finset Site} (hUV : Disjoint U V) {n : Config} {ε : ℝ}
    (hG : Gam μ N n U V ≤ ε) : RatioNear μ N U V n ε := by
  intro ξ
  have h0 : 0 < cpr μ N n U ξ * cpr μ N n V ξ := mul_pos (h.cpr_pos N n U ξ) (h.cpr_pos N n V ξ)
  have h1 := h.density_bounds N n hUV ξ ξ
  rw [Finset.piecewise_same] at h1
  have h2 : 0 < cpr μ N n (U ∪ V) ξ / (cpr μ N n U ξ * cpr μ N n V ξ) := div_pos (h.cpr_pos N n _ ξ) h0
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le h2, le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hG)) h0.le).trans h1.1
  · rw [Real.log_le_iff_le_exp h2, div_le_iff₀ h0]
    exact h1.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hG) h0.le)

/-- The part of a real local function in the functions of the spins on `J`, compared with the part in the functions of the spins on
`N ⊆ J`. The event `B` contains the exceptional pins on `N`. -/
theorem norm_rowExp_sub_sq_le (hu : 0 ≤ u) (R : ℕ) {N J : Finset ℤ} (hNJ : N ⊆ J) {U : Finset Site} (hU : ∀ x ∈ U, 0 < x.2) {ε : ℝ}
    {B : Set Config} (hB : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (rowSites 0 N : Set Site))
    (hr : ∀ n : Config, n ∉ B → RatioNear (law u R) (rowSites 0 N) U (rowSites 0 (J \ N)) n ε) {φ : Config → ℝ}
    (hφ : DependsOn φ (U : Set Site)) :
    ‖rowExp u R J (latVec u R fun σ => (φ σ : ℂ)) - rowExp u R N (latVec u R fun σ => (φ σ : ℂ))‖ ^ 2 ≤
      (Real.exp ε - 1) ^ 2 * ∫ σ, φ σ ^ 2 ∂(law u R) + 4 * ∫ σ, φ σ ^ 2 * B.indicator (fun _ => (1 : ℝ)) σ ∂(law u R) := by
  classical
  have hfkg := law_fkg hu R
  have := hfkg.prob
  set w := latVec u R fun σ => (φ σ : ℂ) with hw
  have hdis : ∀ M : Finset ℤ, Disjoint U (rowSites 0 M) := fun M => Finset.disjoint_left.2 fun x hx hx' => by
    have h1 := hU x hx
    rw [mem_rowSites] at hx'
    omega
  have hJ : rowSites 0 J = rowSites 0 N ∪ rowSites 0 (J \ N) := by
    ext x
    simp only [Finset.mem_union, mem_rowSites, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : x.1 ∈ N
      exacts [Or.inl ⟨h3, h2⟩, Or.inr ⟨⟨h1, h3⟩, h2⟩]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      exacts [⟨hNJ h1, h2⟩, ⟨h1.1, h2⟩]
  have hNJ' : rowSites 0 N ⊆ rowSites 0 J := by rw [hJ]; exact Finset.subset_union_left
  set a : Config → ℝ := fun σ => cex (law u R) (rowSites 0 J) σ φ
  set b : Config → ℝ := fun σ => cex (law u R) (rowSites 0 N) σ φ
  have ha : DependsOn a (rowSites 0 J : Set Site) := dependsOn_cex _ _ _
  have hb : DependsOn b (rowSites 0 N : Set Site) := dependsOn_cex _ _ _
  have hb' : DependsOn b (rowSites 0 J : Set Site) := dependsOn_mono hNJ' hb
  have i1 : ∀ {f g : Config → ℝ}, DependsOn f (rowSites 0 J : Set Site) → DependsOn g (rowSites 0 J : Set Site) →
      Integrable (fun σ => f σ * g σ) (law u R) := fun hf hg => integrable_of_dependsOn _ (dependsOn_op₂ (· * ·) hf hg)
  have hsq : ∀ M : Finset ℤ, ‖rowExp u R M w‖ ^ 2 = ∫ σ, cex (law u R) (rowSites 0 M) σ φ * cex (law u R) (rowSites 0 M) σ φ ∂(law u R) := by
    intro M
    have h1 := inner_rowExp_latVec hu R M hφ hφ
    have h2 : ⟪rowExp u R M w, w⟫_ℂ = ((‖rowExp u R M w‖ ^ 2 : ℝ) : ℂ) := by
      have h3 := rowExp_rowExp_of_subset (le_refl (M : Set ℤ)) w
      have h4 : ⟪rowExp u R M w, w⟫_ℂ = ⟪rowExp u R M w, rowExp u R M w⟫_ℂ := by
        conv_lhs => rw [← h3, inner_rowExp_left]
      rw [h4, inner_self_eq_norm_sq_to_K]
      simp
    rw [h2] at h1
    exact Complex.ofReal_injective h1
  have hcross : ‖rowExp u R J w - rowExp u R N w‖ ^ 2 = ‖rowExp u R J w‖ ^ 2 - ‖rowExp u R N w‖ ^ 2 := by
    have h1 : ⟪rowExp u R N w, rowExp u R J w - rowExp u R N w⟫_ℂ = 0 := by
      have h2 : rowExp u R N w = rowExp u R J (rowExp u R N w) := (rowExp_rowExp_of_subset (by exact_mod_cast hNJ) w).symm
      have h3 : rowExp u R N (rowExp u R J w) = rowExp u R N w := rowExp_rowExp_of_subset' (by exact_mod_cast hNJ) w
      have h4 := inner_sub_rowExp (N : Set ℤ) (rowExp u R J w) (rowExp_apply_mem (N : Set ℤ) w)
      rwa [h3] at h4
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h1
    rw [add_sub_cancel] at h2
    nlinarith
  have hab : ∫ σ, a σ * b σ ∂(law u R) = ∫ σ, b σ * b σ ∂(law u R) := by
    have h1 := integral_cex_mul hfkg (rowSites 0 J) hφ hb'
    have h2 := integral_cex_mul hfkg (rowSites 0 N) hφ hb
    exact h1.trans h2.symm
  have hdiff : ‖rowExp u R J w - rowExp u R N w‖ ^ 2 = ∫ σ, (a σ - b σ) ^ 2 ∂(law u R) := by
    rw [hcross, hsq J, hsq N]
    have h1 : (fun σ => (a σ - b σ) ^ 2) = fun σ => a σ * a σ - 2 * (a σ * b σ) + b σ * b σ := by funext σ; ring
    have h2 := integral_add (μ := law u R) (f := fun σ => a σ * a σ - 2 * (a σ * b σ)) (g := fun σ => b σ * b σ)
      ((i1 ha ha).sub ((i1 ha hb').const_mul 2)) (i1 hb' hb')
    have h3 := integral_sub (μ := law u R) (f := fun σ => a σ * a σ) (g := fun σ => 2 * (a σ * b σ)) (i1 ha ha) ((i1 ha hb').const_mul 2)
    rw [h1, h2, h3, integral_const_mul, hab]
    ring
  set c : Config → ℝ := fun σ => cex (law u R) (rowSites 0 N) σ fun τ => |φ τ|
  have hc : DependsOn c (rowSites 0 N : Set Site) := dependsOn_cex _ _ _
  have hφ' : DependsOn (fun σ => |φ σ|) (U : Set Site) := dependsOn_op _ hφ
  have hφ2 : DependsOn (fun σ => φ σ ^ 2) (U : Set Site) := dependsOn_op (· ^ 2) hφ
  set a₂ : Config → ℝ := fun σ => cex (law u R) (rowSites 0 J) σ fun τ => φ τ ^ 2
  set b₂ : Config → ℝ := fun σ => cex (law u R) (rowSites 0 N) σ fun τ => φ τ ^ 2
  have ha₂ : DependsOn a₂ (rowSites 0 J : Set Site) := dependsOn_cex _ _ _
  have hb₂ : DependsOn b₂ (rowSites 0 N : Set Site) := dependsOn_cex _ _ _
  set χ : Config → ℝ := fun σ => B.indicator (fun _ => (1 : ℝ)) σ with hχ
  have hB' : DependsOn χ (rowSites 0 J : Set Site) := dependsOn_mono hNJ' hB
  have hpt : ∀ σ, (a σ - b σ) ^ 2 ≤ (Real.exp ε - 1) ^ 2 * (c σ * c σ) + (2 * (a₂ σ * χ σ) + 2 * (b₂ σ * χ σ)) := fun σ => by
    by_cases hσ : σ ∈ B
    · have h1 : χ σ = 1 := Set.indicator_of_mem hσ _
      have h2 : a σ ^ 2 ≤ a₂ σ := hfkg.cex_sq_le _ σ hφ
      have h3 : b σ ^ 2 ≤ b₂ σ := hfkg.cex_sq_le _ σ hφ
      have h4 : 0 ≤ (Real.exp ε - 1) ^ 2 * (c σ * c σ) := mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
      rw [h1]
      nlinarith [sq_nonneg (a σ + b σ)]
    · have h0 : χ σ = 0 := Set.indicator_of_notMem hσ _
      have h1 := abs_cex_union_sub_le hfkg (hdis N) (hdis (J \ N)) σ (hr σ hσ) hφ
      rw [← hJ] at h1
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq (cex _ _ _ _)] at h2
      simp only [h0, mul_zero, add_zero]
      exact h2
  have hexc : ∫ σ, (2 * (a₂ σ * χ σ) + 2 * (b₂ σ * χ σ)) ∂(law u R) = 4 * ∫ σ, φ σ ^ 2 * χ σ ∂(law u R) := by
    have h1 : ∫ σ, a₂ σ * χ σ ∂(law u R) = ∫ σ, φ σ ^ 2 * χ σ ∂(law u R) := integral_cex_mul hfkg (rowSites 0 J) hφ2 hB'
    have h2 : ∫ σ, b₂ σ * χ σ ∂(law u R) = ∫ σ, φ σ ^ 2 * χ σ ∂(law u R) := integral_cex_mul hfkg (rowSites 0 N) hφ2 hB
    rw [integral_add ((i1 ha₂ hB').const_mul 2) ((i1 (dependsOn_mono hNJ' hb₂) hB').const_mul 2), integral_const_mul, integral_const_mul, h1, h2]
    ring
  have hcc : ∫ σ, c σ * c σ ∂(law u R) ≤ ∫ σ, φ σ ^ 2 ∂(law u R) := by
    have h1 : ((∫ σ, c σ * c σ ∂(law u R) : ℝ) : ℂ) = ⟪rowExp u R N (latVec u R fun σ => ((|φ σ| : ℝ) : ℂ)), latVec u R fun σ => ((|φ σ| : ℝ) : ℂ)⟫_ℂ :=
      (inner_rowExp_latVec hu R N hφ' hφ').symm
    have h2 : ∫ σ, c σ * c σ ∂(law u R) ≤ ‖latVec u R fun σ => ((|φ σ| : ℝ) : ℂ)‖ ^ 2 := by
      have h3 : ∫ σ, c σ * c σ ∂(law u R) ≤ ‖((∫ σ, c σ * c σ ∂(law u R) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
      refine h3.trans ?_
      rw [h1, sq]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (norm_rowExp_le _ _) (norm_nonneg _))
    refine h2.trans ((norm_latVec_sq_le hu (memLp_of_dependsOn _ (A := U) fun σ τ hs => congrArg _ (hφ' hs))).trans (le_of_eq ?_))
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_abs, sq_abs]
  rw [hdiff]
  have hic : Integrable (fun σ => (Real.exp ε - 1) ^ 2 * (c σ * c σ)) (law u R) :=
    (integrable_of_dependsOn _ (dependsOn_op₂ (· * ·) hc hc)).const_mul _
  have hie : Integrable (fun σ => 2 * (a₂ σ * χ σ) + 2 * (b₂ σ * χ σ)) (law u R) :=
    ((i1 ha₂ hB').const_mul 2).add ((i1 (dependsOn_mono hNJ' hb₂) hB').const_mul 2)
  calc ∫ σ, (a σ - b σ) ^ 2 ∂(law u R)
      ≤ ∫ σ, ((Real.exp ε - 1) ^ 2 * (c σ * c σ) + (2 * (a₂ σ * χ σ) + 2 * (b₂ σ * χ σ))) ∂(law u R) :=
        integral_mono (integrable_of_dependsOn _ (dependsOn_op₂ (fun x y => (x - y) ^ 2) ha hb')) (hic.add hie) hpt
    _ = (Real.exp ε - 1) ^ 2 * ∫ σ, c σ * c σ ∂(law u R) + 4 * ∫ σ, φ σ ^ 2 * χ σ ∂(law u R) := by
        rw [integral_add hic hie, integral_const_mul, hexc]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hcc (sq_nonneg _)) _

/-- A complex local function: its conditional expectation given the row is close to the one given the spins on `N`. -/
theorem norm_latVec_sub_rowExp_le (hu : 0 ≤ u) (R : ℕ) (N : Finset ℤ) {U : Finset Site} (hU : ∀ x ∈ U, 0 < x.2) {ε : ℝ}
    {B : Set Config} (hB : DependsOn (fun σ => B.indicator (fun _ => (1 : ℝ)) σ) (rowSites 0 N : Set Site))
    (hr : ∀ (J : Finset ℤ) (n : Config), n ∉ B → RatioNear (law u R) (rowSites 0 N) U (rowSites 0 (J \ N)) n ε) {G : Config → ℂ}
    (hG : DependsOn G (U : Set Site)) :
    ‖latVec u R G - rowExp u R N (latVec u R G)‖ ≤ 2 * Real.sqrt ((Real.exp ε - 1) ^ 2 * ∫ σ, ‖G σ‖ ^ 2 ∂(law u R) +
      4 * ∫ σ, ‖G σ‖ ^ 2 * B.indicator (fun _ => (1 : ℝ)) σ ∂(law u R)) := by
  classical
  have := isProbabilityMeasure_law hu R
  set χ : Config → ℝ := fun σ => B.indicator (fun _ => (1 : ℝ)) σ with hχ
  have hχ0 : ∀ σ, 0 ≤ χ σ := fun σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ
  set S : ℝ := (Real.exp ε - 1) ^ 2 * ∫ σ, ‖G σ‖ ^ 2 ∂(law u R) + 4 * ∫ σ, ‖G σ‖ ^ 2 * χ σ ∂(law u R) with hS
  have hχi : ∀ {ψ : Config → ℝ}, DependsOn ψ (U : Set Site) → Integrable (fun σ => ψ σ * χ σ) (law u R) := fun hψ =>
    integrable_of_dependsOn _ (A := U ∪ rowSites 0 N) (dependsOn_op₂ (· * ·) (dependsOn_mono Finset.subset_union_left hψ)
      (dependsOn_mono Finset.subset_union_right hB))
  have hre : DependsOn (fun σ => (G σ).re) (U : Set Site) := fun _ _ h => by simp only [hG h]
  have him : DependsOn (fun σ => (G σ).im) (U : Set Site) := fun _ _ h => by simp only [hG h]
  have hreC : DependsOn (fun σ => ((G σ).re : ℂ)) (U : Set Site) := fun _ _ h => by simp only [hG h]
  have himC : DependsOn (fun σ => ((G σ).im : ℂ)) (U : Set Site) := fun _ _ h => by simp only [hG h]
  have hsplit : latVec u R G = latVec u R (fun σ => ((G σ).re : ℂ)) + Complex.I • latVec u R fun σ => ((G σ).im : ℂ) := by
    rw [← latVec_const_mul _ (memLp_of_dependsOn _ himC),
      ← latVec_add (memLp_of_dependsOn _ hreC) ((memLp_of_dependsOn _ himC).const_mul _)]
    congr 1
    funext σ
    rw [mul_comm, Complex.re_add_im]
  have hintG : Integrable (fun σ => ‖G σ‖ ^ 2) (law u R) :=
    integrable_of_dependsOn _ (A := U) fun _ _ h => by simp only [hG h]
  have hone : ∀ {φ : Config → ℝ}, DependsOn φ (U : Set Site) → (∀ σ, φ σ ^ 2 ≤ ‖G σ‖ ^ 2) → ∀ J, N ⊆ J →
      ‖rowExp u R (J : Finset ℤ) (latVec u R fun σ => (φ σ : ℂ)) - rowExp u R N (latVec u R fun σ => (φ σ : ℂ))‖ ≤
        Real.sqrt S := fun {φ} hφ hle J hNJ => by
    have h1 := norm_rowExp_sub_sq_le hu R hNJ hU hB (hr J) hφ
    have h2 : ∫ σ, φ σ ^ 2 ∂(law u R) ≤ ∫ σ, ‖G σ‖ ^ 2 ∂(law u R) :=
      integral_mono (integrable_of_dependsOn _ (dependsOn_op (· ^ 2) hφ)) hintG hle
    have h3 : ∫ σ, φ σ ^ 2 * χ σ ∂(law u R) ≤ ∫ σ, ‖G σ‖ ^ 2 * χ σ ∂(law u R) :=
      integral_mono (hχi (dependsOn_op (· ^ 2) hφ)) (hχi fun _ _ h => by simp only [hG h]) fun σ => mul_le_mul_of_nonneg_right (hle σ) (hχ0 σ)
    refine Real.le_sqrt_of_sq_le (h1.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have hJ : ∀ J, N ⊆ J → ‖rowExp u R (J : Finset ℤ) (latVec u R G) - rowExp u R N (latVec u R G)‖ ≤
      2 * Real.sqrt S := fun J hNJ => by
    have h1 := hone hre (fun σ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2) J hNJ
    have h2 := hone him (fun σ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2) J hNJ
    rw [hsplit, map_add, map_add, map_smul, map_smul, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith
  refine le_of_tendsto (((tendsto_rowExp hu R (latVec u R G)).sub_const _).norm) ?_
  filter_upwards [eventually_ge_atTop N] with J hNJ using hJ J hNJ

/-! ### Functions of the lattice field -/

theorem coveredBy_upBox (hR : 1 ≤ R) (ρ : ℕ) : CoveredBy R ((2 * ρ + 1) * (ρ + 1)) (upBox R ρ : Set Site) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨fun k => ((((finProdFinEquiv.symm k).1 : ℕ) : ℝ) - ρ, (((finProdFinEquiv.symm k).2 : ℕ) : ℝ)), fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_upBox hx
  rw [abs_le] at h1
  have a1 : -(ρ : ℝ) ≤ (x.1 : ℝ) / R := by
    rw [le_div_iff₀ hR']; have := h1.1; exact_mod_cast (by push_cast at this ⊢; linarith : (-(ρ : ℤ)) * R ≤ x.1)
  have a2 : (x.1 : ℝ) / R ≤ ρ := by
    rw [div_le_iff₀ hR']; exact_mod_cast h1.2
  have a3 : 0 ≤ (x.2 : ℝ) / R := div_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ x.2)) hR'.le
  have a4 : (x.2 : ℝ) / R ≤ ρ := by
    rw [div_le_iff₀ hR']; exact_mod_cast h3
  have b1 := abs_sub_round ((x.1 : ℝ) / R)
  have b2 := abs_sub_round ((x.2 : ℝ) / R)
  set i := round ((x.1 : ℝ) / R)
  set j := round ((x.2 : ℝ) / R)
  rw [abs_le] at b1 b2
  have c1 : -(ρ : ℤ) ≤ i := by
    have : (-(ρ : ℤ) - 1 : ℝ) < i := by push_cast; linarith [b1.2]
    have : -(ρ : ℤ) - 1 < i := by exact_mod_cast this
    omega
  have c2 : i ≤ ρ := by
    have : (i : ℝ) < (ρ : ℤ) + 1 := by push_cast; linarith [b1.1]
    have : i < (ρ : ℤ) + 1 := by exact_mod_cast this
    omega
  have c3 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by linarith [b2.2]
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have c4 : j ≤ ρ := by
    have : (j : ℝ) < (ρ : ℤ) + 1 := by push_cast; linarith [b2.1]
    have : j < (ρ : ℤ) + 1 := by exact_mod_cast this
    omega
  refine ⟨finProdFinEquiv (⟨(i + ρ).toNat, by omega⟩, ⟨j.toNat, by omega⟩), ?_⟩
  have d1 : (((i + ρ).toNat : ℕ) : ℝ) = i + ρ := by
    have : (((i + ρ).toNat : ℕ) : ℤ) = i + ρ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  have d2 : ((j.toNat : ℕ) : ℝ) = j := by
    have : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg c3
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
  simp only [Equiv.symm_apply_apply, d1, d2, add_sub_cancel_right]
  exact ⟨abs_le.2 b1, abs_le.2 b2⟩

/-- The interval `[-r, r)` of the row. -/
def midSeg (R r : ℕ) : Finset ℤ := Finset.Ico (-((r * R : ℕ) : ℤ)) ((r * R : ℕ) : ℤ)

/-- The second moments of functions of the lattice field are bounded. -/
theorem exists_moment_bound (T : ScalingTheory u) {d : ℕ} {f : Fin d → Vec → ℝ} {F : (Fin d → ℝ) → ℂ} (hf : ∀ i, IsPosTest (f i))
    (hF : PolyGrowth F) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ R : ℕ in atTop, ∫ σ, ‖fieldFun R f F σ‖ ^ 2 ∂(law u R) ≤ M := by
  obtain ⟨hFc, C, n, hC⟩ := hF
  have h1 := T.locVec_inner 0 d (fun _ _ => 0) f (fun _ => 1) (fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ)) (fun i => i.elim0) hf
    ⟨continuous_const, 1, 0, fun x => by simp⟩ ⟨Complex.continuous_ofReal.comp (hFc.norm.pow 2), C ^ 2, n * 2, fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2⟩
  have h2 : Tendsto (fun R : ℕ => ∫ σ, ‖fieldFun R f F σ‖ ^ 2 ∂(law u R)) atTop
      (𝓝 (⟪T.locVec 0 (fun _ _ => 0) fun _ => 1, T.locVec d f fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ)⟫_ℂ).re) := by
    refine ((Complex.continuous_re.tendsto _).comp h1).congr fun R => ?_
    simp only [Function.comp_apply, star_one, one_mul]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    rfl
  exact ⟨|(⟪T.locVec 0 (fun _ _ => 0) fun _ => 1, T.locVec d f fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ)⟫_ℂ).re| + 1, by positivity,
    (h2.eventually_lt_const ((le_abs_self _).trans_lt (lt_add_one _))).mono fun R hR => hR.le⟩

/-- The far part of the row has a distance of at least `r - ρ` from the box. -/
theorem farApart_upBox (hR : 1 ≤ R) (ρ r : ℕ) (J : Finset ℤ) :
    FarApart R ((r : ℝ) - ρ) (upBox R ρ : Set Site) (rowSites 0 (J \ midSeg R r)) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  intro x hx y hy
  have h1 := (mem_upBox (Finset.mem_coe.1 hx)).1
  obtain ⟨h2, h3⟩ := mem_rowSites.1 (Finset.mem_coe.1 hy)
  rw [Finset.mem_sdiff, midSeg, Finset.mem_Ico, not_and_or, not_le, not_lt] at h2
  rw [abs_le] at h1
  unfold siteDist
  rw [le_div_iff₀ hR']
  have h4 : ((r * R : ℕ) : ℤ) - ((ρ * R : ℕ) : ℤ) ≤ |x.1 - y.1| := by
    rcases h2.2 with h5 | h5
    · refine le_trans ?_ (le_abs_self _)
      linarith [h1.1]
    · refine le_trans ?_ (neg_le_abs _)
      linarith [h1.2]
  have h5 : ((r * R : ℕ) : ℤ) - ((ρ * R : ℕ) : ℤ) ≤ max |x.1 - y.1| |x.2 - y.2| := h4.trans (le_max_left _ _)
  have h6 : (((r * R : ℕ) : ℤ) - ((ρ * R : ℕ) : ℤ) : ℝ) ≤ ((max |x.1 - y.1| |x.2 - y.2| : ℤ) : ℝ) := by exact_mod_cast h5
  push_cast at h6 ⊢
  linarith

/-- The exceptional pins have a small probability. -/
theorem PinEvents.prob_le {μ : Measure Config} (h : FKGLaw μ) {B : Set Config} {q δ' : ℝ} {N : Finset Site}
    (hB : ∀ (A₂ A₀ : Finset Site) (w : Config → ℝ), DependsOn w (A₀ : Set Site) → FarApart R δ' (A₀ : Set Site) N →
      ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ * cex μ A₂ σ w ^ 2 ∂μ ≤ q * ∫ σ, w σ ^ 2 ∂μ) :
    ∫ σ, B.indicator (fun _ => (1 : ℝ)) σ ∂μ ≤ q := by
  have := h.prob
  have h1 := hB ∅ ∅ (fun _ => 1) (fun _ _ _ => rfl) fun x hx => absurd hx (by simp)
  simpa [h.cex_const] using h1

/-- The representative of a local functional depends, up to a small error, on the spins of a bounded part of the row, uniformly in the
scale. -/
theorem rowLoc_local (hu : 0 ≤ u) (T : ScalingTheory u) (hL : RowPins u) {d : ℕ} {f : Fin d → Vec → ℝ} {F : (Fin d → ℝ) → ℂ}
    (hf : ∀ i, IsPosTest (f i)) (hF : PolyGrowth F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ᶠ R : ℕ in atTop, ‖rowLoc u f F R - rowExp u R (midSeg R r) (rowLoc u f F R)‖ ≤ δ := by
  obtain ⟨ρ, hρ⟩ := exists_inBox hf
  obtain ⟨M, hM0, hM⟩ := exists_moment_bound T hf hF
  have hF2 : PolyGrowth fun x => F x ^ 2 := by
    obtain ⟨hc, C, n, hC⟩ := hF
    refine ⟨hc.pow 2, C ^ 2, n * 2, fun x => ?_⟩
    rw [norm_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  obtain ⟨M₄, hM₄0, hM₄⟩ := exists_moment_bound T hf hF2
  obtain ⟨C, c, δ', hC, hc, hpin⟩ := hL
  set p := (2 * ρ + 1) * (ρ + 1) with hp
  -- the level at which the fourth moment is used
  set K : ℝ := 64 * (M₄ + 1) / δ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hKM : 4 * (M₄ / K) ≤ δ ^ 2 / 16 := by
    have h1 : 4 * (M₄ / K) = δ ^ 2 / 16 * (M₄ / (M₄ + 1)) := by rw [hK]; field_simp; ring
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).2 (by linarith))
  have hq : Tendsto (fun r : ℕ => C * Real.exp (-c * ((r : ℝ) - ρ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => -c * ((r : ℝ) - ρ)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-(ρ : ℝ)) tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  have hlim : Tendsto (fun r : ℕ => (Real.exp (C * Real.exp (-c * ((r : ℝ) - ρ))) - 1) ^ 2 * M + 4 * (K * (C * Real.exp (-c * ((r : ℝ) - ρ)))))
      atTop (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hq
    rw [Real.exp_zero] at h1
    have h2 := (((h1.sub_const 1).pow 2).mul_const M).add ((hq.const_mul K).const_mul 4)
    simpa using h2
  obtain ⟨r, hr1, hr2⟩ := ((hlim.eventually_lt_const (by positivity : 0 < δ ^ 2 / 16)).and
    (eventually_ge_atTop (ρ + ⌈C * aU u p⌉₊))).exists
  have hrd : C * aU u p ≤ (r : ℝ) - ρ := by
    have h1 : ((ρ + ⌈C * aU u p⌉₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast hr2
    have h2 := Nat.le_ceil (C * aU u p)
    push_cast at h1
    linarith
  refine ⟨r, ?_⟩
  filter_upwards [hM, hM₄, hpin, eventually_ge_atTop 1] with R hMR hM₄R hpinR hR
  have hfkg := law_fkg hu R
  have := hfkg.prob
  set q : ℝ := C * Real.exp (-c * ((r : ℝ) - ρ)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hdis : ∀ J : Finset ℤ, Disjoint (upBox R ρ) (rowSites 0 J) := fun J => Finset.disjoint_left.2 fun x hx hx' => by
    have h1 := (mem_upBox hx).2.1
    rw [mem_rowSites] at hx'
    omega
  obtain ⟨B, hB1, hB2, hB3⟩ := hpinR p (upBox R ρ) (rowSites 0 (midSeg R r)) 0 0 ((r : ℝ) - ρ) (coveredBy_upBox hR ρ)
    (fun x hx => Or.inl (mem_rowSites.1 hx).2) hrd
  have hBq := PinEvents.prob_le hfkg hB3
  have hdep : DependsOn (fieldFun R f F) (upBox R ρ : Set Site) := dependsOn_fieldFun hρ hR F
  refine (norm_latVec_sub_rowExp_le hu R (midSeg R r) (U := upBox R ρ) (fun x hx => by have := (mem_upBox hx).2.1; omega) hB1
    (fun J n hn => ratioNear_of_Gam hfkg (hdis _) (hB2 _ (farApart_upBox hR ρ r J) n hn)) hdep).trans ?_
  set χ : Config → ℝ := fun σ => B.indicator (fun _ => (1 : ℝ)) σ with hχ
  have hχ0 : ∀ σ, 0 ≤ χ σ := fun σ => Set.indicator_nonneg (fun _ _ => zero_le_one) σ
  have hχ1 : ∀ σ, χ σ ≤ 1 := fun σ => Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) σ
  have hi4 : Integrable (fun σ => ‖F (fun i => latticeField R (f i) σ) ^ 2‖ ^ 2) (law u R) :=
    integrable_of_dependsOn _ (A := upBox R ρ) fun σ τ h => by
      have h1 := hdep h
      simp only [fieldFun] at h1
      simp only [h1]
  have hdep2 : DependsOn (fun σ => ‖fieldFun R f F σ‖ ^ 2) (upBox R ρ : Set Site) := fun σ τ h => by simp only [hdep h]
  have hiχ : Integrable χ (law u R) := integrable_of_dependsOn _ hB1
  have hbad : ∫ σ, ‖fieldFun R f F σ‖ ^ 2 * χ σ ∂(law u R) ≤ K * q + M₄ / K := by
    have hpt : ∀ σ, ‖fieldFun R f F σ‖ ^ 2 * χ σ ≤ K * χ σ + K⁻¹ * ‖F (fun i => latticeField R (f i) σ) ^ 2‖ ^ 2 := fun σ => by
      have h1 : ‖F (fun i => latticeField R (f i) σ) ^ 2‖ = ‖fieldFun R f F σ‖ ^ 2 := by rw [norm_pow]; rfl
      rw [h1]
      set y := ‖fieldFun R f F σ‖ ^ 2
      have hy : 0 ≤ y := sq_nonneg _
      have h2 : 0 ≤ K⁻¹ * y ^ 2 := by positivity
      rcases le_total y K with h | h
      · linarith [mul_le_mul_of_nonneg_right h (hχ0 σ)]
      · have h3 : y ≤ K⁻¹ * y ^ 2 := by
          rw [inv_mul_eq_div, le_div_iff₀ hK0]
          nlinarith
        have h4 : y * χ σ ≤ y := mul_le_of_le_one_right hy (hχ1 σ)
        linarith [mul_nonneg hK0.le (hχ0 σ)]
    have hint : Integrable (fun σ => ‖fieldFun R f F σ‖ ^ 2 * χ σ) (law u R) :=
      integrable_of_dependsOn _ (A := upBox R ρ ∪ rowSites 0 (midSeg R r)) (dependsOn_op₂ (· * ·)
        (dependsOn_mono Finset.subset_union_left hdep2) (dependsOn_mono Finset.subset_union_right hB1))
    calc _ ≤ ∫ σ, (K * χ σ + K⁻¹ * ‖F (fun i => latticeField R (f i) σ) ^ 2‖ ^ 2) ∂(law u R) :=
          integral_mono hint ((hiχ.const_mul K).add (hi4.const_mul K⁻¹)) hpt
      _ = K * ∫ σ, χ σ ∂(law u R) + K⁻¹ * ∫ σ, ‖F (fun i => latticeField R (f i) σ) ^ 2‖ ^ 2 ∂(law u R) := by
          rw [integral_add (hiχ.const_mul K) (hi4.const_mul K⁻¹), integral_const_mul, integral_const_mul]
      _ ≤ K * q + K⁻¹ * M₄ := add_le_add (mul_le_mul_of_nonneg_left hBq hK0.le) (mul_le_mul_of_nonneg_left hM₄R (by positivity))
      _ = _ := by rw [inv_mul_eq_div]
  have hgood : (Real.exp q - 1) ^ 2 * ∫ σ, ‖fieldFun R f F σ‖ ^ 2 ∂(law u R) ≤ (Real.exp q - 1) ^ 2 * M :=
    mul_le_mul_of_nonneg_left hMR (sq_nonneg _)
  have hsum : (Real.exp q - 1) ^ 2 * ∫ σ, ‖fieldFun R f F σ‖ ^ 2 ∂(law u R) + 4 * ∫ σ, ‖fieldFun R f F σ‖ ^ 2 * χ σ ∂(law u R) ≤ (δ / 2) ^ 2 := by
    nlinarith
  calc _ ≤ 2 * Real.sqrt ((δ / 2) ^ 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by norm_num)
    _ = δ := by rw [Real.sqrt_sq (by positivity)]; ring

end IsingParticleCounting
