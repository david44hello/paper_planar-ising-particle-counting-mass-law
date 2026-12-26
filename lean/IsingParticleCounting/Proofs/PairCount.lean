-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.RealPairBound

@[expose] public section

/-!
# Counting low energies of a pair of particles with a linear potential

Let `V` be a finite-dimensional space of Lipschitz functions on the plane that are antisymmetric
under the exchange of the two variables. If the energy with kinetic coefficient `α / 2` and the
potential `β |y - x|` on the square `[0, L]²` is at most `E ∫ |g|²` for all `g` in `V`, then the
dimension of `V` is at most `2 L / (π √α) ∑_j √(E - level j)₊ + C`, where `level j` are the
Dirichlet levels of `-α g'' + β y g` on the half line and `C` does not depend on `L`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-- `level α β j` for `j = 0, 1, …`: the Dirichlet levels of `-α g'' + β y g` on the half line. -/
noncomputable def level (α β : ℝ) (j : ℕ) : ℝ := (α * β ^ 2) ^ (1 / 3 : ℝ) * airyZero (j + 1)

/-- The inverse length scale `(β / α)^(1/3)` of the linear potential. -/
noncomputable def invLength (α β : ℝ) : ℝ := (β / α) ^ (1 / 3 : ℝ)

theorem invLength_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < invLength α β :=
  Real.rpow_pos_of_pos (div_pos hβ hα) _

theorem invLength_pow_three {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    invLength α β ^ 3 = β / α := by
  have h : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [invLength, h, Real.rpow_inv_natCast_pow (div_pos hβ hα).le (by norm_num)]

/-- The levels in terms of the inverse length scale. -/
theorem level_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (j : ℕ) :
    level α β j = α * (invLength α β ^ 2 * airyZero (j + 1)) := by
  have h : (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ := by norm_num
  have h1 : α * β ^ 2 = (α * invLength α β ^ 2) ^ 3 := by
    have h2 : (α * invLength α β ^ 2) ^ 3 = α ^ 3 * (invLength α β ^ 3) ^ 2 := by ring
    rw [h2, invLength_pow_three hα hβ]
    field_simp
  have h3 : 0 ≤ α * invLength α β ^ 2 := by positivity
  rw [level, h1, h, Real.pow_rpow_inv_natCast h3 (by norm_num)]
  ring

/-! ### Truncation to the square -/

/-- The projection of the plane onto the square `[0, L]²`. -/
noncomputable def clampSquare (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (min L p.1), max 0 (min L p.2))

theorem clampSquare_lipschitz (L : ℝ) : LipschitzWith 1 (clampSquare L) := by
  have h : LipschitzWith 1 fun x : ℝ => max 0 (min L x) :=
    (LipschitzWith.id.const_min L).const_max 0
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [Prod.dist_eq, Prod.dist_eq, NNReal.coe_one, one_mul]
  have h1 := h.dist_le_mul p.1 q.1
  have h2 := h.dist_le_mul p.2 q.2
  rw [NNReal.coe_one, one_mul] at h1 h2
  exact max_le_max h1 h2

theorem clampSquare_mem {L : ℝ} (hL : 0 ≤ L) (p : ℝ × ℝ) :
    clampSquare L p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L :=
  ⟨⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩⟩

theorem clampSquare_of_mem {L : ℝ} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :
    clampSquare L p = p := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  simp only [clampSquare, min_eq_right h2, min_eq_right h4, max_eq_right h1, max_eq_right h3]

theorem clampSquare_swap (L : ℝ) (p : ℝ × ℝ) : clampSquare L p.swap = (clampSquare L p).swap := rfl

/-- The truncation of a real part (`T = re` or `T = im`) is a bounded Lipschitz function. -/
theorem truncation_mem {g : ℝ × ℝ → ℂ} {K : NNReal} (hg : LipschitzWith K g) {L : ℝ} (hL : 0 ≤ L)
    (T : ℂ →L[ℝ] ℝ) : (fun p => T (g (clampSquare L p))) ∈ boundedLip := by
  have h1 : LipschitzWith (‖T‖₊ * (K * 1)) fun p => T (g (clampSquare L p)) :=
    T.lipschitzWith.comp (hg.comp (clampSquare_lipschitz L))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) L ×ˢ
    Icc (0 : ℝ) L)).exists_bound_of_continuousOn (T.continuous.comp hg.continuous).continuousOn
  exact ⟨_, M, h1, fun p => hM _ (clampSquare_mem hL p)⟩

/-- The energy of a complex function on the square is the sum of the energies of the truncated real
and imaginary part. -/
theorem complex_energy_eq {g : ℝ × ℝ → ℂ} {K : NNReal} (hg : LipschitzWith K g) {L : ℝ}
    (hL : 0 < L) (α β κ : ℝ) (hαβ : α * κ ^ 3 = β) :
    ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (α / 2 * (‖fderiv ℝ g p (1, 0)‖ ^ 2 + ‖fderiv ℝ g p (0, 1)‖ ^ 2) +
          β * |p.2 - p.1| * ‖g p‖ ^ 2) =
      α * ((∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ (fun p => Complex.reCLM (g (clampSquare L p))) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => Complex.reCLM (g (clampSquare L p))) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * Complex.reCLM (g (clampSquare L p)) ^ 2))) +
      ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
        (1 / 2 * (fderiv ℝ (fun p => Complex.imCLM (g (clampSquare L p))) p (1, 0) ^ 2 +
          fderiv ℝ (fun p => Complex.imCLM (g (clampSquare L p))) p (0, 1) ^ 2) +
          κ ^ 3 * (|p.2 - p.1| * Complex.imCLM (g (clampSquare L p)) ^ 2))) := by
  rw [← integral_add
    (integrableOn_energy_density (truncation_mem hg hL.le Complex.reCLM) κ L)
    (integrableOn_energy_density (truncation_mem hg hL.le Complex.imCLM) κ L),
    ← integral_const_mul]
  have hIoo : (Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L : Set (ℝ × ℝ)) =ᵐ[volume]
      Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set hIoo, ← setIntegral_congr_set hIoo]
  have hopen : IsOpen (Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L) := isOpen_Ioo.prod isOpen_Ioo
  have hd : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), DifferentiableAt ℝ g p := hg.ae_differentiableAt
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hopen.measurableSet, ae_restrict_of_ae hd] with p hp hdp
  have hpc : clampSquare L p = p :=
    clampSquare_of_mem ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have key : ∀ (T : ℂ →L[ℝ] ℝ) (v : ℝ × ℝ),
      fderiv ℝ (fun p => T (g (clampSquare L p))) p v = T (fderiv ℝ g p v) := by
    intro T v
    have h1 : (fun p => T (g (clampSquare L p))) =ᶠ[𝓝 p] fun p => T (g p) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      rw [clampSquare_of_mem ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩]
    rw [h1.fderiv_eq]
    have h2 := (T.hasFDerivAt.comp p hdp.hasFDerivAt).fderiv
    change fderiv ℝ (T ∘ g) p v = _
    rw [h2]
    rfl
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [key Complex.reCLM, key Complex.reCLM, key Complex.imCLM, key Complex.imCLM]
  simp only [hpc, Complex.reCLM_apply, Complex.imCLM_apply, hn, ← hαβ]
  ring

theorem complex_mass_eq {g : ℝ × ℝ → ℂ} {K : NNReal} (hg : LipschitzWith K g) (L : ℝ) :
    ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, ‖g p‖ ^ 2 =
      (∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, Complex.reCLM (g (clampSquare L p)) ^ 2) +
        ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, Complex.imCLM (g (clampSquare L p)) ^ 2 := by
  have hQc : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hi : ∀ T : ℂ →L[ℝ] ℝ, IntegrableOn (fun p => T (g (clampSquare L p)) ^ 2)
      (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := fun T =>
    ((T.continuous.comp (hg.continuous.comp (clampSquare_lipschitz L).continuous)).pow
      2).continuousOn.integrableOn_compact hQc
  rw [← integral_add (hi _) (hi _)]
  refine setIntegral_congr_fun hQc.measurableSet fun p hp => ?_
  simp only [clampSquare_of_mem hp, Complex.reCLM_apply, Complex.imCLM_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A continuous function with zero mass on the square vanishes there. -/
theorem eq_zero_on_square_of_mass {g : ℝ × ℝ → ℂ} (hg : Continuous g) {L : ℝ} (hL : 0 < L)
    (h : ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, ‖g p‖ ^ 2 ≤ 0) :
    ∀ p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, g p = 0 := by
  have hQc : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hi : IntegrableOn (fun p => ‖g p‖ ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :=
    (hg.norm.pow 2).continuousOn.integrableOn_compact hQc
  have h0 : ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, ‖g p‖ ^ 2 = 0 :=
    le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h0
  have h2 : EqOn (fun p => ‖g p‖ ^ 2) (fun _ => (0 : ℝ)) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
    refine Measure.eqOn_of_ae_eq h1 (hg.norm.pow 2).continuousOn continuousOn_const ?_
    rw [interior_prod_eq, interior_Icc, closure_prod_eq, closure_Ioo hL.ne]
  intro p hp
  have h3 : ‖g p‖ ^ 2 = 0 := h2 hp
  simpa using h3

/-! ### The dimension count -/

/-- The linear map that evaluates the functionals on the truncated real and imaginary parts. -/
noncomputable def pairFunctionals {ι : Type} (Λ : boundedLip →ₗ[ℝ] (ι → ℝ)) {L : ℝ} (hL : 0 ≤ L)
    (V : Submodule ℂ (ℝ × ℝ → ℂ)) (hV : ∀ g ∈ V, ∃ K, LipschitzWith K g) :
    V →ₗ[ℝ] (ι → ℝ) × (ι → ℝ) where
  toFun g := (Λ ⟨_, truncation_mem (hV g.1 g.2).choose_spec hL Complex.reCLM⟩,
    Λ ⟨_, truncation_mem (hV g.1 g.2).choose_spec hL Complex.imCLM⟩)
  map_add' f g := by
    have h : ∀ T : ℂ →L[ℝ] ℝ,
        (⟨_, truncation_mem (hV (f + g).1 (f + g).2).choose_spec hL T⟩ : boundedLip) =
        ⟨_, truncation_mem (hV f.1 f.2).choose_spec hL T⟩ +
          ⟨_, truncation_mem (hV g.1 g.2).choose_spec hL T⟩ := by
      intro T
      apply Subtype.ext
      funext p
      simp
    simp only [h, map_add, Prod.mk_add_mk]
  map_smul' c g := by
    have h : ∀ T : ℂ →L[ℝ] ℝ,
        (⟨_, truncation_mem (hV (c • g).1 (c • g).2).choose_spec hL T⟩ : boundedLip) =
        c • ⟨_, truncation_mem (hV g.1 g.2).choose_spec hL T⟩ := by
      intro T
      apply Subtype.ext
      funext p
      have h1 : (c • g).1 (clampSquare L p) = c • g.1 (clampSquare L p) := rfl
      simp only [h1, map_smul]
      rfl
    simp only [h, map_smul, RingHom.id_apply, Prod.smul_mk]

/-- **Counting low energies of a pair of particles with a linear potential.** -/
theorem pair_count (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (E : ℝ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ V : Submodule ℂ (ℝ × ℝ → ℂ), FiniteDimensional ℂ V →
      (∀ g ∈ V, ∃ K, LipschitzWith K g) →
      (∀ g ∈ V, ∀ x y : ℝ, g (y, x) = -g (x, y)) →
      (∀ g ∈ V, (∀ p ∈ Set.Icc (0:ℝ) L ×ˢ Set.Icc (0:ℝ) L, g p = 0) → g = 0) →
      (∀ g ∈ V, ∫ p in Set.Icc (0:ℝ) L ×ˢ Set.Icc (0:ℝ) L,
          (α / 2 * (‖fderiv ℝ g p (1, 0)‖ ^ 2 + ‖fderiv ℝ g p (0, 1)‖ ^ 2) + β * |p.2 - p.1| * ‖g p‖ ^ 2)
        ≤ E * ∫ p in Set.Icc (0:ℝ) L ×ˢ Set.Icc (0:ℝ) L, ‖g p‖ ^ 2) →
      (Module.finrank ℂ V : ℝ) ≤
        2 * L / (Real.pi * Real.sqrt α) * ∑' j : ℕ, Real.sqrt (max (E - level α β j) 0) + C := by
  set κ := invLength α β with hκdef
  have hκ : 0 < κ := invLength_pos hα hβ
  have hκ3 : α * κ ^ 3 = β := by
    rw [hκdef, invLength_pow_three hα hβ]; field_simp
  have hπ := Real.pi_pos
  obtain ⟨J, hlow, hJ⟩ := exists_level_index hκ (E / α)
  obtain ⟨C, hC0, hC⟩ := real_pair_bound hκ J hJ hlow
  refine ⟨C, fun L hL V hfin hLip hanti hsep hen => ?_⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨ι, _, Λ, ε', hε', hcard, hmain⟩ := hC L hL
  -- the functionals separate the functions of `V`
  have hinj : Function.Injective (pairFunctionals Λ hL0.le V hLip) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨g, hgV⟩ hzero
    have hK := (hLip g hgV).choose_spec
    have hre : Λ ⟨_, truncation_mem hK hL0.le Complex.reCLM⟩ = 0 := congrArg Prod.fst hzero
    have him : Λ ⟨_, truncation_mem hK hL0.le Complex.imCLM⟩ = 0 := congrArg Prod.snd hzero
    have hswap : ∀ (T : ℂ →L[ℝ] ℝ) (p : ℝ × ℝ),
        T (g (clampSquare L p.swap)) = -T (g (clampSquare L p)) := fun T p => by
      rw [clampSquare_swap, ← map_neg]
      exact congrArg T (hanti g hgV _ _)
    have h1 := hmain ⟨_, truncation_mem hK hL0.le Complex.reCLM⟩ (hswap Complex.reCLM) hre
    have h2 := hmain ⟨_, truncation_mem hK hL0.le Complex.imCLM⟩ (hswap Complex.imCLM) him
    have h3 := hen g hgV
    rw [complex_energy_eq hK hL0 α β κ hκ3] at h3
    have h4 := complex_mass_eq hK L
    set m := ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, ‖g p‖ ^ 2 with hm
    have h5 : α * (ε' * m) ≤ E * m := by
      refine le_trans ?_ h3
      rw [h4, mul_add]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hα.le
    have h6 : 0 < α * ε' - E := by
      have := (div_lt_iff₀' hα).mp hε'
      linarith
    have h7 : m ≤ 0 := by
      by_contra hpos
      push Not at hpos
      nlinarith [mul_pos h6 hpos]
    have h8 := hsep g hgV (eq_zero_on_square_of_mass hK.continuous hL0 h7)
    exact Subtype.ext h8
  -- the dimension count
  have hdim : Module.finrank ℂ V ≤ Fintype.card ι := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_real_of_complex, Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hdim' : (Module.finrank ℂ V : ℝ) ≤ Fintype.card ι := by exact_mod_cast hdim
  refine hdim'.trans (hcard.trans (add_le_add_left ?_ C))
  -- the sum over the levels
  have hzero : ∀ j ∉ Finset.range J, Real.sqrt (max (E - level α β j) 0) = 0 := by
    intro j hj
    rw [Finset.mem_range, not_lt] at hj
    have h1 : airyZero (J + 1) ≤ airyZero (j + 1) := airyZero_strictMono.monotone (by omega)
    have h2 : E / α < κ ^ 2 * airyZero (j + 1) :=
      hJ.trans_le (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    have h3 : E < level α β j := by
      rw [level_eq hα hβ, ← hκdef]
      exact (div_lt_iff₀' hα).mp h2
    rw [max_eq_right (by linarith), Real.sqrt_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  have h1 : 0 ≤ E / α - κ ^ 2 * airyZero (i + 1) := by linarith [hlow i]
  have h2 : E - level α β i = α * (E / α - κ ^ 2 * airyZero (i + 1)) := by
    rw [level_eq hα hβ, ← hκdef]; field_simp
  have h3 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  rw [h2, max_eq_left (mul_nonneg hα.le h1), Real.sqrt_mul hα.le]
  field_simp

end IsingParticleCounting
