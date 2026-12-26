-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import IsingParticleCounting.Proofs.StripPlane
public import IsingParticleCounting.Proofs.Localization

@[expose] public section

/-!
# The energy of a real antisymmetric function on which finitely many functionals vanish

For real bounded Lipschitz functions we give finitely many linear functionals (cell averages near
the corners and channel coefficients on the strip along the diagonal) such that an antisymmetric
function on which they vanish has energy at least `ε' ∫ g²` with some `ε' > ε`.
-/

namespace IsingParticleCounting

open MeasureTheory Set Filter Topology

/-! ### The functionals -/

theorem boundedLip_continuous {f : ℝ × ℝ → ℝ} (hf : f ∈ boundedLip) : Continuous f := by
  obtain ⟨K, M, h, -⟩ := hf
  exact h.continuous

/-- The integral of `ψ g` over a square cell, as a linear functional of `g`. -/
noncomputable def cellMap (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ boundedLip) (a b δ : ℝ) (hδ : 0 < δ) :
    boundedLip →ₗ[ℝ] ℝ where
  toFun g := ∫ x in a..(a + δ), ∫ y in b..(b + δ), ψ (x, y) * g.1 (x, y)
  map_add' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    obtain ⟨_, M, hF, hM⟩ := boundedLip_mul hψ hf
    obtain ⟨_, M', hG, hM'⟩ := boundedLip_mul hψ hg
    have ha : a ≤ a + δ := by linarith
    have hb : b ≤ b + δ := by linarith
    have h1 : ∀ x, ∫ y in b..(b + δ), ψ (x, y) * (f + g) (x, y) =
        (∫ y in b..(b + δ), ψ (x, y) * f (x, y)) + ∫ y in b..(b + δ), ψ (x, y) * g (x, y) := by
      intro x
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_slice hF.continuous.measurable hM x _ _)
        (intervalIntegrable_slice hG.continuous.measurable hM' x _ _)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [Pi.add_apply]
      ring
    simp only [AddMemClass.mk_add_mk, h1]
    exact intervalIntegral.integral_add
      (intervalIntegrable_rect hF.continuous.measurable hM ha hb)
      (intervalIntegrable_rect hG.continuous.measurable hM' ha hb)
  map_smul' := by
    rintro c ⟨g, hg⟩
    simp only [RingHom.id_apply, smul_eq_mul, SetLike.mk_smul_mk, Pi.smul_apply]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    ring

/-- The channel coefficient of `ψ g` at the point `s`, as a linear functional of `g`. -/
noncomputable def channelMap {κ : ℝ} (hκ : 0 < κ) (i : ℕ) (ψ : ℝ × ℝ → ℝ) (hψ : ψ ∈ boundedLip)
    (s : ℝ) : boundedLip →ₗ[ℝ] ℝ where
  toFun g := channelCoef κ i (fun q => ψ (stripMap q) * g.1 (stripMap q)) s
  map_add' := by
    have key : ∀ f ∈ boundedLip, IntegrableOn
        (fun t => airyPhi κ i t * (ψ (stripMap (s, t)) * f (stripMap (s, t)))) (Ioi 0) := by
      intro f hf
      obtain ⟨_, M, hF, hM⟩ := boundedLip_mul hψ hf
      obtain ⟨C, r, hφ⟩ := airyPhi_isHalfLineFun hκ i
      have hc : Continuous fun t : ℝ => ψ (stripMap (s, t)) * f (stripMap (s, t)) :=
        hF.continuous.comp (stripMap.continuous.comp (by fun_prop))
      refine Integrable.mono' (hφ.integrableOn.abs.mul_const M)
        ((continuous_airyPhi κ i).mul hc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    rintro ⟨f, hf⟩ ⟨g, hg⟩
    simp only [channelCoef]
    rw [← integral_add (key f hf) (key g hg)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [AddMemClass.mk_add_mk, Pi.add_apply]
    ring
  map_smul' := by
    rintro c ⟨g, hg⟩
    simp only [channelCoef, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [SetLike.mk_smul_mk, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Integrability on the square -/

theorem integrableOn_square {F : ℝ × ℝ → ℝ} (hF : Measurable F) {L M : ℝ}
    (hM : ∀ p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, |F p| ≤ M) :
    IntegrableOn F (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
  have hQc : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  refine Measure.integrableOn_of_bounded (M := M) hQc.measure_ne_top hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hQc.measurableSet] with p hp using hM p hp

theorem integrableOn_grad_sq {u : ℝ × ℝ → ℝ} {K : NNReal} (hu : LipschitzWith K u) (L : ℝ) :
    IntegrableOn (fun p => 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2))
      (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
  refine integrableOn_square (M := 1 / 2 * ((K : ℝ) ^ 2 + K ^ 2))
    (F := fun p => 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2))
    ((((measurable_fderiv_apply_const ℝ u (1, 0)).pow_const 2).add
      ((measurable_fderiv_apply_const ℝ u (0, 1)).pow_const 2)).const_mul _) fun p _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hu.abs_fderiv_le_one_zero p) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (hu.abs_fderiv_le_zero_one p) 2
  rw [sq_abs] at h1 h2
  rw [abs_of_nonneg (by positivity)]
  gcongr

theorem integrableOn_mul_sq {u : ℝ × ℝ → ℝ} (hu : u ∈ boundedLip) {w : ℝ × ℝ → ℝ}
    (hw : Measurable w) {L Mw : ℝ} (hMw : ∀ p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, |w p| ≤ Mw) :
    IntegrableOn (fun p => w p * u p ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
  obtain ⟨K, M, h, hM⟩ := hu
  refine integrableOn_square (F := fun p => w p * u p ^ 2) (M := Mw * M ^ 2)
    (hw.mul (h.continuous.measurable.pow_const 2)) fun p hp => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hM p) 2
  rw [sq_abs] at h1
  rw [abs_mul, abs_of_nonneg (sq_nonneg (u p))]
  exact mul_le_mul (hMw p hp) h1 (sq_nonneg _) ((abs_nonneg _).trans (hMw p hp))

theorem abs_diff_le_of_mem_square {L : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) : |p.2 - p.1| ≤ L := by
  rw [abs_le]
  constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]

theorem integrableOn_energy_density {u : ℝ × ℝ → ℝ} (hu : u ∈ boundedLip) (κ L : ℝ) :
    IntegrableOn (fun p => 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) +
      κ ^ 3 * (|p.2 - p.1| * u p ^ 2)) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
  obtain ⟨K, M, h, hM⟩ := hu
  exact (integrableOn_grad_sq h L).add ((integrableOn_mul_sq (w := fun p => |p.2 - p.1|)
    ⟨K, M, h, hM⟩ (measurable_snd.sub measurable_fst).abs
      fun p hp => by rw [abs_abs]; exact abs_diff_le_of_mem_square hp).const_mul _)

theorem square_ae_eq (L : ℝ) :
    (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L : Set (ℝ × ℝ)) =ᵐ[volume] Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc

/-! ### The corners -/

/-- If the averages of `u` over the cells of a square vanish and the cells are small, then the
kinetic energy dominates `A ∫ u²` on this square. -/
theorem cells_energy {u : ℝ × ℝ → ℝ} {K : NNReal} (hu : LipschitzWith K u) {a D A : ℝ} {n : ℕ}
    (hn : 0 < n) (hD : 0 < D) (hA : 0 ≤ A) (hAn : A * (D / n) ^ 2 ≤ 1 / 2)
    (h0 : ∀ i j : Fin n, ∫ x in (a + i * (D / n))..(a + i * (D / n) + D / n),
      ∫ y in (a + j * (D / n))..(a + j * (D / n) + D / n), u (x, y) = 0) :
    A * ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D), u p ^ 2 ≤
      ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D),
        1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := poincare_cells hu (a := a) (b := a) (div_pos hD hn0) n h0
  have h2 : (n : ℝ) * (D / n) = D := by field_simp
  rw [h2] at h1
  rw [integral_const_mul]
  have h3 : 0 ≤ ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D),
      (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) :=
    integral_nonneg fun p => by positivity
  calc A * ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D), u p ^ 2
      ≤ A * ((D / n) ^ 2 * ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D),
          (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2)) := mul_le_mul_of_nonneg_left h1 hA
    _ = A * (D / n) ^ 2 * ∫ p in Ioc a (a + D) ×ˢ Ioc a (a + D),
          (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAn h3

/-- The support of the corner part lies in two squares of side `4 R`, `R = ℓ exp(8 π)`. -/
theorem cornerCut_support {ℓ L R : ℝ} (hℓ : 0 < ℓ) (hR : R = ℓ * Real.exp (8 * Real.pi))
    (hL : 8 * R ≤ L) {p : ℝ × ℝ} (hp : p ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L)
    (hne : cornerCut L ℓ p ≠ 0) :
    p ∈ Ioc (0 : ℝ) (0 + 4 * R) ×ˢ Ioc (0 : ℝ) (0 + 4 * R) ∨
      p ∈ Ioc (L - 4 * R) (L - 4 * R + 4 * R) ×ˢ Ioc (L - 4 * R) (L - 4 * R + 4 * R) := by
  have hR0 : 0 < R := by rw [hR]; positivity
  have hL0 : 0 < L := by linarith
  have h1 : cutDist L ℓ p < R := by
    by_contra h
    exact hne (cornerCut_eq_zero hℓ (by rw [← hR]; exact not_lt.mp h))
  have h2 : (p.1 + p.2) / 2 * (L - (p.1 + p.2) / 2) / L < R := (le_max_left _ _).trans_lt h1
  rw [div_lt_iff₀ hL0] at h2
  set s := (p.1 + p.2) / 2 with hs
  obtain ⟨⟨hx0, hxL⟩, ⟨hy0, hyL⟩⟩ := hp
  have h3 : s < 2 * R ∨ L - 2 * R < s := by
    by_contra h
    push Not at h
    have h4 : 0 ≤ (s - 2 * R) * (L - 2 * R - s) := mul_nonneg (by linarith [h.1]) (by linarith [h.2])
    nlinarith
  rcases h3 with h3 | h3
  · left
    exact ⟨⟨hx0, by linarith⟩, ⟨hy0, by linarith⟩⟩
  · right
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The contribution of the corners to the localized energy is nonnegative. -/
theorem corner_energy_nonneg {u : ℝ × ℝ → ℝ} {K : NNReal} (hu : LipschitzWith K u) {L D A : ℝ}
    {n : ℕ} (hn : 0 < n) (hD : 0 < D) (hDL : 2 * D ≤ L) (hA : 0 ≤ A)
    (hAn : A * (D / n) ^ 2 ≤ 1 / 2)
    (hsupp : ∀ p ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L, u p ≠ 0 →
      p ∈ Ioc (0 : ℝ) (0 + D) ×ˢ Ioc (0 : ℝ) (0 + D) ∨
      p ∈ Ioc (L - D) (L - D + D) ×ˢ Ioc (L - D) (L - D + D))
    (h1 : ∀ i j : Fin n, ∫ x in (0 + i * (D / n))..(0 + i * (D / n) + D / n),
      ∫ y in (0 + j * (D / n))..(0 + j * (D / n) + D / n), u (x, y) = 0)
    (h2 : ∀ i j : Fin n, ∫ x in (L - D + i * (D / n))..(L - D + i * (D / n) + D / n),
      ∫ y in (L - D + j * (D / n))..(L - D + j * (D / n) + D / n), u (x, y) = 0) :
    0 ≤ ∫ p in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L,
      (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) - A * u p ^ 2) := by
  set C1 : Set (ℝ × ℝ) := Ioc (0 : ℝ) (0 + D) ×ˢ Ioc (0 : ℝ) (0 + D) with hC1
  set C2 : Set (ℝ × ℝ) := Ioc (L - D) (L - D + D) ×ˢ Ioc (L - D) (L - D + D) with hC2
  have hm1 : MeasurableSet C1 := measurableSet_Ioc.prod measurableSet_Ioc
  have hm2 : MeasurableSet C2 := measurableSet_Ioc.prod measurableSet_Ioc
  have hs1 : C1 ⊆ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := by
    rintro p ⟨hx, hy⟩
    exact ⟨⟨hx.1.le, by linarith [hx.2]⟩, ⟨hy.1.le, by linarith [hy.2]⟩⟩
  have hs2 : C2 ⊆ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := by
    rintro p ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hdisj : Disjoint C1 C2 := by
    rw [Set.disjoint_left]
    rintro p ⟨hx, -⟩ ⟨hx', -⟩
    linarith [hx.2, hx'.1]
  have hi1 := integrableOn_grad_sq hu L
  have hi2 : IntegrableOn (fun p => A * u p ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :=
    (continuous_const.mul (hu.continuous.pow 2)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn (fun p => 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) -
      A * u p ^ 2) (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := hi1.sub hi2
  have hsub : ∀ S, S ⊆ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L →
      ∫ p in S, (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) - A * u p ^ 2) =
        (∫ p in S, 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2)) -
          A * ∫ p in S, u p ^ 2 := by
    intro S hS
    have h0 : ∫ p in S, A * u p ^ 2 = A * ∫ p in S, u p ^ 2 := integral_const_mul _ _
    rw [integral_sub (hi1.mono_set hS) (hi2.mono_set hS), h0]
  have h3 : 0 ≤ ∫ p in C1,
      (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) - A * u p ^ 2) := by
    rw [hsub C1 hs1, sub_nonneg]
    exact cells_energy hu hn hD hA hAn h1
  have h4 : 0 ≤ ∫ p in C2,
      (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) - A * u p ^ 2) := by
    rw [hsub C2 hs2, sub_nonneg]
    exact cells_energy hu hn hD hA hAn h2
  have hun : C1 ∪ C2 ⊆ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := union_subset hs1 hs2
  have h5 : 0 ≤ ∫ p in (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) \ (C1 ∪ C2),
      (1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) - A * u p ^ 2) := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    have hQm : MeasurableSet (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) :=
      measurableSet_Icc.prod measurableSet_Icc
    have h6 := square_ae_eq L
    filter_upwards [ae_restrict_mem (hQm.diff (hm1.union hm2)), ae_restrict_of_ae h6] with p hp hp6
    have hp' : p ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L := by
      have h7 : (p ∈ Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L) = (p ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) := by
        simpa using hp6
      rw [h7]; exact hp.1
    have h8 : u p = 0 := by
      by_contra hne
      exact hp.2 (hsupp p hp' hne)
    have h9 : 0 ≤ 1 / 2 * (fderiv ℝ u p (1, 0) ^ 2 + fderiv ℝ u p (0, 1) ^ 2) := by positivity
    change (0 : ℝ) ≤ _
    rw [h8]
    linarith
  rw [← integral_inter_add_sdiff (s := Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L) (hm1.union hm2) hi,
    inter_eq_right.mpr hun, setIntegral_union hdisj hm2 (hi.mono_set hs1) (hi.mono_set hs2)]
  linarith

end IsingParticleCounting
