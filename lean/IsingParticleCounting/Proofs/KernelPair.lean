-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorScalar
public import Mathlib
public import IsingParticleCounting.Proofs.KernelCells

@[expose] public section

/-!
# The kernel of the row semigroup on an interval

An interval of length `L` is covered by at most `L + 2` unit squares. So the bound for ratios of probabilities applies to an interval at the
time `n / R` and the whole row at time zero, and it gives the kernel of the semigroup.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} {R : ℕ}

/-! ### Coverings, and the function `aU` -/

/-- The number of unit squares that cover an interval of length `L`. -/
noncomputable def coverNum (L : ℝ) : ℕ := ⌈L⌉₊ + 1

theorem coverNum_le {L : ℝ} (hL : 0 ≤ L) : (coverNum L : ℝ) ≤ L + 2 := by
  have := (Nat.ceil_lt_add_one hL).le
  unfold coverNum
  push_cast
  linarith

theorem coveredBy_rowSites (hR : 0 < R) (i j n : ℤ) :
    CoveredBy R (coverNum ((j - i : ℤ) / R)) (rowSites n (Finset.Ico i j) : Set Site) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine ⟨fun m => ((i : ℝ) / R + m + 1 / 2, (n : ℝ) / R), fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := mem_rowSites.1 (Finset.mem_coe.1 hx)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hx1
  have h3 : (0 : ℝ) ≤ ((x.1 - i : ℤ) : ℝ) / R := div_nonneg (by exact_mod_cast sub_nonneg.2 h1) hR'.le
  have h4 : ((x.1 - i : ℤ) : ℝ) / R ≤ ((j - i : ℤ) : ℝ) / R :=
    div_le_div_of_nonneg_right (by exact_mod_cast sub_le_sub_right h2.le i) hR'.le
  have h5 := Nat.floor_le h3
  have h6 := Nat.lt_floor_add_one (((x.1 - i : ℤ) : ℝ) / R)
  have h7 : ⌊((x.1 - i : ℤ) : ℝ) / R⌋₊ < coverNum ((j - i : ℤ) / R) := by
    unfold coverNum
    exact Nat.lt_succ_of_le ((Nat.floor_le_floor h4).trans (Nat.floor_le_ceil _))
  refine ⟨⟨_, h7⟩, ?_, by simp [hx2]⟩
  have h8 : ((x.1 - i : ℤ) : ℝ) / R = (x.1 : ℝ) / R - (i : ℝ) / R := by push_cast; ring
  simp only
  rw [abs_le]
  constructor <;> linarith

theorem CoveredBy.mono {p : ℕ} {U V : Set Site} (h : CoveredBy R p V) (hUV : U ⊆ V) : CoveredBy R p U := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x hx => hc x (hUV hx)⟩

theorem CoveredBy.union {p q : ℕ} {U V : Set Site} (hU : CoveredBy R p U) (hV : CoveredBy R q V) : CoveredBy R (p + q) (U ∪ V) := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨e, he⟩ := hV
  refine ⟨Fin.append c e, fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨m, hm⟩ := hc x hx
    exact ⟨Fin.castAdd q m, by rwa [Fin.append_left]⟩
  · obtain ⟨m, hm⟩ := he x hx
    exact ⟨Fin.natAdd p m, by rwa [Fin.append_right]⟩

theorem aU_le_three_mul (hu : 0 < u) {p L : ℝ} (hL : 0 ≤ L) (hp : 0 ≤ p) (h : p ≤ 2 * (L + 2)) : aU u p ≤ 3 * aU u L := by
  have h1 : 0 ≤ u ^ (-(21 / 20 : ℝ)) := Real.rpow_nonneg hu.le _
  have h2 : Real.log (2 + p) ≤ Real.log ((2 + L) ^ 3) := Real.log_le_log (by linarith) (by nlinarith [mul_nonneg hL hL, mul_nonneg hL (mul_nonneg hL hL)])
  rw [Real.log_pow] at h2
  push_cast at h2
  unfold aU
  linarith

/-! ### An interval at the time `n` and the whole row at time zero -/

theorem measurable_rowAt_spinAlg (n : ℤ) : @Measurable _ _ (spinAlg {x : Site | x.2 = n}) _ (rowAt n) := by
  refine @measurable_pi_iff _ _ _ (spinAlg {x : Site | x.2 = n}) _ _ |>.2 fun i => ?_
  have h1 : MeasurableSpace.comap (fun σ : Config => σ (i, n)) ⊤ ≤ spinAlg {x : Site | x.2 = n} :=
    le_iSup₂ (f := fun (x : Site) (_ : x ∈ {x : Site | x.2 = n}) => MeasurableSpace.comap (fun σ : Config => σ x) ⊤) (i, n) rfl
  exact fun s hs => h1 _ ⟨s, trivial, rfl⟩

theorem siteDist_ge_time (R : ℕ) (x y : Site) : (|x.2 - y.2| : ℤ) / (R : ℝ) ≤ siteDist R x y :=
  div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (Nat.cast_nonneg R)

theorem siteDist_ge_space (R : ℕ) (x y : Site) : (|x.1 - y.1| : ℤ) / (R : ℝ) ≤ siteDist R x y :=
  div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (Nat.cast_nonneg R)

theorem mul_exp_neg_le_one {C₁ c₁ C d : ℝ} (hc₁ : 0 < c₁) (hC : C₁ ≤ c₁ * C) (hd : C ≤ d) : C₁ * Real.exp (-c₁ * d) ≤ 1 := by
  have h1 := Real.add_one_le_exp (c₁ * d)
  have h2 : c₁ * C ≤ c₁ * d := mul_le_mul_of_nonneg_left hd hc₁.le
  have h3 : Real.exp (-c₁ * d) * Real.exp (c₁ * d) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-c₁ * d)
  nlinarith

theorem le_mul_aU (hu : 0 < u) (hu1 : u ≤ 1) {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) : C ≤ C * aU u L :=
  le_mul_of_one_le_right hC (one_le_aU hu hu1 hL)

theorem length_nonneg {i j : ℤ} (hij : i ≤ j) (R : ℕ) : (0 : ℝ) ≤ ((j - i : ℤ) : ℝ) / R :=
  div_nonneg (by exact_mod_cast sub_nonneg.2 hij) (Nat.cast_nonneg R)

/-- The bound for ratios, for an interval at the time `n / R ≥ C a_u(L)` and the row at time zero. -/
theorem pairBound_of_ratio {C₁ c₁ C : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hR : 0 < R) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC : 3 * C₁ ≤ C)
    (hC' : C₁ ≤ c₁ * C) (hr : RatioMixing C₁ c₁ u R) {i j : ℤ} (hij : i ≤ j) {n : ℕ}
    (hn : C * aU u ((j - i : ℤ) / R) ≤ (n : ℝ) / R) : PairBound u R n (Finset.Ico i j) := by
  intro ξ A hA
  have hL := length_nonneg hij R
  have h1 := hr _ (rowSites n (Finset.Ico i j)) {x : Site | x.2 = 0} ((n : ℝ) / R) (coveredBy_rowSites hR i j n) ?_ ?_ (allRows ξ)
    (rowAt 0 ⁻¹' A) (measurable_rowAt_spinAlg 0 hA)
  · rw [← rowAt_preimage_cyl, ← cellPr_eq hu.le, Set.inter_comm] at h1
    have h2 : (law u R).real (rowAt 0 ⁻¹' A) = (rowLaw u R).real A := by
      rw [measureReal_def, measureReal_def, (measurePreserving_rowAt hu.le R 0).measure_preimage hA.nullMeasurableSet]
    rw [h2] at h1
    have h3 := mul_exp_neg_le_one (C := C) hc₁ hC' ((le_mul_aU hu hu1 (by linarith) hL).trans hn)
    have h4 : 0 ≤ cellPr u R (Finset.Ico i j) ξ * (rowLaw u R).real A := mul_nonneg (cellPr_pos hu.le R _ _).le measureReal_nonneg
    have h5 := mul_le_mul_of_nonneg_right h3 h4
    have h6 := (abs_le.1 h1).2
    linarith
  · refine le_trans ?_ hn
    have h2 := aU_le_three_mul hu hL (Nat.cast_nonneg _) ((coverNum_le hL).trans (by linarith))
    have h3 := one_le_aU hu hu1 hL
    nlinarith
  · intro x hx y hy
    have h2 := siteDist_ge_time R x y
    rw [(mem_rowSites.1 hx).2, show y.2 = 0 from hy] at h2
    simpa using h2

/-! ### The kernel -/

theorem coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → RowSpace u R) :
    ∀ᵐ x ∂(rowLaw u R), (∑ i ∈ s, c i • v i : RowSpace u R) x = ∑ i ∈ s, c i * v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (rowLaw u R)] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [ih, Lp.coeFn_add (c a • v a) (∑ i ∈ s, c i • v i), Lp.coeFn_smul (c a) (v a)] with x h1 h2 h3
    rw [h2, Pi.add_apply, h1, h3, Finset.sum_insert ha, Pi.smul_apply, smul_eq_mul]

/-- The kernel of the semigroup on the functions of the spins on `I`. -/
theorem exists_kernel (hu : 0 ≤ u) (R n : ℕ) (I : Finset ℤ) (hP : PairBound u R n I) :
    ∃ k : (ℤ → Bool) × (ℤ → Bool) → ℝ, Measurable k ∧ (∀ p, 0 ≤ k p ∧ k p ≤ 2) ∧
      ∀ f : RowSpace u R, ∀ᵐ x ∂(rowLaw u R),
        (transfer u R n (rowExp u R I f)) x = ∫ z, (k (x, z) : ℂ) * f z ∂(rowLaw u R) := by
  classical
  have := isProbabilityMeasure_rowLaw hu R
  choose k hkm hk hker using fun η : I → Bool => exists_cellKernel hu R n I hP (extendOff I η)
  let K : (ℤ → Bool) × (ℤ → Bool) → ℝ := fun p => ∑ η : I → Bool, (cyl I (extendOff I η)).indicator (fun _ => (1 : ℝ)) p.2 * k η p.1
  have hK : ∀ x z, K (x, z) = k (fun i => z i) x := fun x z => by
    simp only [K]
    rw [Finset.sum_eq_single fun i : I => z i]
    · rw [Set.indicator_of_mem (mem_cyl_extendOff.2 rfl), one_mul]
    · intro η _ hη
      rw [Set.indicator_of_notMem fun h => hη (mem_cyl_extendOff.1 h).symm, zero_mul]
    · simp
  refine ⟨K, ?_, fun p => by rw [show p = (p.1, p.2) from rfl, hK]; exact hk _ _, fun f => ?_⟩
  · refine Finset.measurable_sum _ fun η _ => ?_
    exact ((measurable_const.indicator (measurableSet_cyl I _)).comp measurable_snd).mul ((hkm η).comp measurable_fst)
  have hf : Integrable (fun z => f z) (rowLaw u R) := (Lp.memLp f).integrable one_le_two
  have hrhs : ∀ x, ∫ z, (K (x, z) : ℂ) * f z ∂(rowLaw u R) = ∑ η : I → Bool, (k η x : ℂ) * ⟪cellOne u R I (extendOff I η), f⟫_ℂ := fun x => by
    have h1 : ∀ z, (K (x, z) : ℂ) * f z = ∑ η : I → Bool, (k η x : ℂ) * (cyl I (extendOff I η)).indicator (fun z => f z) z := fun z => by
      simp only [K]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun η _ => ?_
      by_cases hz : z ∈ cyl I (extendOff I η) <;> simp [hz]
    simp only [h1]
    rw [integral_finsetSum _ fun η _ => (hf.indicator (measurableSet_cyl I _)).const_mul _]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [integral_const_mul, integral_indicator (measurableSet_cyl I _), inner_cellOne hu]
  simp only [hrhs]
  rw [rowExp_eq_sum_cellOne hu, map_sum]
  simp only [map_smul]
  filter_upwards [coeFn_sum_smul Finset.univ (fun η : I → Bool => ⟪cellOne u R I (extendOff I η), f⟫_ℂ / (cellPr u R I (extendOff I η) : ℂ))
    (fun η => transfer u R n (cellOne u R I (extendOff I η))), eventually_all.2 hker] with x h1 h2
  rw [h1]
  refine Finset.sum_congr rfl fun η _ => ?_
  have h3 : (cellPr u R I (extendOff I η) : ℂ) ≠ 0 := by exact_mod_cast (cellPr_pos hu R I _).ne'
  rw [h2 η]
  push_cast
  field_simp

/-- **Part (ii), the kernel.** -/
theorem kernelBound_of_ratio {C₁ c₁ C : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hR : 0 < R) (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hC : 3 * C₁ ≤ C)
    (hC' : C₁ ≤ c₁ * C) (hr : RatioMixing C₁ c₁ u R) : KernelBound C u R := fun _ _ n hij hn => by
  have h1 := exists_kernel hu.le R n _ (pairBound_of_ratio hu hu1 hR hC₁ hc₁ hC hC' hr hij hn)
  exact h1

end IsingParticleCounting
