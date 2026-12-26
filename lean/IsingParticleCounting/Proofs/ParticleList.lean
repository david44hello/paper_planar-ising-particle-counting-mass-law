-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.ParticleWaves

@[expose] public section

/-!
# The particles below an energy as a finite list

The density of momentum states below `a` is a finite sum over particles that are orthogonal to each other, and the wave functions of these
particles can be translated by multiples of a step that is a fraction with an odd denominator.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ}

/-- There are as many orthogonal particles of the mass `m` as the multiplicity says. (If there were no largest number, the multiplicity
would be zero by convention.) -/
theorem ScalingTheory.hasParticles_mult (T : ScalingTheory u) (m : ℝ) : T.HasParticles m (T.mult m) := by
  have h0 : T.HasParticles m 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  by_cases h : BddAbove {n | T.HasParticles m n}
  · exact Nat.sSup_mem ⟨0, h0⟩ h
  · have : T.mult m = 0 := by
      unfold ScalingTheory.mult
      rw [csSup_of_not_bddAbove h, Nat.sSup_def ⟨0, fun _ ha => absurd ha (Set.notMem_empty _)⟩]
      simp
    rw [this]
    exact h0

theorem ScalingTheory.E_empty (T : ScalingTheory u) (ψ : T.H) : T.E ∅ ψ = 0 := by
  have h1 : ⟪T.E ∅ ψ, T.E ∅ ψ⟫_ℂ = 0 := by
    rw [T.E_symm ∅ MeasurableSet.empty, ← T.E_inter ∅ ∅ MeasurableSet.empty MeasurableSet.empty, Set.inter_empty,
      ← T.spec_E ∅ MeasurableSet.empty]
    simp
  exact inner_self_eq_zero.1 h1

theorem measurable_massOf : Measurable massOf := by
  unfold massOf
  fun_prop

/-- States of different masses are orthogonal. -/
theorem ScalingTheory.massSpace_orthogonal (T : ScalingTheory u) {m m' : ℝ} (h : m ≠ m') : T.massSpace {m} ⟂ T.massSpace {m'} := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨ψ, rfl⟩ _ ⟨φ, rfl⟩
  have hm : ∀ m : ℝ, MeasurableSet {k | massOf k ∈ ({m} : Set ℝ)} := fun m => measurable_massOf (measurableSet_singleton m)
  have h1 : {k | massOf k ∈ ({m} : Set ℝ)} ∩ {k | massOf k ∈ ({m'} : Set ℝ)} = ∅ := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 => h (h1.symm.trans h2)
  change ⟪T.E _ ψ, T.E _ φ⟫_ℂ = 0
  rw [T.E_symm _ (hm m), ← T.E_inter _ _ (hm m) (hm m'), h1, T.E_empty, inner_zero_right]

/-- The density below `a` as a sum over a finite list of orthogonal particles. -/
theorem ScalingTheory.exists_particle_list (T : ScalingTheory u) (a : ℝ) :
    ∃ (n : ℕ) (m : Fin n → ℝ) (W : Fin n → Submodule ℂ T.H), (∀ j, 0 < m j ∧ m j < a ∧ T.IsParticle (m j) (W j)) ∧
      (∀ i j, i ≠ j → W i ⟂ W j) ∧ T.density a = Real.pi⁻¹ * ∑ j, Real.sqrt (a ^ 2 - m j ^ 2) := by
  classical
  set g : ℝ → ℝ := fun m => (T.mult m : ℝ) * Real.sqrt (a ^ 2 - m ^ 2) with hg
  by_cases hfin : (T.masses ∩ Set.Iio a ∩ Function.support g).Finite
  · have hP := fun m : ℝ => T.hasParticles_mult m
    choose W hW hWo using hP
    set J := Σ m : hfin.toFinset, Fin (T.mult m) with hJ
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    have hJo : ∀ x y : J, x ≠ y → W x.1 x.2 ⟂ W y.1 y.2 := by
      rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h1
      by_cases h2 : (x1 : ℝ) = y1
      · obtain rfl : x1 = y1 := Subtype.ext h2
        exact hWo x1 x2 y2 fun h => h1 (congrArg (Sigma.mk x1) h)
      · exact (T.massSpace_orthogonal h2).mono (hW _ _).le (hW _ _).le
    refine ⟨Fintype.card J, fun j => (e j).1, fun j => W (e j).1 (e j).2, fun j => ?_, fun i j hij => ?_, ?_⟩
    · have h1 := (hfin.mem_toFinset.1 (e j).1.2).1
      exact ⟨h1.1.1, h1.2, hW _ _⟩
    · exact hJo _ _ fun h => hij (e.injective h)
    · unfold ScalingTheory.density
      congr 1
      rw [finsum_mem_eq_sum g hfin, Equiv.sum_comp e fun x : J => Real.sqrt (a ^ 2 - (x.1 : ℝ) ^ 2), Fintype.sum_sigma,
        ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [hg]
  · refine ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
    unfold ScalingTheory.density
    have h1 : ∑ᶠ m ∈ T.masses ∩ Set.Iio a, g m = 0 := finsum_mem_eq_zero_of_infinite hfin
    rw [h1]
    simp

/-! ### The steps -/

/-- For large `N` there is a fraction `c / N` a little larger than `π / x`. -/
theorem eventually_exists_step {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∃ c : ℕ, 0 < c ∧ Real.pi / (c / N) < x ∧ x - η ≤ Real.pi / (c / N) := by
  filter_upwards [eventually_ge_atTop (⌈x ^ 2 / (Real.pi * η)⌉₊ + 1)] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hN1 : x ^ 2 / (Real.pi * η) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
  have hpi := Real.pi_pos
  rw [div_le_iff₀ (by positivity)] at hN1
  refine ⟨⌊Real.pi * N / x⌋₊ + 1, Nat.succ_pos _, ?_, ?_⟩
  · have h1 := Nat.lt_floor_add_one (Real.pi * N / x)
    rw [div_lt_iff₀ hx] at h1
    push_cast
    rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  · have h1 := Nat.floor_le (show 0 ≤ Real.pi * N / x by positivity)
    rw [le_div_iff₀ hx] at h1
    push_cast
    rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    set f : ℝ := (⌊Real.pi * N / x⌋₊ : ℝ)
    have hf : Real.pi * N < (f + 1) * x := by
      have := Nat.lt_floor_add_one (Real.pi * N / x)
      rwa [div_lt_iff₀ hx] at this
    -- `(x - η) (f + 1) ≤ π N`, because `x f ≤ π N`, `x² ≤ π η N ≤ η x (f + 1)`
    have h2 : x ^ 2 ≤ η * ((f + 1) * x) := by nlinarith
    have h3 : x ≤ η * (f + 1) := by
      have h4 : x * x ≤ η * (f + 1) * x := by nlinarith
      exact le_of_mul_le_mul_right h4 hx
    nlinarith

/-- One odd denominator for finitely many steps. -/
theorem exists_common_steps {n : ℕ} (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (c : Fin n → ℕ), Odd N ∧ ∀ j, 0 < c j ∧ Real.pi / (c j / N) < x j ∧ x j - η ≤ Real.pi / (c j / N) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_all.2 fun j => eventually_exists_step (hx j) hη)
  choose c hc using hN₀ (2 * N₀ + 1) (by omega)
  exact ⟨2 * N₀ + 1, c, ⟨N₀, rfl⟩, hc⟩

/-- The scales that are odd multiples of `N`. -/
def oddMultiples (N : ℕ) : Filter ℕ := Filter.map (fun k => N * (2 * k + 1)) atTop

instance (N : ℕ) : (oddMultiples N).NeBot := Filter.map_neBot

theorem oddMultiples_le {N : ℕ} (hN : Odd N) : oddMultiples N ≤ atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have := hN.pos
  simp only [id]
  nlinarith

theorem eventually_oddMultiples {N : ℕ} (hN : Odd N) : ∀ᶠ R in oddMultiples N, Odd R ∧ N ∣ R :=
  Filter.eventually_map.2 (Eventually.of_forall fun k => ⟨hN.mul ⟨k, rfl⟩, Dvd.intro _ rfl⟩)

end IsingParticleCounting
