-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.Saturation

@[expose] public section

/-!
# Identifying every fixed mass

From the density bound at the scaled energies `μ + b u^(2/3)` and the known upper bounds to the limit of every fixed mass, the
simplicity of every initial segment, and the counts in intervals.
-/

namespace IsingParticleCounting

open Finset MeasureTheory Filter Topology
open scoped InnerProductSpace

section OneTheory
variable {u : ℝ} {T : ScalingTheory u} (h : IsolatedMasses T)

theorem HasParticles.zero (T : ScalingTheory u) (m : ℝ) : T.HasParticles m 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem HasParticles.mono {m : ℝ} {n k : ℕ} (hk : k ≤ n) (hn : T.HasParticles m n) : T.HasParticles m k := by
  obtain ⟨W, h1, h2⟩ := hn
  exact ⟨fun i => W (Fin.castLE hk i), fun i => h1 _, fun i j hij => h2 _ _ fun he => hij (Fin.castLE_injective hk he)⟩

include h

theorem hasParticles_mult {m : ℝ} (h0 : 0 < m) (h2 : m ≤ 2 * mu) : T.HasParticles m (T.mult m) := by
  obtain ⟨N, hN⟩ := h.mult_finite m h0 h2
  exact Nat.sSup_mem ⟨0, HasParticles.zero T m⟩ (show BddAbove {n | T.HasParticles m n} from ⟨N, fun n (hn : T.HasParticles m n) => hN n hn⟩)

theorem le_mult {m : ℝ} (h0 : 0 < m) (h2 : m ≤ 2 * mu) {n : ℕ} (hn : T.HasParticles m n) : n ≤ T.mult m := by
  obtain ⟨N, hN⟩ := h.mult_finite m h0 h2
  exact le_csSup (show BddAbove {n | T.HasParticles m n} from ⟨N, fun n (hn : T.HasParticles m n) => hN n hn⟩) hn

theorem one_le_mult {m : ℝ} (hm : m ∈ T.masses) : 1 ≤ T.mult m := le_mult h hm.1 hm.2.1.le hm.2.2

omit h in
/-- The vacuum is orthogonal to the states of positive mass. -/
theorem vac_mem_massSpace (T : ScalingTheory u) : ∀ m : ℝ, 0 < m → ∀ ψ ∈ T.massSpace {m}, ⟪T.vac, ψ⟫_ℂ = 0 := by
  intro m hm ψ hψ
  obtain ⟨φ, rfl⟩ := hψ
  have hmeas : MeasurableSet {k : Vec | massOf k ∈ ({m} : Set ℝ)} := by
    have : Measurable massOf := by unfold massOf; fun_prop
    exact this (measurableSet_singleton m)
  have hheat : ∀ t, 0 ≤ t → ∫ k, Real.exp (-(t * k.2)) ∂(T.spec T.vac) = 1 := by
    intro t ht
    have hpoly : PolyGrowth (d := 0) fun _ => (1 : ℂ) := ⟨continuous_const, 1, 0, fun x => by simp⟩
    have h1 := T.heat_locVec t 0 (fun i => i.elim0) (fun _ => 1) ht (fun i => i.elim0) hpoly
    rw [T.locVec_one, T.locVec_one] at h1
    have h2 := T.spec_heat T.vac t ht
    rw [h1, inner_self_eq_norm_sq_to_K, T.vac_norm] at h2
    norm_num at h2
    exact_mod_cast h2.symm
  have hzero : T.spec T.vac {k | massOf k ∈ ({m} : Set ℝ)} = 0 := by
    have := T.spec_finite T.vac
    have hcone : ∀ᵐ k ∂(T.spec T.vac), 0 ≤ k.2 ∧ k.1 ^ 2 ≤ k.2 ^ 2 := by
      rw [ae_iff]; exact T.spec_cone T.vac
    have hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun k : Vec => Real.exp (-(t * k.2))) (T.spec T.vac) := by
      intro t ht
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hcone] with k hk
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht hk.1])
    have hdiff : ∫ k, (Real.exp (-(0 * k.2)) - Real.exp (-(1 * k.2))) ∂(T.spec T.vac) = 0 := by
      rw [integral_sub (hint 0 le_rfl) (hint 1 zero_le_one), hheat 0 le_rfl, hheat 1 zero_le_one, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae (by
      filter_upwards [hcone] with k hk
      simp only [Pi.zero_apply, zero_mul, neg_zero, Real.exp_zero, one_mul]
      refine sub_nonneg.mpr ?_
      exact Real.exp_le_one_iff.mpr (by linarith [hk.1])) ((hint 0 le_rfl).sub (hint 1 zero_le_one))).mp hdiff
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae, hcone] with k h1 h2 h3
    simp only [Pi.zero_apply, zero_mul, neg_zero, Real.exp_zero, one_mul] at h1
    have h1' : 1 - Real.exp (-k.2) = 0 := h1
    have h4 : k.2 = 0 := by
      have : Real.exp (-k.2) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      linarith [Real.exp_injective this]
    have h5 : massOf k = 0 := by
      unfold massOf
      rw [h4]
      exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg k.1])
    have h6 : massOf k = m := h3
    linarith
  have hE : T.E {k | massOf k ∈ ({m} : Set ℝ)} T.vac = 0 := by
    have h1 := T.spec_E _ hmeas T.vac
    rw [Measure.real, hzero, ENNReal.toReal_zero, Complex.ofReal_zero] at h1
    have h2 : ⟪T.E {k | massOf k ∈ ({m} : Set ℝ)} T.vac, T.E {k | massOf k ∈ ({m} : Set ℝ)} T.vac⟫_ℂ = 0 := by
      rw [T.E_symm _ hmeas, ← T.E_inter _ _ hmeas hmeas, Set.inter_self, ← h1]
    exact inner_self_eq_zero.mp h2
  change ⟪T.vac, T.E {k | massOf k ∈ ({m} : Set ℝ)} φ⟫_ℂ = 0
  rw [← T.E_symm _ hmeas, hE, inner_zero_left]

omit h in
theorem particle_ne {m : ℝ} (hm : m ∈ T.masses) : ∃ ψ : T.H, ⟪T.vac, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 ∧ ψ ∈ T.massSpace {m} := by
  obtain ⟨W, hW, -⟩ := hm.2.2
  obtain ⟨ψ, hψ, hne⟩ := (Submodule.ne_bot_iff _).mp (hW 0).ne_bot
  exact ⟨ψ, vac_mem_massSpace T m hm.1 ψ ((hW 0).le hψ), hne, (hW 0).le hψ⟩

theorem masses_finite : T.masses.Finite :=
  h.finite.subset fun m hm => ⟨hm.1.le, hm.2.1.le, particle_ne hm⟩

theorem mu_lt_of_mem {m : ℝ} (hm : m ∈ T.masses) : mu < m := by
  by_contra hcon
  obtain ⟨ψ, h1, h2, h3⟩ := particle_ne hm
  exact h2 (h.above m hm.1.le (not_lt.mp hcon) ψ h1 h3)

/-- Counts are sums over the finite set of masses. -/
theorem count_eq (A : Set ℝ) [DecidablePred (· ∈ A)] :
    T.count A = ∑ m ∈ (masses_finite h).toFinset with m ∈ A, T.mult m := by
  have hs : T.masses ∩ A = ((masses_finite h).toFinset.filter (· ∈ A) : Finset ℝ) := by
    ext m; simp
  rw [ScalingTheory.count, hs, finsum_mem_coe_finset]

theorem count_Iic (x : ℝ) : T.count (Set.Iic x) = cumul (masses_finite h).toFinset T.mult x := by
  classical
  rw [count_eq h]
  rfl

theorem count_total : T.count (Set.Iio (2 * mu)) = ∑ m ∈ (masses_finite h).toFinset, T.mult m := by
  classical
  rw [count_eq h, filter_true_of_mem]
  intro m hm
  exact ((masses_finite h).mem_toFinset.mp hm).2.1

theorem nthMass_eq (j : ℕ) : T.nthMass j = nthEntry (masses_finite h).toFinset T.mult j := by
  unfold ScalingTheory.nthMass nthEntry
  congr 1
  ext m
  change m ∈ T.masses ∧ j ≤ T.count (Set.Iic m) ↔ m ∈ (masses_finite h).toFinset ∧ j ≤ cumul (masses_finite h).toFinset T.mult m
  rw [(masses_finite h).mem_toFinset, count_Iic h]

/-- The density is a sum over the list of masses. -/
theorem density_eq {a : ℝ} (ha : 0 ≤ a) : T.density a = Real.pi⁻¹ *
    ∑ j ∈ Icc 1 (T.count (Set.Iio (2 * mu))), Real.sqrt (a ^ 2 - T.nthMass j ^ 2) := by
  classical
  have h1 : ∑ j ∈ Icc 1 (T.count (Set.Iio (2 * mu))), Real.sqrt (a ^ 2 - T.nthMass j ^ 2) =
      ∑ m ∈ (masses_finite h).toFinset, T.mult m • Real.sqrt (a ^ 2 - m ^ 2) := by
    rw [count_total h, ← sum_nthEntry (fun m => Real.sqrt (a ^ 2 - m ^ 2))]
    exact sum_congr rfl fun j _ => by rw [nthMass_eq h]
  rw [ScalingTheory.density, h1]
  congr 1
  have h2 : T.masses ∩ Set.Iio a = ((masses_finite h).toFinset.filter (· < a) : Finset ℝ) := by
    ext m; simp
  rw [h2, finsum_mem_coe_finset, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  split_ifs with hlt
  · rw [nsmul_eq_mul]
  · have hm0 := ((masses_finite h).mem_toFinset.mp hm).1
    rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), smul_zero]

/-- The count in a set is the number of list entries in it. -/
theorem count_eq_card (A : Set ℝ) [DecidablePred (· ∈ A)] :
    T.count A = #{j ∈ Icc 1 (T.count (Set.Iio (2 * mu))) | T.nthMass j ∈ A} := by
  classical
  rw [card_filter]
  have h1 := sum_nthEntry (M := (masses_finite h).toFinset) (w := T.mult) (fun m => if m ∈ A then 1 else 0)
  rw [← count_total h] at h1
  rw [sum_congr rfl (g := fun j => if nthEntry (masses_finite h).toFinset T.mult j ∈ A then 1 else 0)
    fun j _ => by rw [nthMass_eq h], h1, count_eq h, sum_filter]
  exact sum_congr rfl fun m _ => by split_ifs <;> simp

theorem nthMass_mem {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.count (Set.Iio (2 * mu))) : T.nthMass j ∈ T.masses := by
  rw [nthMass_eq h]
  rw [count_total h] at h2
  exact (masses_finite h).mem_toFinset.mp (nthEntry_mem h1 h2).1

theorem nthMass_mono {i j : ℕ} (hij : i ≤ j) (hi : 1 ≤ i) (h2 : j ≤ T.count (Set.Iio (2 * mu))) :
    T.nthMass i ≤ T.nthMass j := by
  rw [nthMass_eq h, nthMass_eq h]
  rw [count_total h] at h2
  exact nthEntry_mono hij hi h2

theorem mult_nthMass {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.count (Set.Iio (2 * mu))) :
    T.mult (T.nthMass j) = #{i ∈ Icc 1 (T.count (Set.Iio (2 * mu))) | T.nthMass i = T.nthMass j} := by
  have hm := (masses_finite h).mem_toFinset.mpr (nthMass_mem h h1 h2)
  rw [← card_nthEntry_eq (w := T.mult) hm, count_total h]
  congr 1
  ext i
  simp only [nthMass_eq h]

end OneTheory

/-- One term of the density at a scaled energy is at least its leading value. -/
theorem sqrt_term {u b s : ℝ} (hu : 0 < u) (hb : 0 < b) (hs : 0 < s) :
    2 * Real.sqrt kappa * Real.sqrt (max (b - s) 0) ≤
      u ^ (-(1 / 3 : ℝ)) * Real.sqrt ((mu + b * u ^ (2 / 3 : ℝ)) ^ 2 - (mu + s * u ^ (2 / 3 : ℝ)) ^ 2) := by
  have he : 0 < u ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
  rcases le_or_gt b s with hbs | hbs
  · rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
    positivity
  rw [max_eq_left (by linarith)]
  have h1 : u ^ (-(1 / 3 : ℝ)) = Real.sqrt (u ^ (-(2 / 3 : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]; norm_num
  have h2 : (2 : ℝ) * Real.sqrt kappa = Real.sqrt (4 * kappa) := by
    rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2, ← Real.sqrt_mul (by norm_num [kappa]), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h3 : u ^ (-(2 / 3 : ℝ)) * u ^ (2 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hu]; norm_num
  have h4 : u ^ (-(2 / 3 : ℝ)) * ((mu + b * u ^ (2 / 3 : ℝ)) ^ 2 - (mu + s * u ^ (2 / 3 : ℝ)) ^ 2) =
      (u ^ (-(2 / 3 : ℝ)) * u ^ (2 / 3 : ℝ)) * ((b - s) * (2 * mu + (b + s) * u ^ (2 / 3 : ℝ))) := by ring
  rw [h4, h3, one_mul, mu]
  have h5 : 0 ≤ (b - s) * ((b + s) * u ^ (2 / 3 : ℝ)) := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- The bound for the scaled density of momentum states at the energies `μ + b u^(2/3)`. -/
def DensityBound (T : ∀ u : PosField, ScalingTheory u) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ ε > 0, ∀ᶠ u : PosField in smallField,
    (u : ℝ) ^ (-(1 / 3 : ℝ)) * (T u).density (mu + b * (u : ℝ) ^ (2 / 3 : ℝ)) ≤
      2 * Real.sqrt kappa / Real.pi * ∑' j : ℕ, Real.sqrt (max (b - airyLevel (j + 1)) 0) + ε

theorem airyLevel_strictMono (hz : StrictMono airyZero) : StrictMono airyLevel := by
  have hM : 0 < M0 := by unfold M0; positivity
  have hc : 0 < (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) := by
    unfold kappa; positivity
  intro i j hij
  unfold airyLevel
  rw [mul_assoc, mul_assoc]
  exact mul_lt_mul_of_pos_right (hz hij) hc

theorem airyLevel_tendsto (hz : Tendsto airyZero atTop atTop) : Tendsto airyLevel atTop atTop := by
  have hM : 0 < M0 := by unfold M0; positivity
  have hc : 0 < (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ)) := by
    unfold kappa; positivity
  have : airyLevel = fun j => airyZero j * ((2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ))) := by
    funext j; unfold airyLevel; ring
  rw [this]
  exact hz.atTop_mul_const hc

section Family
variable {T : ∀ u : PosField, ScalingTheory u} (hN : WeakFieldMasses T) (hz : StrictMono airyZero)
  (hz' : Tendsto airyZero atTop atTop) (hd : DensityBound T)

include hN hz' hd in
/-- **The leading mass formula.** -/
theorem shift_tendsto (j : ℕ) :
    Tendsto (fun u : PosField => shift u ((T u).nthMass (j + 1))) smallField (𝓝 (airyLevel (j + 1))) := by
  have htop : Tendsto (fun j => airyLevel (j + 1)) atTop atTop := (airyLevel_tendsto hz').comp (tendsto_add_atTop_nat 1)
  refine saturation (s := fun j (u : PosField) => shift u ((T u).nthMass (j + 1))) htop
    (fun j ε hε => hN.upper (j + 1) (by omega) ε hε) ?_ j
  intro b hb J ε hε
  have hk : 0 < 2 * Real.sqrt kappa / Real.pi := by
    have : 0 < kappa := by norm_num [kappa]
    positivity
  have hJex : ∀ᶠ u : PosField in smallField, J ≤ (T u).count (Set.Iio (2 * mu)) := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · exact Eventually.of_forall fun u => by omega
    · exact hN.exists_nth J h0
  filter_upwards [hd b hb (2 * Real.sqrt kappa / Real.pi * ε) (by positivity), hJex] with u h1 h2
  have hu := u.2
  have he : 0 < (u : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hu _
  have hiso := hN.isolated u
  have hmu : 0 < mu := by norm_num [mu, kappa]
  rw [density_eq hiso (by positivity)] at h1
  set n := (T u).count (Set.Iio (2 * mu)) with hn
  have hsub : ∑ j ∈ range J, 2 * Real.sqrt kappa * Real.sqrt (max (b - shift u ((T u).nthMass (j + 1))) 0) ≤
      ∑ j ∈ Icc 1 n, (u : ℝ) ^ (-(1 / 3 : ℝ)) *
        Real.sqrt ((mu + b * (u : ℝ) ^ (2 / 3 : ℝ)) ^ 2 - (T u).nthMass j ^ 2) := by
    calc _ ≤ ∑ j ∈ range J, (u : ℝ) ^ (-(1 / 3 : ℝ)) *
          Real.sqrt ((mu + b * (u : ℝ) ^ (2 / 3 : ℝ)) ^ 2 - (T u).nthMass (j + 1) ^ 2) := by
          refine sum_le_sum fun j hj => ?_
          have hj' := mem_range.mp hj
          have hmem := nthMass_mem hiso (j := j + 1) (by omega) (by omega)
          have hs : 0 < shift u ((T u).nthMass (j + 1)) :=
            div_pos (sub_pos.mpr (mu_lt_of_mem hiso hmem)) he
          have hback : (T u).nthMass (j + 1) = mu + shift u ((T u).nthMass (j + 1)) * (u : ℝ) ^ (2 / 3 : ℝ) := by
            unfold shift; field_simp; ring
          have := sqrt_term hu hb hs
          rwa [← hback] at this
      _ = ∑ j ∈ Icc 1 J, (u : ℝ) ^ (-(1 / 3 : ℝ)) *
          Real.sqrt ((mu + b * (u : ℝ) ^ (2 / 3 : ℝ)) ^ 2 - (T u).nthMass j ^ 2) := by
          rw [range_eq_Ico, sum_Ico_add' (fun j => (u : ℝ) ^ (-(1 / 3 : ℝ)) *
            Real.sqrt ((mu + b * (u : ℝ) ^ (2 / 3 : ℝ)) ^ 2 - (T u).nthMass j ^ 2)) 0 J 1]
          rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h2) fun j _ _ => by positivity
  rw [← mul_sum, ← mul_sum] at hsub
  have hpi := Real.pi_pos
  have h3 : 2 * Real.sqrt kappa / Real.pi *
      ∑ j ∈ range J, Real.sqrt (max (b - shift u ((T u).nthMass (j + 1))) 0) ≤
      2 * Real.sqrt kappa / Real.pi * (∑' j : ℕ, Real.sqrt (max (b - airyLevel (j + 1)) 0) + ε) := by
    calc _ = Real.pi⁻¹ * (2 * Real.sqrt kappa *
          ∑ j ∈ range J, Real.sqrt (max (b - shift u ((T u).nthMass (j + 1))) 0)) := by ring
      _ ≤ Real.pi⁻¹ * _ := mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = _ := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hk

include hN hz hz' hd in
/-- **Simplicity of every fixed initial segment.** -/
theorem eventually_simple (J : ℕ) : ∀ᶠ u : PosField in smallField, J + 1 ≤ (T u).count (Set.Iio (2 * mu)) ∧
    ∀ j ∈ Icc 1 J, (T u).nthMass j < (T u).nthMass (j + 1) ∧ (T u).mult ((T u).nthMass j) = 1 := by
  have hsep : ∀ j ∈ Icc 1 J, ∀ᶠ u : PosField in smallField, (T u).nthMass j < (T u).nthMass (j + 1) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
    have h1 := shift_tendsto hN hz' hd i
    have h2 := shift_tendsto hN hz' hd (i + 1)
    have hlt : airyLevel (i + 1) < airyLevel (i + 1 + 1) := airyLevel_strictMono hz (by omega)
    filter_upwards [h1.eventually_lt h2 hlt] with u hu
    have he : 0 < (u : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos u.2 _
    unfold shift at hu
    have := (div_lt_div_iff_of_pos_right he).mp hu
    linarith
  filter_upwards [hN.exists_nth (J + 1) (by omega), (eventually_all_finset _).mpr hsep] with u hn hlt
  refine ⟨hn, fun j hj => ⟨hlt j hj, ?_⟩⟩
  have hiso := hN.isolated u
  obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
  rw [mult_nthMass hiso hj1 (by omega), card_eq_one]
  refine ⟨j, ?_⟩
  ext i
  simp only [mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨hi1, hi2⟩, he⟩
    rcases lt_trichotomy i j with hij | hij | hij
    · have h1 := nthMass_mono hiso (i := i + 1) (j := j) (by omega) (by omega) (by omega)
      have h2 := hlt i (mem_Icc.mpr ⟨hi1, by omega⟩)
      linarith
    · exact hij
    · have h1 := nthMass_mono hiso (i := j + 1) (j := i) (by omega) (by omega) hi2
      have h2 := hlt j hj
      linarith
  · rintro rfl
    exact ⟨⟨hj1, by omega⟩, rfl⟩

include hN hz' hd in
/-- **Counts in intervals whose endpoints avoid the levels.** -/
theorem eventually_count {a b : ℝ} (ha : ∀ j, 1 ≤ j → airyLevel j ≠ a) (hb : ∀ j, 1 ≤ j → airyLevel j ≠ b)
    {I : Set ℝ} (h1 : Set.Ioo a b ⊆ I) (h2 : I ⊆ Set.Icc a b) :
    ∀ᶠ u : PosField in smallField,
      (T u).count {m | shift u m ∈ I} = Set.ncard {j : ℕ | 1 ≤ j ∧ airyLevel j ∈ I} := by
  classical
  have htop : Tendsto (fun j => airyLevel (j + 1)) atTop atTop := (airyLevel_tendsto hz').comp (tendsto_add_atTop_nat 1)
  obtain ⟨J, hJ⟩ := levels_support htop b
  -- the interval and the open interval agree near each level
  have hloc : ∀ j ∈ Icc 1 (J + 1), ∀ᶠ u : PosField in smallField,
      (shift u ((T u).nthMass j) ∈ I ↔ airyLevel j ∈ I) ∧ (j = J + 1 → b < shift u ((T u).nthMass j)) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := (mem_Icc.mp hj).1; omega⟩
    have hlim := shift_tendsto hN hz' hd i
    have hA : ∀ᶠ u : PosField in smallField, (shift u ((T u).nthMass (i + 1)) ∈ I ↔ airyLevel (i + 1) ∈ I) := by
      by_cases hin : airyLevel (i + 1) ∈ Set.Ioo a b
      · filter_upwards [hlim.eventually (isOpen_Ioo.mem_nhds hin)] with u hu
        exact ⟨fun _ => h1 hin, fun _ => h1 hu⟩
      · have hout : airyLevel (i + 1) ∈ (Set.Icc a b)ᶜ := by
          intro hc
          exact hin ⟨lt_of_le_of_ne hc.1 (ha _ (by omega)).symm, lt_of_le_of_ne hc.2 (hb _ (by omega))⟩
        filter_upwards [hlim.eventually (isClosed_Icc.isOpen_compl.mem_nhds hout)] with u hu
        exact ⟨fun hc => absurd (h2 hc) hu, fun hc => absurd (h2 hc) hout⟩
    by_cases hij : i = J
    · subst hij
      filter_upwards [hA, hlim.eventually (lt_mem_nhds (hJ i le_rfl))] with u hu1 hu2
      exact ⟨hu1, fun _ => hu2⟩
    · filter_upwards [hA] with u hu
      exact ⟨hu, fun hc => absurd (by omega) hij⟩
  filter_upwards [(eventually_all_finset _).mpr hloc, hN.exists_nth (J + 1) (by omega)] with u hu hn
  have hiso := hN.isolated u
  have he : 0 < (u : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos u.2 _
  rw [count_eq_card hiso]
  have hset : {j : ℕ | 1 ≤ j ∧ airyLevel j ∈ I} = ((Icc 1 (J + 1)).filter fun j => airyLevel j ∈ I : Finset ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, coe_filter, mem_Icc]
    constructor
    · rintro ⟨hj1, hj2⟩
      refine ⟨⟨hj1, ?_⟩, hj2⟩
      by_contra hcon
      have := hJ (j - 1) (by omega)
      rw [Nat.sub_add_cancel hj1] at this
      exact absurd (h2 hj2).2 (not_le.mpr this)
    · rintro ⟨⟨hj1, -⟩, hj2⟩
      exact ⟨hj1, hj2⟩
  rw [hset, Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hj1, hj2⟩, hj3⟩
    by_cases hjJ : j ≤ J + 1
    · exact ⟨⟨hj1, hjJ⟩, ((hu j (mem_Icc.mpr ⟨hj1, hjJ⟩)).1).mp hj3⟩
    · exfalso
      have hbig := (hu (J + 1) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).2 rfl
      have hmono := nthMass_mono hiso (i := J + 1) (j := j) (by omega) (by omega) hj2
      have hle : shift u ((T u).nthMass (J + 1)) ≤ shift u ((T u).nthMass j) :=
        div_le_div_of_nonneg_right (by linarith) he.le
      linarith [(h2 hj3).2]
  · rintro ⟨⟨hj1, hj2⟩, hj3⟩
    exact ⟨⟨hj1, by omega⟩, ((hu j (mem_Icc.mpr ⟨hj1, hj2⟩)).1).mpr hj3⟩

end Family

end IsingParticleCounting
