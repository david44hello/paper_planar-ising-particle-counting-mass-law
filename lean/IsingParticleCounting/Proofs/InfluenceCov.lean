-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Field
public import IsingParticleCounting.External.FoundationA.Association

@[expose] public section

/-!
# The influence of a boundary field and its sign

On a finite graph with nonnegative couplings `J` let `k, b ≥ 0` be fields. The covariance of two spins is smaller in the field `k + b`
than in the field `k - b` (`spinCov_add_le_sub`). This is a form of an inequality of Lebowitz. The proof uses four independent copies,
two of them in each field, and an orthogonal change of the four spins at each site.
-/

open Finset

namespace LatticeGibbs.GHS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The product of the weights of four copies, the copies `0, 2` in the field `k + b` and `1, 3` in the field `k - b`. -/
noncomputable def mixedWeight (J : V → V → ℝ) (k b : V → ℝ) (σ : V → Fin 4 → Bool) : ℝ :=
  ∏ i, weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] i) fun v => σ v i

theorem mixedWeight_positive (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k b : V → ℝ) (hk : ∀ v, 0 ≤ k v) (hb : ∀ v, 0 ≤ b v) :
    RotPositive (mixedWeight J k b) := by
  classical
  let c : (((V × V) × Fin 4) ⊕ (V ⊕ V)) → ℝ :=
    Sum.elim (fun p => J p.1.1 p.1.2 / 2) (Sum.elim (fun v => 2 * k v) fun v => 2 * b v)
  let a : (((V × V) × Fin 4) ⊕ (V ⊕ V)) → V → Fin 4 → ℕ :=
    Sum.elim (fun p => Pi.single p.1.1 (Pi.single p.2 1) + Pi.single p.1.2 (Pi.single p.2 1))
      (Sum.elim (fun v => Pi.single v (Pi.single 0 1)) fun v => Pi.single v (Pi.single 2 1))
  have hc : ∀ l, 0 ≤ c l := by
    rintro (p | v | v)
    · exact div_nonneg (hJ p.1.1 p.1.2) (by norm_num)
    · exact mul_nonneg (by norm_num) (hk v)
    · exact mul_nonneg (by norm_num) (hb v)
  have hweight (σ : V → Fin 4 → Bool) : mixedWeight J k b σ = Real.exp (∑ l, c l * mono (a l) σ) := by
    have hpair : (∑ i : Fin 4, (1 / 2 : ℝ) * ∑ u, ∑ v, J u v * (spin (σ u i) * spin (σ v i))) =
        ∑ u, ∑ v, ∑ i : Fin 4, J u v / 2 * (rot (σ u) i * rot (σ v) i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      calc
        (∑ i : Fin 4, (1 / 2 : ℝ) * (J u v * (spin (σ u i) * spin (σ v i)))) =
            J u v / 2 * ∑ i : Fin 4, spin (σ u i) * spin (σ v i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = J u v / 2 * ∑ i : Fin 4, rot (σ u) i * rot (σ v) i := by rw [rot_orthogonal]
        _ = ∑ i : Fin 4, J u v / 2 * (rot (σ u) i * rot (σ v) i) := by rw [Finset.mul_sum]
    have hfield : (∑ i : Fin 4, ∑ u,
        (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] : Fin 4 → V → ℝ) i u * spin (σ u i)) =
          ∑ u, 2 * k u * rot (σ u) 0 + ∑ u, 2 * b u * rot (σ u) 2 := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      norm_num [Fin.sum_univ_four, rot]
      ring
    simp only [mixedWeight, weight, ← Real.exp_sum]
    congr 1
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c, a, Sum.elim_inl, Sum.elim_inr, mono_add, mono_single_rot]
    simp only [interaction, Finset.sum_add_distrib]
    rw [hpair, hfield]
  have hp := rotPositive_exp_sum (V := V) Finset.univ c hc a
  intro e
  simpa only [hweight] using hp e

theorem sum_mixedWeight_mul_prod (J : V → V → ℝ) (k b : V → ℝ) (F : Fin 4 → (V → Bool) → ℝ) :
    (∑ σ : V → Fin 4 → Bool, mixedWeight J k b σ * ∏ i, F i (fun v => σ v i)) =
      ∏ i, ∑ τ : V → Bool,
        weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] i) τ * F i τ := by
  classical
  calc
    _ = ∑ σ : V → Fin 4 → Bool, ∏ i,
        weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] i) (fun v => σ v i) *
          F i (fun v => σ v i) := by
      simp only [mixedWeight, Finset.prod_mul_distrib]
    _ = ∑ τ : Fin 4 → V → Bool, ∏ i,
        weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] i) (τ i) * F i (τ i) :=
      Fintype.sum_equiv (Equiv.piComm fun (_ : V) (_ : Fin 4) => Bool) _ _ fun σ => rfl
    _ = _ := by simp only [Fintype.prod_sum]

/-- The mean of the product of two rotated spins. -/
theorem sum_mixedWeight_rot (J : V → V → ℝ) (k b : V → ℝ) (x y : V) :
    (∑ σ : V → Fin 4 → Bool, mixedWeight J k b σ * (rot (σ x) 1 * rot (σ y) 3)) =
      partitionFn J (fun v => k v + b v) ^ 2 * partitionFn J (fun v => k v - b v) ^ 2 / 2 *
        (spinCov J (fun v => k v - b v) x y - spinCov J (fun v => k v + b v) x y) := by
  classical
  let β : Fin 4 → ℝ := ![1, 1, -1, -1]
  let δ : Fin 4 → ℝ := ![-1, 1, 1, -1]
  have hprod (i : Fin 4) (f : Fin 4 → ℝ) : (∏ l : Fin 4, if i = l then f l else 1) = f i := by
    fin_cases i <;> simp
  have hfactor (i j : Fin 4) :
      (∑ σ : V → Fin 4 → Bool, mixedWeight J k b σ * (spin (σ x i) * spin (σ y j))) =
        ∏ l : Fin 4, ∑ τ : V → Bool,
          weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] l) τ *
            ((if i = l then spin (τ x) else 1) * (if j = l then spin (τ y) else 1)) := by
    rw [← sum_mixedWeight_mul_prod J k b fun l τ => (if i = l then spin (τ x) else 1) * (if j = l then spin (τ y) else 1)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [Finset.prod_mul_distrib, hprod]
  have hrot (σ : V → Fin 4 → Bool) :
      mixedWeight J k b σ * (rot (σ x) 1 * rot (σ y) 3) =
        ∑ i : Fin 4, ∑ j : Fin 4, (β i * δ j / 4) * (mixedWeight J k b σ * (spin (σ x i) * spin (σ y j))) := by
    norm_num [rot, β, δ, Fin.sum_univ_four]; ring
  have hZ1 := (partitionFn_pos J fun v => k v + b v).ne'
  have hZ2 := (partitionFn_pos J fun v => k v - b v).ne'
  calc
    _ = ∑ σ : V → Fin 4 → Bool, ∑ i : Fin 4, ∑ j : Fin 4,
          (β i * δ j / 4) * (mixedWeight J k b σ * (spin (σ x i) * spin (σ y j))) :=
      Finset.sum_congr rfl fun σ _ => hrot σ
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ∑ σ : V → Fin 4 → Bool,
          (β i * δ j / 4) * (mixedWeight J k b σ * (spin (σ x i) * spin (σ y j))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (β i * δ j / 4) *
          ∏ l : Fin 4, ∑ τ : V → Bool,
            weight J (![fun v => k v + b v, fun v => k v - b v, fun v => k v + b v, fun v => k v - b v] l) τ *
              ((if i = l then spin (τ x) else 1) * (if j = l then spin (τ y) else 1)) := by
      simp_rw [← Finset.mul_sum, hfactor]
    _ = _ := by
      have e1 : ∀ g : V → ℝ, ∑ τ : V → Bool, weight J g τ * (spin (τ x) * spin (τ y)) =
          partitionFn J g * gibbsMean J g fun τ => spin (τ x) * spin (τ y) := fun g => by
        rw [gibbsMean, mul_div_cancel₀ _ (partitionFn_pos J g).ne']
      have e2 : ∀ (g : V → ℝ) (z : V), ∑ τ : V → Bool, weight J g τ * spin (τ z) = partitionFn J g * spinMean J g z := fun g z => by
        rw [spinMean, gibbsMean, mul_div_cancel₀ _ (partitionFn_pos J g).ne']
      have e3 : ∀ g : V → ℝ, ∑ τ : V → Bool, weight J g τ = partitionFn J g := fun g => rfl
      norm_num [Fin.sum_univ_four, Fin.prod_univ_four, β, δ, e1, e2, e3, spinCov]
      ring

/-- **A form of Lebowitz's inequality.** For `k, b ≥ 0` the covariances in the field `k + b` are at most those in the field `k - b`. -/
theorem spinCov_add_le_sub (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (k b : V → ℝ) (hk : ∀ v, 0 ≤ k v) (hb : ∀ v, 0 ≤ b v) (x y : V) :
    spinCov J (fun v => k v + b v) x y ≤ spinCov J (fun v => k v - b v) x y := by
  classical
  let e : V → Fin 4 → ℕ := Pi.single x (Pi.single 1 1) + Pi.single y (Pi.single 3 1)
  have hm (σ : V → Fin 4 → Bool) : mono e σ = rot (σ x) 1 * rot (σ y) 3 := by
    simp only [e, mono_add, mono_single_rot]
  have hp := mixedWeight_positive J hJ k b hk hb e
  simp only [hm] at hp
  rw [sum_mixedWeight_rot] at hp
  have hZ1 := partitionFn_pos J fun v => k v + b v
  have hZ2 := partitionFn_pos J fun v => k v - b v
  have hc : 0 < partitionFn J (fun v => k v + b v) ^ 2 * partitionFn J (fun v => k v - b v) ^ 2 / 2 := by positivity
  linarith [nonneg_of_mul_nonneg_right hp hc]

end LatticeGibbs.GHS
