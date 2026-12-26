-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.InfluenceRatio

@[expose] public section

/-!
# The influence of the sign of the boundary on the probability of plus spins

`logPin J b k B` is the logarithm of the quotient of the probabilities of plus spins on `B` in the fields `k + b` and `k - b`. It is
the limit of `logZRatio J b (k + t 1_B) - logZRatio J b k` for `t → ∞`. So it decreases if `k` increases, and it is subadditive in `B`.
If `T` separates `F` from the boundary, a change of the field on `F` changes `logZRatio` at most by `logPin J b k T`
(`logZRatio_sub_le_logPin`).
-/

open Finset Filter Topology

namespace LatticeGibbs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The indicator of the event that all spins on `B` are plus. -/
def plusInd (B : Finset V) (σ : V → Bool) : ℝ := if ∀ x ∈ B, σ x = true then 1 else 0

/-- The partition function restricted to plus spins on `B`. -/
noncomputable def plusSum (J : V → V → ℝ) (g : V → ℝ) (B : Finset V) : ℝ := ∑ σ : V → Bool, weight J g σ * plusInd B σ

/-- `log (P_{k+b}(B+) / P_{k-b}(B+))`. -/
noncomputable def logPin (J : V → V → ℝ) (b k : V → ℝ) (B : Finset V) : ℝ :=
  Real.log (gibbsMean J (fun v => k v + b v) (plusInd B) / gibbsMean J (fun v => k v - b v) (plusInd B))

theorem plusSum_pos (J : V → V → ℝ) (g : V → ℝ) (B : Finset V) : 0 < plusSum J g B := by
  refine Finset.sum_pos' (fun σ _ => mul_nonneg (weight_pos J g σ).le ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
  · unfold plusInd; split_ifs <;> norm_num
  · simpa [plusInd] using weight_pos J g _

theorem logPin_eq (J : V → V → ℝ) (b k : V → ℝ) (B : Finset V) : logPin J b k B =
    Real.log (plusSum J (fun v => k v + b v) B) - Real.log (plusSum J (fun v => k v - b v) B) - logZRatio J b k := by
  have h1 := partitionFn_pos J fun v => k v + b v
  have h2 := partitionFn_pos J fun v => k v - b v
  have h3 := plusSum_pos J (fun v => k v + b v) B
  have h4 := plusSum_pos J (fun v => k v - b v) B
  change Real.log ((plusSum J (fun v => k v + b v) B / _) / (plusSum J (fun v => k v - b v) B / _)) = _
  rw [Real.log_div (div_pos h3 h1).ne' (div_pos h4 h2).ne', Real.log_div h3.ne' h1.ne', Real.log_div h4.ne' h2.ne', logZRatio]
  ring

/-- The indicator field of the set `B`. -/
def indField (B : Finset V) (v : V) : ℝ := if v ∈ B then 1 else 0

theorem linearSpin_indField (B : Finset V) (σ : V → Bool) : linearSpin (indField B) σ = ∑ x ∈ B, spin (σ x) := by
  simp [linearSpin, indField, Finset.sum_ite_mem]

/-- A strong field on `B` pins the spins on `B`. -/
theorem tendsto_partitionFn_pin (J : V → V → ℝ) (g : V → ℝ) (B : Finset V) :
    Tendsto (fun t : ℝ => partitionFn J (fun v => g v + t * indField B v) * Real.exp (-(t * B.card))) atTop
      (𝓝 (plusSum J g B)) := by
  have e : ∀ t : ℝ, partitionFn J (fun v => g v + t * indField B v) * Real.exp (-(t * B.card)) =
      ∑ σ : V → Bool, weight J g σ * Real.exp (-(t * ∑ x ∈ B, (1 - spin (σ x)))) := by
    intro t
    unfold partitionFn
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [weight_add_field, linearSpin_indField, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Finset.sum_sub_distrib]
    simp
    ring
  simp only [e]
  refine tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _ ?_
  by_cases hσ : ∀ x ∈ B, σ x = true
  · have h0 : ∑ x ∈ B, (1 - spin (σ x)) = 0 := Finset.sum_eq_zero fun x hx => by simp [hσ x hx, spin]
    simp only [h0, mul_zero, neg_zero, Real.exp_zero, plusInd, ite_eq_left hσ]
    exact tendsto_const_nhds
  · have hpos : 0 < ∑ x ∈ B, (1 - spin (σ x)) := by
      push Not at hσ
      obtain ⟨x, hx, hne⟩ := hσ
      refine Finset.sum_pos' (fun y _ => by linarith [spin_le_one (σ y)]) ⟨x, hx, ?_⟩
      have : σ x = false := by simpa using hne
      rw [this]; norm_num [spin]
    have hz : plusInd B σ = 0 := by simp only [plusInd, ite_eq_right hσ]
    rw [hz]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)

theorem tendsto_logPin (J : V → V → ℝ) (b k : V → ℝ) (B : Finset V) :
    Tendsto (fun t : ℝ => logZRatio J b (fun v => k v + t * indField B v) - logZRatio J b k) atTop (𝓝 (logPin J b k B)) := by
  rw [logPin_eq]
  refine Tendsto.sub_const ?_ _
  have h1 := (tendsto_partitionFn_pin J (fun v => k v + b v) B).log (plusSum_pos _ _ _).ne'
  have h2 := (tendsto_partitionFn_pin J (fun v => k v - b v) B).log (plusSum_pos _ _ _).ne'
  refine (h1.sub h2).congr fun t => ?_
  have hp := fun g : V → ℝ => (partitionFn_pos J g).ne'
  rw [Real.log_mul (hp _) (Real.exp_pos _).ne', Real.log_mul (hp _) (Real.exp_pos _).ne', logZRatio]
  have e1 : (fun v => k v + b v + t * indField B v) = fun v => k v + t * indField B v + b v := funext fun v => by ring
  have e2 : (fun v => k v - b v + t * indField B v) = fun v => k v + t * indField B v - b v := funext fun v => by ring
  rw [e1, e2]
  ring

omit [Fintype V] in
theorem indField_nonneg (B : Finset V) (v : V) : 0 ≤ indField B v := by unfold indField; split_ifs <;> norm_num

theorem logPin_empty (J : V → V → ℝ) (b k : V → ℝ) : logPin J b k ∅ = 0 := by
  have : plusInd (∅ : Finset V) = fun _ => 1 := funext fun σ => by simp [plusInd]
  rw [logPin, this, gibbsMean_const, gibbsMean_const, div_one, Real.log_one]

section Bounds

variable {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) {b : V → ℝ} (hb : ∀ v, 0 ≤ b v)
include hJ hb

theorem logPin_nonneg {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) (B : Finset V) : 0 ≤ logPin J b k B :=
  ge_of_tendsto (tendsto_logPin J b k B) ((eventually_ge_atTop 0).mono fun _ ht =>
    sub_nonneg.2 (logZRatio_le_add hJ hb hk fun v => mul_nonneg ht (indField_nonneg B v)))

/-- The influence on the probability of plus spins decreases if the field increases. -/
theorem logPin_anti {k k' : V → ℝ} (hk : ∀ v, 0 ≤ k v) (hkk : ∀ v, k v ≤ k' v) (B : Finset V) :
    logPin J b k' B ≤ logPin J b k B :=
  le_of_tendsto_of_tendsto (tendsto_logPin J b k' B) (tendsto_logPin J b k B) ((eventually_ge_atTop 0).mono fun _ ht =>
    logZRatio_sub_anti hJ hb hk hkk fun v => mul_nonneg ht (indField_nonneg B v))

/-- The influence on the probability of plus spins on a union is at most the sum of the influences. -/
theorem logPin_le_add {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) {B B₁ B₂ : Finset V} (hB : B ⊆ B₁ ∪ B₂) :
    logPin J b k B ≤ logPin J b k B₁ + logPin J b k B₂ := by
  refine le_of_tendsto_of_tendsto (tendsto_logPin J b k B) ((tendsto_logPin J b k B₁).add (tendsto_logPin J b k B₂))
    ((eventually_ge_atTop 0).mono fun t ht => ?_)
  have h0 := fun (B : Finset V) v => mul_nonneg ht (indField_nonneg B v)
  have hk1 : ∀ v, 0 ≤ k v + t * indField B₁ v := fun v => add_nonneg (hk v) (h0 _ v)
  have h1 := logZRatio_sub_anti hJ hb hk (k' := fun v => k v + t * indField B₁ v) (fun v => le_add_of_nonneg_right (h0 _ v)) (h0 B₂)
  have h2 := logZRatio_le_add hJ hb (k := fun v => k v + t * indField B v) (fun v => add_nonneg (hk v) (h0 _ v))
    (d := fun v => t * indField B₁ v + t * indField B₂ v - t * indField B v) fun v => by
      have : indField B v ≤ indField B₁ v + indField B₂ v := by
        by_cases hv : v ∈ B
        · rcases Finset.mem_union.1 (hB hv) with h | h
          · have := indField_nonneg B₂ v
            simp only [indField, hv, h, ite_true] at this ⊢
            linarith
          · have := indField_nonneg B₁ v
            simp only [indField, hv, h, ite_true] at this ⊢
            linarith
        · have h3 := indField_nonneg B₁ v
          have h4 := indField_nonneg B₂ v
          have h5 : indField B v = 0 := ite_eq_right hv
          linarith
      nlinarith
  have e : (fun v => k v + t * indField B v + (t * indField B₁ v + t * indField B₂ v - t * indField B v)) =
      fun v => k v + t * indField B₁ v + t * indField B₂ v := funext fun v => by ring
  rw [e] at h2
  simp only at h1 h2 ⊢
  linarith

theorem logPin_mono {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) {B B' : Finset V} (hB : B ⊆ B') : logPin J b k B ≤ logPin J b k B' := by
  have := logPin_le_add hJ hb hk (B := B) (B₁ := B') (B₂ := ∅) (by simpa using hB)
  rwa [logPin_empty, add_zero] at this

theorem logPin_biUnion_le {k : V → ℝ} (hk : ∀ v, 0 ≤ k v) {ι : Type*} (I : Finset ι) (f : ι → Finset V) {B : Finset V}
    (hB : ∀ x ∈ B, ∃ i ∈ I, x ∈ f i) : logPin J b k B ≤ ∑ i ∈ I, logPin J b k (f i) := by
  classical
  induction I using Finset.induction_on generalizing B with
  | empty =>
    have : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by simpa using hB x hx
    rw [this, logPin_empty, Finset.sum_empty]
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := ih (B := B \ f i) fun x hx => by
      obtain ⟨j, hj, hxj⟩ := hB x (Finset.mem_sdiff.1 hx).1
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact absurd hxj (Finset.mem_sdiff.1 hx).2
      · exact ⟨j, hj, hxj⟩
    exact (logPin_le_add hJ hb hk (B₁ := f i) (B₂ := B \ f i) (by rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right)).trans
      (by linarith)

end Bounds

/-! ### A ring of plus spins -/

/-- Two configurations with their spins on `F` exchanged. -/
def swapOn (F : Finset V) (p : (V → Bool) × (V → Bool)) : (V → Bool) × (V → Bool) := (F.piecewise p.2 p.1, F.piecewise p.1 p.2)

omit [Fintype V] in
theorem swapOn_involutive (F : Finset V) : Function.Involutive (swapOn F) := by
  intro p
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;> by_cases hx : x ∈ F <;> simp [swapOn, hx]

/-- If plus spins on `T` separate `F` from the boundary, the quotient of the restricted partition functions does not depend on the
field on `F`. -/
theorem plusSum_ring (J : V → V → ℝ) (hJs : ∀ u v, J u v = J v u) (b k d : V → ℝ) {F T : Finset V}
    (hT : ∀ x ∈ F, ∀ y, y ∉ F → y ∉ T → J x y = 0) (hbF : ∀ x ∈ F, b x = 0) (hd : ∀ x, x ∉ F → d x = 0) (hFT : Disjoint F T) :
    plusSum J (fun v => k v + d v + b v) T * plusSum J (fun v => k v - b v) T =
      plusSum J (fun v => k v + b v) T * plusSum J (fun v => k v + d v - b v) T := by
  simp only [plusSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (swapOn_involutive F).toPerm (fun _ => by simp) fun p _ => ?_
  obtain ⟨σ, τ⟩ := p
  have hperm : (swapOn_involutive F).toPerm _ (σ, τ) = (F.piecewise τ σ, F.piecewise σ τ) := rfl
  simp only [hperm]
  have hTF : ∀ x ∈ T, x ∉ F := fun x hx hF => Finset.disjoint_left.1 hFT hF hx
  have h1 : plusInd T (F.piecewise τ σ) = plusInd T σ := by
    unfold plusInd
    congr 1
    exact propext (forall₂_congr fun x hx => by rw [Finset.piecewise_eq_of_notMem _ _ _ (hTF x hx)])
  have h2 : plusInd T (F.piecewise σ τ) = plusInd T τ := by
    unfold plusInd
    congr 1
    exact propext (forall₂_congr fun x hx => by rw [Finset.piecewise_eq_of_notMem _ _ _ (hTF x hx)])
  rw [h1, h2]
  by_cases hσ : ∀ x ∈ T, σ x = true
  swap
  · simp [plusInd, hσ]
  by_cases hτ : ∀ x ∈ T, τ x = true
  swap
  · simp [plusInd, hτ]
  have hw : weight J (fun v => k v + d v + b v) σ * weight J (fun v => k v - b v) τ =
      weight J (fun v => k v + b v) (F.piecewise τ σ) * weight J (fun v => k v + d v - b v) (F.piecewise σ τ) := by
    simp only [weight, ← Real.exp_add]
    congr 1
    have hpair : ∀ x y, J x y * (spin (σ x) * spin (σ y)) + J x y * (spin (τ x) * spin (τ y)) =
        J x y * (spin (F.piecewise τ σ x) * spin (F.piecewise τ σ y)) +
          J x y * (spin (F.piecewise σ τ x) * spin (F.piecewise σ τ y)) := by
      intro x y
      by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hy]; ring
      · by_cases hyT : y ∈ T
        · simp only [Finset.piecewise_eq_of_mem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hy, hσ y hyT, hτ y hyT]; ring
        · simp only [hT x hx y hy hyT, zero_mul]
      · by_cases hxT : x ∈ T
        · simp only [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_mem _ _ _ hy, hσ x hxT, hτ x hxT]; ring
        · simp only [hJs x y, hT y hy x hx hxT, zero_mul]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hy]
    have hfield : ∀ x, (k x + d x + b x) * spin (σ x) + (k x - b x) * spin (τ x) =
        (k x + b x) * spin (F.piecewise τ σ x) + (k x + d x - b x) * spin (F.piecewise σ τ x) := by
      intro x
      by_cases hx : x ∈ F
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hx, hbF x hx]; ring
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hx, hd x hx]; ring
    have s1 := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset V)) =>
      Finset.sum_congr rfl fun y (_ : y ∈ (Finset.univ : Finset V)) => hpair x y
    have s2 := Finset.sum_congr rfl fun x (_ : x ∈ (Finset.univ : Finset V)) => hfield x
    simp only [Finset.sum_add_distrib] at s1 s2
    simp only [interaction]
    linarith
  rw [show ∀ p q r s : ℝ, p * q * (r * s) = p * r * (q * s) from fun p q r s => by ring, hw]
  ring

/-- **A ring of plus spins.** If `T` separates `F` from the boundary, a field `d ≥ 0` on `F` increases `logZRatio` at most by the
influence of the boundary on the probability of plus spins on `T`. -/
theorem logZRatio_sub_le_logPin {J : V → V → ℝ} (hJ : ∀ u v, 0 ≤ J u v) (hJs : ∀ u v, J u v = J v u) {b k d : V → ℝ}
    (hb : ∀ v, 0 ≤ b v) (hk : ∀ v, 0 ≤ k v) (hd : ∀ v, 0 ≤ d v) {F T : Finset V}
    (hT : ∀ x ∈ F, ∀ y, y ∉ F → y ∉ T → J x y = 0) (hbF : ∀ x ∈ F, b x = 0) (hdF : ∀ x, x ∉ F → d x = 0) (hFT : Disjoint F T) :
    logZRatio J b (fun v => k v + d v) - logZRatio J b k ≤ logPin J b k T := by
  have h1 := logPin_eq J b k T
  have h2 := logPin_eq J b (fun v => k v + d v) T
  have h3 := logPin_nonneg hJ hb (fun v => add_nonneg (hk v) (hd v)) T
  have h4 := congrArg Real.log (plusSum_ring J hJs b k d hT hbF hdF hFT)
  rw [Real.log_mul (plusSum_pos _ _ _).ne' (plusSum_pos _ _ _).ne', Real.log_mul (plusSum_pos _ _ _).ne' (plusSum_pos _ _ _).ne'] at h4
  linarith

end LatticeGibbs
