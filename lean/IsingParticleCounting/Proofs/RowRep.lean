-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.LocalPins

@[expose] public section

/-!
# Representatives of continuum vectors in the rows

A family `w R` of vectors of the rows represents a vector `ψ` of the scaling limit, `Rep T 𝓕 w ψ`, if it is a limit, uniform for large `R`,
of the representatives of local functionals. Every vector has a representative, scalar products converge, the semigroup and the
translations act on the representatives, and a representative depends up to a small error on the spins of a bounded part of the row.
The limit is taken along a filter `𝓕 ≤ atTop`, so that `R` can be restricted to multiples of a number.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ} (T : ScalingTheory u)

/-- The span of the pairs of the representative of a local functional and of its vector. -/
noncomputable def repSpace : Submodule ℂ ((∀ R : ℕ, RowSpace u R) × T.H) :=
  Submodule.span ℂ {x | ∃ (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ), (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧
    x = (rowLoc u f F, T.locVec d f F)}

variable {T}

theorem repSpace_inner (hu : 0 ≤ u) {x y : (∀ R : ℕ, RowSpace u R) × T.H} (hx : x ∈ repSpace T) (hy : y ∈ repSpace T) :
    Tendsto (fun R : ℕ => ⟪x.1 R, y.1 R⟫_ℂ) atTop (𝓝 ⟪x.2, y.2⟫_ℂ) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨d, f, F, hf, hF, rfl⟩ := hx
    obtain ⟨d', f', F', hf', hF', rfl⟩ := hy
    refine (T.locVec_inner d d' f f' F F' hf hf' hF hF').congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact (inner_rowLoc hu hR hf hf' F F').symm
  | zero_left y _ => simp
  | zero_right x _ => simp
  | add_left x y z _ _ _ h1 h2 =>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left]
    exact h1.add h2
  | add_right x y z _ _ _ h1 h2 =>
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right]
    exact h1.add h2
  | smul_left r x y _ _ h =>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_left]
    exact h.const_mul _
  | smul_right r x y _ _ h =>
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inner_smul_right]
    exact h.const_mul _

theorem norm_eq_sqrt_inner_re {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (v : X) : ‖v‖ = Real.sqrt (⟪v, v⟫_ℂ).re := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from this, Real.sqrt_sq (norm_nonneg v)]

theorem repSpace_norm (hu : 0 ≤ u) {x : (∀ R : ℕ, RowSpace u R) × T.H} (hx : x ∈ repSpace T) :
    Tendsto (fun R : ℕ => ‖x.1 R‖) atTop (𝓝 ‖x.2‖) := by
  simp only [norm_eq_sqrt_inner_re]
  exact (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp (repSpace_inner hu hx hx))

/-- The vectors of the span are dense. -/
theorem exists_repSpace_near (ψ : T.H) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ repSpace T, ‖ψ - x.2‖ ≤ ε := by
  have h1 : ψ ∈ (Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = T.locVec d f F}).topologicalClosure := by rw [T.locVec_dense]; exact Submodule.mem_top
  obtain ⟨φ, hφ, hd⟩ := Metric.mem_closure_iff.1 h1 ε hε
  have h2 : ∃ x ∈ repSpace T, x.2 = φ := by
    clear hd
    induction hφ using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨d, f, F, hf, hF, rfl⟩ := hv
      exact ⟨_, Submodule.subset_span ⟨d, f, F, hf, hF, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add v v' _ _ h h' =>
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨x', hx', rfl⟩ := h'
      exact ⟨x + x', add_mem hx hx', rfl⟩
    | smul c v _ h =>
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨c • x, Submodule.smul_mem _ c hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h2
  refine ⟨x, hx, ?_⟩
  rw [dist_eq_norm] at hd
  exact hd.le

variable (T) in
/-- The family `w` of vectors of the rows represents `ψ` along the filter `𝓕`. -/
def Rep (𝓕 : Filter ℕ) (w : ∀ R : ℕ, RowSpace u R) (ψ : T.H) : Prop :=
  ∀ ε > 0, ∃ x ∈ repSpace T, ‖ψ - x.2‖ ≤ ε ∧ ∀ᶠ R in 𝓕, ‖w R - x.1 R‖ ≤ ε

/-! ### Existence -/

/-- A diagonal sequence: if `v n R` is nearly a Cauchy sequence in `n` for large `R`, there is a limit. -/
theorem exists_diagonal {X : ℕ → Type*} [∀ R, NormedAddCommGroup (X R)] (v : ℕ → ∀ R, X R)
    (h : ∀ n, ∀ᶠ R in atTop, ‖v (n + 1) R - v n R‖ ≤ 3 * (1 / 2) ^ n) :
    ∃ w : ∀ R, X R, ∀ n, ∀ᶠ R in atTop, ‖w R - v n R‖ ≤ 6 * (1 / 2) ^ n := by
  classical
  let good : ℕ → ℕ → Prop := fun R n => ∀ m < n, ‖v (m + 1) R - v m R‖ ≤ 3 * (1 / 2) ^ m
  let N : ℕ → ℕ := fun R => Nat.findGreatest (good R) R
  have hN : ∀ R, good R (N R) := fun R => Nat.findGreatest_spec (P := good R) (Nat.zero_le R) fun m hm => absurd hm (Nat.not_lt_zero m)
  have hsum : ∀ R n k, n ≤ k → good R k → ‖v k R - v n R‖ ≤ 6 * (1 / 2) ^ n - 6 * (1 / 2) ^ k := by
    intro R n k hnk
    induction k, hnk using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hg
      have h1 := ih fun m hm => hg m (hm.trans (Nat.lt_succ_self k))
      have h2 := hg k (Nat.lt_succ_self k)
      have h3 : v (k + 1) R - v n R = (v (k + 1) R - v k R) + (v k R - v n R) := by abel
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [pow_succ]
      linarith
  refine ⟨fun R => v (N R) R, fun n => ?_⟩
  have h1 : ∀ᶠ R in atTop, good R n := by
    have : ∀ᶠ R in atTop, ∀ m ∈ Finset.range n, ‖v (m + 1) R - v m R‖ ≤ 3 * (1 / 2) ^ m :=
      (Filter.eventually_all_finset _).2 fun m _ => h m
    filter_upwards [this] with R hR m hm using hR m (Finset.mem_range.2 hm)
  filter_upwards [h1, eventually_ge_atTop n] with R hR hn
  have h2 : n ≤ N R := Nat.le_findGreatest hn hR
  refine (hsum R n (N R) h2 (hN R)).trans ?_
  have : (0 : ℝ) ≤ 6 * (1 / 2) ^ N R := by positivity
  linarith

/-- Every vector has a representative. -/
theorem exists_rep (hu : 0 ≤ u) {𝓕 : Filter ℕ} (h𝓕 : 𝓕 ≤ atTop) (ψ : T.H) : ∃ w : ∀ R : ℕ, RowSpace u R, Rep T 𝓕 w ψ := by
  have h1 : ∀ n : ℕ, ∃ x ∈ repSpace T, ‖ψ - x.2‖ ≤ (1 / 2) ^ n := fun n => exists_repSpace_near ψ (by positivity)
  choose x hx hxψ using h1
  have h2 : ∀ n, ∀ᶠ R in atTop, ‖(x (n + 1)).1 R - (x n).1 R‖ ≤ 3 * (1 / 2) ^ n := fun n => by
    have h3 := repSpace_norm hu (sub_mem (hx (n + 1)) (hx n))
    have h4 : ‖(x (n + 1) - x n).2‖ < 3 * (1 / 2) ^ n := by
      have h5 : (x (n + 1) - x n).2 = (ψ - (x n).2) - (ψ - (x (n + 1)).2) := by rw [Prod.snd_sub]; abel
      rw [h5]
      have h6 := hxψ (n + 1)
      rw [pow_succ] at h6
      have h7 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      refine (norm_sub_le _ _).trans_lt ?_
      linarith [hxψ n]
    exact (h3.eventually_lt_const h4).mono fun R hR => hR.le
  obtain ⟨w, hw⟩ := exists_diagonal (fun n => (x n).1) h2
  refine ⟨w, fun ε hε => ?_⟩
  have h3 : Tendsto (fun n : ℕ => 6 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 6
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
  have h4 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  exact ⟨x n, hx n, (hxψ n).trans (by linarith), ((hw n).filter_mono h𝓕).mono fun R hR => hR.trans hn.le⟩

/-! ### Scalar products -/

theorem norm_inner_sub_inner_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {v v' w w' : X} {δ K : ℝ} (hδ : 0 ≤ δ)
    (h1 : ‖v - v'‖ ≤ δ) (h2 : ‖w - w'‖ ≤ δ) (h3 : ‖v'‖ ≤ K) (h4 : ‖w‖ ≤ K) : ‖⟪v, w⟫_ℂ - ⟪v', w'⟫_ℂ‖ ≤ 2 * K * δ := by
  have h5 : ⟪v, w⟫_ℂ - ⟪v', w'⟫_ℂ = ⟪v - v', w⟫_ℂ + ⟪v', w - w'⟫_ℂ := by rw [inner_sub_left, inner_sub_right]; ring
  have hK : 0 ≤ K := (norm_nonneg _).trans h3
  rw [h5]
  calc ‖⟪v - v', w⟫_ℂ + ⟪v', w - w'⟫_ℂ‖ ≤ ‖v - v'‖ * ‖w‖ + ‖v'‖ * ‖w - w'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ δ * K + K * δ := add_le_add (mul_le_mul h1 h4 (norm_nonneg _) hδ) (mul_le_mul h3 h2 (norm_nonneg _) hK)
    _ = _ := by ring

variable {𝓕 : Filter ℕ} {w w' : ∀ R : ℕ, RowSpace u R} {ψ ψ' : T.H}

/-- Scalar products of representatives converge. -/
theorem Rep.inner (hu : 0 ≤ u) (h𝓕 : 𝓕 ≤ atTop) (h : Rep T 𝓕 w ψ) (h' : Rep T 𝓕 w' ψ') :
    Tendsto (fun R : ℕ => ⟪w R, w' R⟫_ℂ) 𝓕 (𝓝 ⟪ψ, ψ'⟫_ℂ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := ‖ψ‖ + ‖ψ'‖ + 3 with hK
  have hK0 : 0 < K := by positivity
  set δ := min 1 (ε / (6 * K)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδK : 2 * K * δ ≤ ε / 3 := by
    have h1 : δ ≤ ε / (6 * K) := min_le_right _ _
    calc 2 * K * δ ≤ 2 * K * (ε / (6 * K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 3 := by field_simp; ring
  obtain ⟨x, hx, hxψ, hxw⟩ := h δ hδ0
  obtain ⟨y, hy, hyψ, hyw⟩ := h' δ hδ0
  have n1 : ‖x.2‖ ≤ ‖ψ‖ + 1 := by
    have := norm_sub_norm_le x.2 ψ
    rw [norm_sub_rev] at this
    linarith
  have n2 : ‖y.2‖ ≤ ‖ψ'‖ + 1 := by
    have := norm_sub_norm_le y.2 ψ'
    rw [norm_sub_rev] at this
    linarith
  have e1 := h𝓕 ((repSpace_norm hu hx).eventually_lt_const (lt_add_one _))
  have e2 := h𝓕 ((repSpace_norm hu hy).eventually_lt_const (lt_add_one _))
  have e3 := ((repSpace_inner hu hx hy).mono_left h𝓕).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))
  filter_upwards [hxw, hyw, e1, e2, e3] with R r1 r2 r3 r4 r5
  have p1 : ‖w' R‖ ≤ K := by
    have := norm_sub_norm_le (w' R) (y.1 R)
    linarith [norm_nonneg ψ]
  have a1 := norm_inner_sub_inner_le hδ0.le r1 r2 (by linarith [norm_nonneg ψ'] : ‖x.1 R‖ ≤ K) p1
  have a2 := norm_inner_sub_inner_le (v := x.2) (v' := ψ) (w := y.2) (w' := ψ') hδ0.le (by rw [norm_sub_rev]; exact hxψ)
    (by rw [norm_sub_rev]; exact hyψ) (by linarith [norm_nonneg ψ'] : ‖ψ‖ ≤ K) (by linarith [norm_nonneg ψ])
  rw [dist_eq_norm] at r5
  rw [dist_eq_norm]
  have h3 : ⟪w R, w' R⟫_ℂ - ⟪ψ, ψ'⟫_ℂ = (⟪w R, w' R⟫_ℂ - ⟪x.1 R, y.1 R⟫_ℂ) + (⟪x.1 R, y.1 R⟫_ℂ - ⟪x.2, y.2⟫_ℂ) + (⟪x.2, y.2⟫_ℂ - ⟪ψ, ψ'⟫_ℂ) := by
    ring
  rw [h3]
  refine (norm_add₃_le).trans_lt ?_
  linarith

/-! ### Operators -/

/-- Contractions of the rows that act on the local functionals like an operator of the scaling limit act on all representatives. -/
theorem Rep.map (h : Rep T 𝓕 w ψ) (A : ∀ R : ℕ, RowSpace u R →L[ℂ] RowSpace u R) (B : T.H →L[ℂ] T.H) (hA : ∀ R v, ‖A R v‖ ≤ ‖v‖)
    (hAB : ∀ (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ), (∀ i, IsPosTest (f i)) → PolyGrowth F →
      ∃ f' : Fin d → Vec → ℝ, (∀ i, IsPosTest (f' i)) ∧ B (T.locVec d f F) = T.locVec d f' F ∧
        ∀ᶠ R in 𝓕, A R (rowLoc u f F R) = rowLoc u f' F R) : Rep T 𝓕 (fun R => A R (w R)) (B ψ) := by
  have h1 : ∀ x ∈ repSpace T, ∃ y ∈ repSpace T, y.2 = B x.2 ∧ ∀ᶠ R in 𝓕, y.1 R = A R (x.1 R) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, f, F, hf, hF, rfl⟩ := hx
      obtain ⟨f', hf', h2, h3⟩ := hAB d f F hf hF
      exact ⟨_, Submodule.subset_span ⟨d, f', F, hf', hF, rfl⟩, h2.symm, h3.mono fun R hR => hR.symm⟩
    | zero => exact ⟨0, zero_mem _, by simp, Eventually.of_forall fun R => by simp⟩
    | add x x' _ _ h h' =>
      obtain ⟨y, hy, h2, h3⟩ := h
      obtain ⟨y', hy', h2', h3'⟩ := h'
      refine ⟨y + y', add_mem hy hy', by simp [h2, h2'], ?_⟩
      filter_upwards [h3, h3'] with R hR hR'
      simp [hR, hR']
    | smul c x _ h =>
      obtain ⟨y, hy, h2, h3⟩ := h
      refine ⟨c • y, Submodule.smul_mem _ c hy, by simp [h2], ?_⟩
      filter_upwards [h3] with R hR
      simp [hR]
  intro ε hε
  set K := ‖B‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨x, hx, hxψ, hxw⟩ := h (min ε (ε / K)) (lt_min hε (by positivity))
  obtain ⟨y, hy, h2, h3⟩ := h1 x hx
  refine ⟨y, hy, ?_, ?_⟩
  · rw [h2, ← map_sub]
    calc ‖B (ψ - x.2)‖ ≤ ‖B‖ * ‖ψ - x.2‖ := B.le_opNorm _
      _ ≤ K * (ε / K) := mul_le_mul (by linarith) (hxψ.trans (min_le_right _ _)) (norm_nonneg _) hK0.le
      _ = ε := by field_simp
  · filter_upwards [hxw, h3] with R hR hR'
    rw [hR', ← map_sub]
    exact (hA R _).trans (hR.trans (min_le_left _ _))

/-- The semigroup of the rows represents the semigroup of the scaling limit. -/
theorem Rep.heat (hu : 0 ≤ u) (h𝓕 : 𝓕 ≤ atTop) (h : Rep T 𝓕 w ψ) (n : ℕ) :
    Rep T 𝓕 (fun R => transfer u R (n * R) (w R)) (T.heat n ψ) :=
  h.map (fun R => transfer u R (n * R)) (T.heat n) (fun R => norm_transfer_le hu R _) fun d f F hf hF =>
    ⟨fun i => translate (0, (n : ℝ)) (f i), fun i => (hf i).translate (Nat.cast_nonneg n),
      T.heat_locVec n d f F (Nat.cast_nonneg n) hf hF, h𝓕 ((eventually_ge_atTop 1).mono fun _ hR => transfer_rowLoc hu hR hf F n)⟩

/-- The translations of the rows represent the translations of the space, if they are multiples of the lattice spacing. -/
theorem Rep.shift (hu : 0 ≤ u) (h𝓕 : 𝓕 ≤ atTop) (h : Rep T 𝓕 w ψ) (t : ℝ) (k : ℕ → ℤ) (hk : ∀ᶠ R in 𝓕, (k R : ℝ) = t * R) :
    Rep T 𝓕 (fun R => shiftOp hu R (k R) (w R)) (T.U (t, 0) ψ) :=
  h.map (fun R => (shiftOp hu R (k R)).toContinuousLinearMap) (T.U (t, 0)) (fun R v => ((shiftOp hu R (k R)).norm_map v).le)
    fun d f F hf hF => ⟨fun i => translate (t, 0) (f i), fun i => (hf i).translate le_rfl, T.U_locVec t d f F hf hF, by
      filter_upwards [hk, h𝓕 (eventually_ge_atTop 1)] with R hkR hR
      exact shiftOp_rowLoc hu hR hf F hkR⟩

/-! ### Locality -/

theorem norm_sub_rowExp_le_of_mem {R : ℕ} {I : Set ℤ} (v : RowSpace u R) {y : RowSpace u R}
    (hy : y ∈ lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R)) : ‖v - rowExp u R I v‖ ≤ ‖v - y‖ := by
  have h1 : ⟪rowExp u R I v - y, v - rowExp u R I v⟫_ℂ = 0 := inner_sub_rowExp I v (sub_mem (rowExp_apply_mem I v) hy)
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ h1
  have h3 : rowExp u R I v - y + (v - rowExp u R I v) = v - y := by abel
  rw [h3] at h2
  nlinarith [norm_nonneg (v - rowExp u R I v), norm_nonneg (v - y), mul_self_nonneg ‖rowExp u R I v - y‖]

theorem norm_sub_rowExp_le_of_subset {R : ℕ} {I J : Set ℤ} (h : I ⊆ J) (v : RowSpace u R) : ‖v - rowExp u R J v‖ ≤ ‖v - rowExp u R I v‖ :=
  norm_sub_rowExp_le_of_mem v (lpMeas_spinAlg_mono h (rowExp_apply_mem I v))

theorem norm_sub_rowExp_add_le {R : ℕ} (I : Set ℤ) (v v' : RowSpace u R) :
    ‖(v + v') - rowExp u R I (v + v')‖ ≤ ‖v - rowExp u R I v‖ + ‖v' - rowExp u R I v'‖ := by
  rw [map_add, add_sub_add_comm]
  exact norm_add_le _ _

theorem midSeg_mono (R : ℕ) {r r' : ℕ} (h : r ≤ r') : (midSeg R r : Set ℤ) ⊆ midSeg R r' := by
  have h1 : ((r * R : ℕ) : ℤ) ≤ ((r' * R : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right R h
  intro x hx
  simp only [midSeg, Finset.coe_Ico, Set.mem_Ico] at hx ⊢
  omega

/-- A representative depends, up to a small error, on the spins of a bounded part of the row. -/
theorem Rep.local (hu : 0 ≤ u) (hL : RowPins u) (h𝓕 : 𝓕 ≤ atTop) (h : Rep T 𝓕 w ψ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ᶠ R in 𝓕, ‖w R - rowExp u R (midSeg R r) (w R)‖ ≤ δ := by
  have h1 : ∀ x ∈ repSpace T, ∀ δ > 0, ∃ r : ℕ, ∀ᶠ R in atTop, ‖x.1 R - rowExp u R (midSeg R r) (x.1 R)‖ ≤ δ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, f, F, hf, hF, rfl⟩ := hx
      exact fun δ hδ => rowLoc_local hu T hL hf hF hδ
    | zero => exact fun δ hδ => ⟨0, Eventually.of_forall fun R => by simpa using hδ.le⟩
    | add x x' _ _ h h' =>
      intro δ hδ
      obtain ⟨r, hr⟩ := h (δ / 2) (half_pos hδ)
      obtain ⟨r', hr'⟩ := h' (δ / 2) (half_pos hδ)
      refine ⟨max r r', ?_⟩
      filter_upwards [hr, hr'] with R hR hR'
      have a1 := (norm_sub_rowExp_le_of_subset (midSeg_mono R (le_max_left r r')) (x.1 R)).trans hR
      have a2 := (norm_sub_rowExp_le_of_subset (midSeg_mono R (le_max_right r r')) (x'.1 R)).trans hR'
      exact (norm_sub_rowExp_add_le _ _ _).trans (by linarith)
    | smul c x _ h =>
      intro δ hδ
      obtain ⟨r, hr⟩ := h (δ / (‖c‖ + 1)) (by positivity)
      refine ⟨r, ?_⟩
      filter_upwards [hr] with R hR
      rw [Prod.smul_fst, Pi.smul_apply, map_smul, ← smul_sub, norm_smul]
      calc ‖c‖ * ‖x.1 R - rowExp u R (midSeg R r) (x.1 R)‖ ≤ (‖c‖ + 1) * (δ / (‖c‖ + 1)) :=
            mul_le_mul (by linarith) hR (norm_nonneg _) (by positivity)
        _ = δ := by field_simp
  obtain ⟨x, hx, -, hxw⟩ := h (δ / 2) (half_pos hδ)
  obtain ⟨r, hr⟩ := h1 x hx (δ / 2) (half_pos hδ)
  refine ⟨r, ?_⟩
  filter_upwards [hxw, h𝓕 hr] with R hR hR'
  refine (norm_sub_rowExp_le_of_mem (w R) (rowExp_apply_mem _ (x.1 R))).trans ?_
  have : w R - rowExp u R (midSeg R r) (x.1 R) = (w R - x.1 R) + (x.1 R - rowExp u R (midSeg R r) (x.1 R)) := by abel
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)

end IsingParticleCounting
