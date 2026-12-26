-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Defs.Trace
public import IsingParticleCounting.Proofs.NearOrthonormal
public import IsingParticleCounting.Proofs.ParticleList
public import IsingParticleCounting.Proofs.TraceIter

@[expose] public section

/-!
# The density of the particles is at most the localized trace per unit length

Take the normalized indicators of intervals of momenta for the particles below the energy `a`. Their translates by multiples of a fixed
step are orthonormal, their energies lie below `a`, and each of them depends nearly on the spins of a bounded interval. So for each
particle about `L q / π` of them have nearly their whole norm in the interval `[0, L)`, and their number is at most the localized trace.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {u : ℝ}

/-- The translate of a function of the spins on `I` is a function of the spins on the translate of `I`. -/
theorem shiftOp_rowExp_mem (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (I J : Finset ℤ) (h : ∀ i ∈ I, i + k ∈ J) (f : RowSpace u R) :
    shiftOp hu R k (rowExp u R I f) ∈ lpMeas ℂ ℂ (spinAlg (J : Set ℤ)) 2 (rowLaw u R) := by
  classical
  rw [rowExp_eq_sum hu, map_sum]
  refine Submodule.sum_mem _ fun η _ => ?_
  rw [map_smul, shiftOp_cellVec hu]
  refine Submodule.smul_mem _ _ (cellVec_mem hu R (fun x hx => ?_) _)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
  exact h i hi

theorem norm_shiftOp_sub_rowExp_le (hu : 0 ≤ u) (R : ℕ) (k : ℤ) (I J : Finset ℤ) (h : ∀ i ∈ I, i + k ∈ J) (f : RowSpace u R) :
    ‖shiftOp hu R k f - rowExp u R J (shiftOp hu R k f)‖ ≤ ‖f - rowExp u R I f‖ := by
  refine (norm_sub_rowExp_le_of_mem _ (shiftOp_rowExp_mem hu R k I J h f)).trans (le_of_eq ?_)
  rw [← map_sub, LinearIsometry.norm_map]

/-- The integers `k` with `r ≤ k s ≤ L - r`. -/
noncomputable def stepRange (r L : ℕ) (s : ℝ) : Finset ℤ := Finset.Icc ⌈(r : ℝ) / s⌉ ⌊((L : ℝ) - r) / s⌋

theorem mem_stepRange {r L : ℕ} {s : ℝ} (hs : 0 < s) {k : ℤ} (hk : k ∈ stepRange r L s) : (r : ℝ) ≤ k * s ∧ k * s ≤ L - r := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
  exact ⟨(div_le_iff₀ hs).1 (Int.ceil_le.1 h1), (le_div_iff₀ hs).1 (Int.le_floor.1 h2)⟩

theorem le_card_stepRange (r L : ℕ) {s : ℝ} : ((L : ℝ) - 2 * r) / s - 1 ≤ (stepRange r L s).card := by
  unfold stepRange
  rw [Int.card_Icc]
  have h1 : ((⌊((L : ℝ) - r) / s⌋ + 1 - ⌈(r : ℝ) / s⌉ : ℤ) : ℝ) ≤ ((⌊((L : ℝ) - r) / s⌋ + 1 - ⌈(r : ℝ) / s⌉).toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  refine le_trans ?_ h1
  push_cast
  have h2 := Int.lt_floor_add_one (((L : ℝ) - r) / s)
  have h3 := Int.ceil_lt_add_one ((r : ℝ) / s)
  have h4 : ((L : ℝ) - 2 * r) / s = ((L : ℝ) - r) / s - r / s := by ring
  rw [h4]
  linarith

/-- For large `L` the number of all translates inside of `[0, L)`, up to the factor `(1 - δ)²`, is at most every eventual bound of the
localized trace. -/
theorem card_translates_le (hu : 0 ≤ u) (T : ScalingTheory u) (hL : RowPins u) {a : ℝ} {n : ℕ} {m : Fin n → ℝ}
    {W : Fin n → Submodule ℂ T.H} {Φ : Fin n → Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] T.H} (hm : ∀ j, 0 < m j)
    (hinv : ∀ j, T.Invariant (W j)) (hWo : ∀ i j, i ≠ j → W i ⟂ W j) (hΦ : ∀ j, Realizes T (m j) (Φ j)) (hΦW : ∀ j f, Φ j f ∈ W j)
    {N : ℕ} (hN : Odd N) {c : Fin n → ℕ} (hc : ∀ j, 0 < c j) (hq : ∀ j, Real.sqrt (m j ^ 2 + (Real.pi / (c j / N)) ^ 2) < a)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ r : ℕ, ∀ L : ℕ, ∀ B : ℝ, (∀ᶠ R : ℕ in atTop, localTrace u R L a ≤ B) →
      ((∑ j, (stepRange r L ((c j : ℝ) / N)).card : ℕ) : ℝ) * (1 - δ) ^ 2 ≤ B := by
  classical
  have h𝓕 := oddMultiples_le hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN.pos
  set s : Fin n → ℝ := fun j => (c j : ℝ) / N with hs
  have hs0 : ∀ j, 0 < s j := fun j => div_pos (by exact_mod_cast hc j) hN0
  set q : Fin n → ℝ := fun j => Real.pi / s j with hqdef
  have hq0 : ∀ j, 0 < q j := fun j => div_pos Real.pi_pos (hs0 j)
  have hsq : ∀ j, Real.pi / q j = s j := fun j => by rw [hqdef]; field_simp
  set v : Fin n → T.H := fun j => Φ j (boxWave (q j)) with hv
  have hrep : ∀ j, ∃ w : ∀ R : ℕ, RowSpace u R, Rep T (oddMultiples N) w (v j) := fun j => exists_rep hu h𝓕 (v j)
  choose w hw using hrep
  have hlow : ∀ j, Tendsto (fun R : ℕ => ‖w j R - lowProj u R a (w j R)‖) (oddMultiples N) (𝓝 0) := fun j =>
    (hw j).tendsto_lowProj hu h𝓕 ((eventually_oddMultiples hN).mono fun R hR => hR.1) (hm j) (hq j)
      ((hΦ j).spec_energy _ (boxWave_eq_zero (q j)))
  have hloc : ∀ j, ∃ r : ℕ, ∀ᶠ R in oddMultiples N, ‖w j R - rowExp u R (midSeg R r) (w j R)‖ ≤ δ := fun j => (hw j).local hu hL h𝓕 hδ
  choose r₀ hr₀ using hloc
  set r := ∑ j, r₀ j with hr
  have hr' : ∀ j, r₀ j ≤ r := fun j => Finset.single_le_sum (f := r₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨r, fun L B hB => ?_⟩
  -- the family of the translates
  let ι := Σ j : Fin n, stepRange r L (s j)
  let ψ : ι → T.H := fun x => T.U ((x.2 : ℤ) * s x.1, 0) (v x.1)
  let k : ι → ℕ → ℤ := fun x R => (x.2 : ℤ) * (c x.1 * ((R / N : ℕ) : ℤ))
  let w' : ι → ∀ R : ℕ, RowSpace u R := fun x R => shiftOp hu R (k x R) (w x.1 R)
  have hk : ∀ x : ι, ∀ R : ℕ, N ∣ R → (k x R : ℝ) = (x.2 : ℤ) * s x.1 * R := fun x R hR => by
    have h1 : ((R / N : ℕ) : ℝ) = (R : ℝ) / N := Nat.cast_div hR hN0.ne'
    simp only [k, hs, Int.cast_mul, Int.cast_natCast, h1]
    field_simp
  have hψ : Orthonormal ℂ ψ := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases hij : i = j
    · subst hij
      have h1 := (hΦ i).inner_translates (hq0 i) (x : ℤ) (y : ℤ)
      rw [hsq] at h1
      refine h1.trans ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · have h2 : (x : ℤ) ≠ y := fun h => hxy (Subtype.ext h)
        have h3 : (⟨i, x⟩ : ι) ≠ ⟨i, y⟩ := fun h => hxy (by simpa using h)
        simp only [h2, h3, ite_false]
    · have h3 : (⟨i, x⟩ : ι) ≠ ⟨j, y⟩ := fun h => hij (congrArg Sigma.fst h)
      simp only [h3, ite_false]
      exact Submodule.isOrtho_iff_inner_eq.1 (hWo i j hij) _ ((hinv i).1 _ _ (hΦW i _)) _ ((hinv j).1 _ _ (hΦW j _))
  have hw' : ∀ x, Rep T (oddMultiples N) (w' x) (ψ x) := fun x =>
    (hw x.1).shift hu h𝓕 _ (k x) ((eventually_oddMultiples hN).mono fun R hR => hk x R hR.2)
  have hlow' : ∀ x, Tendsto (fun R : ℕ => ‖w' x R - lowProj u R a (w' x R)‖) (oddMultiples N) (𝓝 0) := fun x => by
    refine (hlow x.1).congr fun R => ?_
    simp only [w']
    rw [lowProj_shiftOp hu, ← map_sub, LinearIsometry.norm_map]
  have hloc' : ∀ x, ∀ᶠ R in oddMultiples N, ‖w' x R - rowExp u R (seg R 0 L) (w' x R)‖ ≤ δ := fun x => by
    filter_upwards [hr₀ x.1, eventually_oddMultiples hN] with R hR hR'
    refine (norm_shiftOp_sub_rowExp_le hu R (k x R) (midSeg R (r₀ x.1)) (seg R 0 L) (fun i hi => ?_) _).trans hR
    obtain ⟨h1, h2⟩ := mem_stepRange (hs0 x.1) x.2.2
    have h3 := hk x R hR'.2
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have h4 : (((r * R : ℕ) : ℤ) : ℝ) ≤ (k x R : ℝ) := by
      rw [h3]; push_cast; exact mul_le_mul_of_nonneg_right h1 hR0
    have h5 : (k x R : ℝ) ≤ (((L : ℤ) * R - ((r * R : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [h3]; push_cast; nlinarith [mul_le_mul_of_nonneg_right h2 hR0]
    have h6 : ((r * R : ℕ) : ℤ) ≤ k x R := by exact_mod_cast h4
    have h7 : k x R ≤ (L : ℤ) * R - ((r * R : ℕ) : ℤ) := by exact_mod_cast h5
    have h8 : ((r₀ x.1 * R : ℕ) : ℤ) ≤ ((r * R : ℕ) : ℤ) := by exact_mod_cast Nat.mul_le_mul_right R (hr' x.1)
    simp only [midSeg, Finset.mem_Ico] at hi
    simp only [seg, Finset.mem_Ico, zero_mul]
    constructor <;> linarith [hi.1, hi.2]
  have hmain := card_mul_le_of_rep hu h𝓕 hψ hw' hlow' hδ1 hloc' hB
  have hcard : Fintype.card ι = ∑ j, (stepRange r L ((c j : ℝ) / N)).card := by
    simp only [ι, Fintype.card_sigma, Fintype.card_coe, hs]
  rwa [hcard] at hmain

/-- **Lemma 3.3** from the realization of the particles and the mixing near one row. -/
theorem traceLower (hu : 0 < u) (T : ScalingTheory u) (hW : WignerRealization T) (hL : RowPins u) : TraceLower T := by
  intro a ha _ ε hε
  obtain ⟨n, m, W, hP, hWo, hdens⟩ := T.exists_particle_list a
  have hreal : ∀ j, ∃ Φ : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] T.H, (∀ f, Φ f ∈ W j) ∧ Realizes T (m j) Φ := fun j => by
    obtain ⟨Φ, h1, h2⟩ := hW (m j) (W j) (hP j).1 (hP j).2.2
    exact ⟨Φ, fun f => h1 ▸ ⟨f, rfl⟩, ⟨h2⟩⟩
  choose Φ hΦW hΦ using hreal
  set x : Fin n → ℝ := fun j => Real.sqrt (a ^ 2 - m j ^ 2) with hx
  have hx0 : ∀ j, 0 < x j := fun j => Real.sqrt_pos.2 (by nlinarith [(hP j).1, (hP j).2.1])
  have hpi := Real.pi_pos
  -- the density of the translates, up to `η` for each particle
  set D := T.density a with hD
  have hD0 : 0 ≤ D := by rw [hdens]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (hx0 j).le)
  set η := ε * Real.pi / (4 * (n + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N, c, hN, hc⟩ := exists_common_steps x hx0 hη0
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN.pos
  have hs0 : ∀ j, 0 < (c j : ℝ) / N := fun j => div_pos (by exact_mod_cast (hc j).1) hN0
  set δ := min (1 / 2) (ε / (8 * (D + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδD : 2 * δ * D ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * (D + 1)) := min_le_right _ _
    calc 2 * δ * D ≤ 2 * (ε / (8 * (D + 1))) * (D + 1) := by gcongr; linarith
      _ = ε / 4 := by field_simp; ring
  have hq : ∀ j, Real.sqrt (m j ^ 2 + (Real.pi / (c j / N)) ^ 2) < a := fun j => by
    have h1 : 0 < Real.pi / ((c j : ℝ) / N) := div_pos hpi (hs0 j)
    have h2 : (Real.pi / ((c j : ℝ) / N)) ^ 2 < x j ^ 2 := pow_lt_pow_left₀ (hc j).2.1 h1.le (by norm_num)
    rw [hx] at h2
    simp only at h2
    rw [Real.sq_sqrt (by nlinarith [(hP j).1, (hP j).2.1])] at h2
    rw [Real.sqrt_lt' ha]
    linarith
  obtain ⟨r, hr⟩ := card_translates_le hu.le T hL (fun j => (hP j).1) (fun j => (hP j).2.2.invariant) hWo hΦ hΦW hN (fun j => (hc j).1) hq
    hδ0 hδ1
  set D' := ∑ j, ((c j : ℝ) / N)⁻¹ with hD'
  have hDD' : D - ε / 4 ≤ D' := by
    have h1 : ∀ j, Real.pi⁻¹ * (x j - η) ≤ ((c j : ℝ) / N)⁻¹ := fun j => by
      have h2 := mul_le_mul_of_nonneg_left (hc j).2.2 (inv_nonneg.2 hpi.le)
      rwa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h2
    have h2 : Real.pi⁻¹ * ∑ j, (x j - η) ≤ D' := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h1 j
    have h3 : Real.pi⁻¹ * ∑ j, (x j - η) = D - Real.pi⁻¹ * (n * η) := by
      rw [hdens, Finset.sum_sub_distrib, mul_sub]
      simp
    have h4 : Real.pi⁻¹ * (n * η) ≤ ε / 4 := by
      have h5 : Real.pi⁻¹ * (n * η) = ε / 4 * (n / (n + 1)) := by rw [hη]; field_simp
      have h6 : (n : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      rw [h5]
      exact mul_le_of_le_one_right (by positivity) h6
    linarith
  have hD'D : D' ≤ D := by
    rw [hdens, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hc j).2.1.le (inv_nonneg.2 hpi.le)
    rwa [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h2
  have hD'0 : 0 ≤ D' := Finset.sum_nonneg fun j _ => (inv_pos.2 (hs0 j)).le
  filter_upwards [eventually_ge_atTop (⌈(2 * r * D + n) / (ε / 2)⌉₊)] with L hLL B hB
  have hLb : 2 * r * D + n ≤ ε / 2 * L := by
    have h1 : (2 * r * D + n) / (ε / 2) ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hLL)
    have h2 := (div_le_iff₀ (by positivity)).1 h1
    linarith
  have h1 := hr L B hB
  have h2 : ((L : ℝ) - 2 * r) * D' - n ≤ ((∑ j, (stepRange r L ((c j : ℝ) / N)).card : ℕ) : ℝ) := by
    have h3 : ∑ j : Fin n, (((L : ℝ) - 2 * r) / ((c j : ℝ) / N) - 1) = ((L : ℝ) - 2 * r) * D' - n := by
      rw [Finset.sum_sub_distrib, hD', Finset.mul_sum]
      simp [div_eq_mul_inv]
    rw [← h3]
    push_cast
    exact Finset.sum_le_sum fun j _ => le_card_stepRange r L
  have hsq1 : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
  have hsq2 : (1 - δ) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hsq0 : 0 ≤ (1 - δ) ^ 2 := sq_nonneg _
  have h4 : (((L : ℝ) - 2 * r) * D' - n) * (1 - δ) ^ 2 ≤ B := (mul_le_mul_of_nonneg_right h2 hsq0).trans h1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the main term and the constant
  have h5 : D - ε / 2 ≤ (1 - δ) ^ 2 * D' := by
    have h6 : (1 - 2 * δ) * D' ≤ (1 - δ) ^ 2 * D' := mul_le_mul_of_nonneg_right hsq1 hD'0
    have h7 : 2 * δ * D' ≤ 2 * δ * D := mul_le_mul_of_nonneg_left hD'D (by positivity)
    linarith
  have h8 : (1 - δ) ^ 2 * (2 * r * D' + n) ≤ 2 * r * D + n := by
    have h9 : 2 * r * D' + n ≤ 2 * r * D + n := by
      have := mul_le_mul_of_nonneg_left hD'D (by positivity : (0 : ℝ) ≤ 2 * r)
      linarith
    exact (mul_le_of_le_one_left (by positivity) hsq2).trans h9
  have h10 := mul_le_mul_of_nonneg_right h5 hL0
  have h11 : (((L : ℝ) - 2 * r) * D' - n) * (1 - δ) ^ 2 = (1 - δ) ^ 2 * D' * L - (1 - δ) ^ 2 * (2 * r * D' + n) := by ring
  rw [h11] at h4
  linarith

end IsingParticleCounting
