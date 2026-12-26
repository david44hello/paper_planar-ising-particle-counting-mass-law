-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.SeparatorPins
public import IsingParticleCounting.Proofs.SeparatorShell

@[expose] public section

/-!
# Cross ratios of a set covered by many unit squares

`FKGLaw.mix_many`: let `U` be covered by `p` unit squares, and let the distance of `U` and `V` be at least `d ≥ 20`. If the bound
`Y(d/6) ≤ y` holds for one unit patch, then `Γ_n(U, V) ≤ C p² d y` for all pins in `U`, as long as this number is at most `1/4`.
The separator is the outer boundary of the union of the squares of radius `d/3` around centres in `U`.
-/

namespace IsingParticleCounting

theorem Gam_empty_left {S : Type*} [DecidableEq S] {μ : MeasureTheory.Measure (S → Bool)} (h : FKGLaw μ) (N : Finset S)
    (n : S → Bool) (V : Finset S) : Gam μ N n ∅ V = 0 := by
  have e : ∀ c, two (∅ : Finset S) false c = two ∅ true c := fun c => by simp [two]
  rw [h.Gam_eq, e, e]
  ring

/-- The number of patches on one side of a square of radius `r`. -/
theorem sidePatches_le {R k : ℕ} (hR : 1 ≤ R) {r : ℝ} (hk : (k : ℝ) ≤ r * R) :
    ((2 * (k + 1) / R + 1 : ℕ) : ℝ) ≤ 2 * r + 3 := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 : ((2 * (k + 1) / R : ℕ) : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) / R := Nat.cast_div_le
  have h2 : ((2 * (k + 1) : ℕ) : ℝ) / R ≤ 2 * r + 2 := by
    rw [div_le_iff₀ hR0]; push_cast; nlinarith
  push_cast at h1 h2 ⊢
  linarith

/-- Distances of the outer boundary of a union of squares of radius `k` steps, `k ≤ r R < k + 1`: it has distance at least
`r - 1` from the unit neighbourhood of the centres. -/
theorem siteDist_shell_ge {R k : ℕ} (hR : 1 ≤ R) {r : ℝ} (hk : r * R < k + 1) {a x y : Site}
    (hy : (k : ℤ) + 1 ≤ latDist y a) (hx : latDist a x ≤ R) : r - 1 ≤ siteDist R x y := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := latDist_triangle y x a
  rw [latDist_comm x a] at h1
  have h2 : (k : ℤ) + 1 ≤ latDist y x + R := by omega
  have h3 : (k : ℝ) + 1 ≤ latDist y x + R := by exact_mod_cast h2
  rw [siteDist_comm, siteDist_eq, le_div_iff₀ hR0]
  nlinarith

/-- A site with distance at least `d` from the centres has distance at least `d - r - 1` from the outer boundary. -/
theorem siteDist_shell_far {R k : ℕ} (hR : 1 ≤ R) {r d : ℝ} (hk : (k : ℝ) ≤ r * R) {a v y : Site}
    (hy : latDist y a ≤ k + 1) (hv : d ≤ siteDist R a v) : d - r - 1 ≤ siteDist R y v := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have h1 := siteDist_triangle R a y v
  have h2 : siteDist R a y ≤ r + 1 := by
    rw [siteDist_comm, siteDist_eq, div_le_iff₀ hR0]
    have h3 : (latDist y a : ℝ) ≤ k + 1 := by exact_mod_cast hy
    nlinarith
  linarith

/-- **Many patches.** If `U` is covered by `p` unit squares, `V` has distance at least `d ≥ 20` from `U`, the pins are in `U`, and
`Y(d/6) ≤ y`, then `Γ_n(U, V) ≤ 144 e^{C₀} p² d y`, provided that this number is at most `1/4`. -/
theorem FKGLaw.mix_many {R : ℕ} {μ : MeasureTheory.Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ}
    (hL : LocalBound C₀ R μ) (hR : 1 ≤ R) {p : ℕ} {N U V : Finset Site} {d y : ℝ} (hd : 20 ≤ d)
    (hU : CoveredBy R p (U : Set Site)) (hUV : FarApart R d (U : Set Site) V) (hN : N ⊆ U) (n : Config)
    (hY : PatchRatio R μ (d / 6) y) (hsmall : 144 * Real.exp C₀ * p ^ 2 * d * y ≤ 1 / 4) :
    Gam μ N n U V ≤ 144 * Real.exp C₀ * p ^ 2 * d * y := by
  classical
  have hy0 := hY.nonneg h
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hU0 : U = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨c, hc⟩ := hU
      exact (hc x hx).choose.elim0
    rw [hU0, Gam_empty_left h]
    simp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  -- the constant `C₀` is not negative, because `Γ ≥ 0`
  have hC₀ : 0 ≤ C₀ := (h.Gam_nonneg ∅ n ∅ ∅).trans
    (hL 1 0 ∅ ∅ ∅ n (inv_le_one_of_one_le₀ hR1) le_rfl (fun y hy => by simp at hy) fun x hx => by simp at hx)
  have hE : 1 ≤ Real.exp C₀ := Real.one_le_exp hC₀
  have hy4 : y ≤ 1 / 4 := by
    have h1 : 1 ≤ 144 * Real.exp C₀ * p ^ 2 * d := by
      have h2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1
      have h3 : 1 ≤ Real.exp C₀ * p ^ 2 := one_le_mul_of_one_le_of_one_le hE h2
      have h4 : 1 ≤ Real.exp C₀ * p ^ 2 * d := one_le_mul_of_one_le_of_one_le h3 (by linarith)
      linarith
    exact (le_mul_of_one_le_left hy0 h1).trans hsmall
  -- the pieces, the centres, and the separator
  obtain ⟨B, A, hBU, hAU, hAp, hBA⟩ := exists_pieces hR hU
  set k : ℕ := ⌊d / 3 * R⌋₊ with hk
  have hk1 : (k : ℝ) ≤ d / 3 * R := Nat.floor_le (by positivity)
  have hk2 : d / 3 * R < k + 1 := Nat.lt_floor_add_one _
  have hRk : (R : ℤ) ≤ k := by
    have : (R : ℝ) < k + 1 := lt_of_le_of_lt (by nlinarith) hk2
    have h1 : (R : ℤ) < k + 1 := by exact_mod_cast this
    omega
  obtain ⟨J, b, hJ, hb1, hbd, hbs⟩ := exists_shell_cover hR A k
  have hBsub : ∀ i, B i ⊆ U := fun i => by rw [← hBU]; exact Finset.subset_biUnion_of_mem B (Finset.mem_univ i)
  -- distances
  have hbU : ∀ j ∈ J, FarApart R (d / 6) (b j : Set Site) U := by
    intro j hj y hy x hx
    rw [Finset.mem_coe, ← hBU] at hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a, haA, ha⟩ := hBA i ⟨x, hxi⟩
    have := siteDist_shell_ge hR hk2 ((hbd j hj y hy).1 a haA) (ha x hxi)
    rw [siteDist_comm]
    linarith
  have hbV : ∀ j ∈ J, FarApart R (d / 6) (b j : Set Site) V := by
    intro j hj y hy v hv
    obtain ⟨a, haA, ha⟩ := (hbd j hj y hy).2
    have := siteDist_shell_far hR hk1 ha (hUV a (hAU haA) v hv)
    linarith
  have hSU : ∀ i, FarApart R (d / 6) (B i : Set Site) (J.biUnion b : Finset Site) := by
    intro i x hx y hy
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    rw [siteDist_comm]
    exact hbU j hj y hyj x (hBsub i hx)
  have hd6 : 0 < d / 6 := by linarith
  set G : ℝ := 24 * p * d * y with hG
  have hGsmall : Real.exp C₀ * G ≤ 1 / 4 := by
    refine le_trans ?_ hsmall
    have h1 : 0 ≤ Real.exp C₀ * d * y := by positivity
    have h2 : (p : ℝ) ≤ p ^ 2 := by nlinarith
    calc Real.exp C₀ * G = 24 * (p * (Real.exp C₀ * d * y)) := by rw [hG]; ring
      _ ≤ 144 * (p ^ 2 * (Real.exp C₀ * d * y)) := by
        have := mul_le_mul_of_nonneg_right h2 h1
        have h3 : 0 ≤ (p : ℝ) ^ 2 * (Real.exp C₀ * d * y) := by positivity
        linarith
      _ = 144 * Real.exp C₀ * p ^ 2 * d * y := by ring
  have hpins : ∀ N'' ⊆ Finset.univ.biUnion B, N ∪ N'' ⊆ U := fun N'' hN'' =>
    Finset.union_subset hN (hN''.trans hBU.le)
  have key := h.Gam_le_of_separator N n (V := V) J b Finset.univ B
    (fun j hj => (hbV j hj).disjoint hd6) (fun i _ => (hSU i).disjoint hd6)
    (fun i _ => Finset.disjoint_of_subset_left (hBsub i) (hUV.disjoint (by linarith)))
    (fun N'' _ i _ σ => hM {x | ∃ a ∈ A, latDist x a ≤ k} (N ∪ N'' ∪ J.biUnion b) (B i) V
      (fun x hx => by
        obtain ⟨a, haA, ha⟩ := hBA i ⟨x, hx⟩
        exact ⟨a, haA, by rw [latDist_comm]; exact (ha x hx).trans hRk⟩)
      (fun v hv => by
        rintro ⟨a, haA, ha⟩
        have h1 := hUV a (hAU haA) v hv
        rw [siteDist_comm, siteDist_eq, le_div_iff₀ hR0] at h1
        have h2 : (latDist v a : ℝ) ≤ k := by exact_mod_cast ha
        nlinarith)
      (fun x y hxy hx hy => Or.inr (Finset.mem_union_right _ (hbs x y hxy hx hy))) σ)
    (C₀ := C₀) (G := G)
    (fun N'' _ n' _ i _ => by
      rcases (B i).eq_empty_or_nonempty with h0 | h0
      · rw [h0, Gam_empty_left h]; exact hC₀
      · obtain ⟨a, -, ha⟩ := hBA i h0
        refine hL 1 a _ _ _ n' (inv_le_one_of_one_le₀ hR1) le_rfl (fun y hy => ?_) fun x hx y hy => ?_
        · rw [siteDist_eq, div_le_one hR0]; exact_mod_cast ha y hy
        · exact le_trans (by linarith) (hSU i x hx y hy))
    (fun N'' hN'' n' _ => by
      have hterm : ∀ j ∈ J, Gam μ (N ∪ N'') n' (b j) V ≤ 6 * y := fun j hj =>
        h.gam_le_of_patchRatio hd6 hy4 hY n' (hb1 j hj)
          (fun x hx z hz => hbU j hj x hx z (hpins N'' hN'' hz)) (hbV j hj)
      refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
      rw [nsmul_eq_mul]
      have h1 : (J.card : ℝ) ≤ p * (4 * d) := by
        have h2 : (J.card : ℝ) ≤ (A.card : ℝ) * (4 * ((2 * (k + 1) / R + 1 : ℕ) : ℝ)) := by exact_mod_cast hJ
        have h3 := sidePatches_le hR hk1
        have h4 : (A.card : ℝ) ≤ p := by exact_mod_cast hAp
        exact h2.trans (mul_le_mul h4 (by linarith) (by positivity) (by positivity))
      calc (J.card : ℝ) * (6 * y) ≤ p * (4 * d) * (6 * y) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = G := by rw [hG]; ring)
    hGsmall
  rw [hBU, Finset.card_univ, Fintype.card_fin] at key
  refine key.trans (le_of_eq ?_)
  rw [hG]; ring

end IsingParticleCounting
