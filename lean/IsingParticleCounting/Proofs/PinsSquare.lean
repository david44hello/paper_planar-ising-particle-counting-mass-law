-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PinsContraction

@[expose] public section

/-!
# Squares in the lattice, and the influence on a small square

`ball z k` is the square of the radius `k` around `z` in lattice steps, `sph z k` is its outer boundary (with the corners). The
influence of distant spins on a square of radius `k₀` is contracted by the factor `1 - e^{-C₀}` at the boundary of each of the squares
of radii `4 k₀, 16 k₀, …` up to one unit, for all pins (`FKGLaw.abs_cpr_sub_le_small_square`).
-/

open MeasureTheory

namespace IsingParticleCounting

/-- The sites at distance at most `k` lattice steps from `z`. -/
def ball (z : Site) (k : ℕ) : Finset Site :=
  Finset.Icc (z.1 - (k : ℤ)) (z.1 + k) ×ˢ Finset.Icc (z.2 - (k : ℤ)) (z.2 + k)

theorem mem_ball {z y : Site} {k : ℕ} : y ∈ ball z k ↔ latDist y z ≤ k := by
  rw [latDist_le_iff, ball, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The sites at distance `k + 1` lattice steps from `z`. -/
def sph (z : Site) (k : ℕ) : Finset Site := (ball z (k + 1)).filter fun y => (k : ℤ) + 1 ≤ latDist y z

theorem mem_sph {z y : Site} {k : ℕ} : y ∈ sph z k ↔ latDist y z = k + 1 := by
  rw [sph, Finset.mem_filter, mem_ball]
  push_cast
  omega

theorem sph_off {z y : Site} {k : ℕ} (hy : y ∈ sph z k) : y ∉ ball z k := by
  rw [mem_sph] at hy
  rw [mem_ball]
  omega

/-- Every bond that leaves the square ends in its outer boundary. -/
theorem sph_edge {z x y : Site} {k : ℕ} (hxy : Adj x y) (hx : x ∈ ball z k) (hy : y ∉ ball z k) : y ∈ sph z k := by
  rw [mem_ball] at hx hy
  rw [mem_sph]
  have h1 := latDist_triangle y x z
  have h2 := hxy.latDist_le
  rw [latDist_comm] at h2
  omega

theorem le_siteDist {R : ℕ} (hR : 1 ≤ R) {x y : Site} {d : ℝ} (h : d * R ≤ latDist x y) : d ≤ siteDist R x y := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rwa [siteDist_eq, le_div_iff₀ hR0]

/-- The local bound in lattice steps: `U` is in a square of radius `k`, `1 ≤ k ≤ R`, and `V` has distance at least `k / 2` from `U`. -/
theorem LocalBound.gam_le {C₀ : ℝ} {R : ℕ} {μ : Measure Config} (hL : LocalBound C₀ R μ) {k : ℕ} (hk : 1 ≤ k) (hkR : k ≤ R)
    (z : Site) (N : Finset Site) {U V : Finset Site} (n : Config) (hU : ∀ y ∈ U, latDist y z ≤ k)
    (hUV : ∀ y ∈ U, ∀ v ∈ V, (k : ℤ) ≤ 2 * latDist y v) : Gam μ N n U V ≤ C₀ := by
  have hR : 1 ≤ R := hk.trans hkR
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  refine hL (k / R) z N U V n ?_ ?_ (fun y hy => ?_) fun y hy v hv => le_siteDist hR ?_
  · rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hR0.le
  · rw [div_le_one hR0]; exact_mod_cast hkR
  · rw [siteDist_comm, siteDist_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hU y hy) hR0.le
  · have h1 : ((k : ℤ) : ℝ) ≤ ((2 * latDist y v : ℤ) : ℝ) := by exact_mod_cast hUV y hy v hv
    push_cast at h1
    have h2 : (k : ℝ) / R / 2 * R = k / 2 := by field_simp
    rw [h2]
    linarith

/-- **Influence on a small square.** Let `B` be in the square of radius `k₀` around `z`, and `V` outside of the square of radius
`4^(M+1) k₀`, where `4^M k₀ + 1 ≤ R`. Then two assignments on `V` change every conditional probability on `B` by at most
`(1 - e^{-C₀})^M e^{C₀}` times its value without `V`, for all pins. -/
theorem FKGLaw.abs_cpr_sub_le_small_square {μ : Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} {R : ℕ}
    (hL : LocalBound C₀ R μ) (z : Site) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {B : Finset Site} (hB : ∀ y ∈ B, latDist y z ≤ k₀) (N : Finset Site)
    (n : Config) (M : ℕ) (hMR : 4 ^ M * k₀ + 1 ≤ R) {V : Finset Site} (hV : ∀ v ∈ V, ((4 ^ (M + 1) * k₀ : ℕ) : ℤ) < latDist v z)
    (ξ ζ ζ' : Config) :
    |cpr μ (N ∪ V) (N.piecewise n ζ) B ξ - cpr μ (N ∪ V) (N.piecewise n ζ') B ξ| ≤
      (1 - Real.exp (-C₀)) ^ M * (Real.exp C₀ * cpr μ N n B ξ) := by
  induction M generalizing V ζ ζ' with
  | zero =>
    have hfar : ∀ y ∈ B, ∀ v ∈ V, (k₀ : ℤ) ≤ 2 * latDist y v := fun y hy v hv => by
      have h1 := latDist_triangle v y z
      have h2 := hB y hy
      have h3 := hV v hv
      rw [latDist_comm v y] at h1
      push_cast at h3
      omega
    have hdis : Disjoint B V := Finset.disjoint_left.2 fun y hy hyV => by
      have := hfar y hy y hyV
      rw [latDist_self] at this
      omega
    rw [pow_zero, one_mul]
    exact h.abs_cpr_sub_le_of_Gam_le N n hdis (hL.gam_le hk₀ (by omega) z N n hB hfar) ξ ζ ζ'
  | succ M ih =>
    set k : ℕ := 4 ^ (M + 1) * k₀ with hk
    have hk4 : 4 ^ (M + 1 + 1) * k₀ = 4 * k := by rw [hk]; ring
    have hkk : 4 ^ M * k₀ ≤ k := by rw [hk, pow_succ]; nlinarith [Nat.zero_le (4 ^ M * k₀)]
    have hk0 : k₀ ≤ k := by
      rw [hk]; exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [hk4] at hV
    have hTV : ∀ y ∈ sph z k, ∀ v ∈ V, ((k + 1 : ℕ) : ℤ) ≤ 2 * latDist y v := fun y hy v hv => by
      have h1 := latDist_triangle v y z
      have h2 := mem_sph.1 hy
      have h3 := hV v hv
      rw [latDist_comm v y] at h1
      push_cast at h3 ⊢
      omega
    have hdTV : Disjoint (sph z k) V := Finset.disjoint_left.2 fun y hy hyV => by
      have := hTV y hy y hyV
      rw [latDist_self] at this
      push_cast at this
      omega
    have hBin : ∀ y ∈ B, y ∈ ball z k := fun y hy => mem_ball.2 (by have := hB y hy; omega)
    have hVout : ∀ v ∈ V, v ∉ ball z k := fun v hv hh => by
      have h1 := hV v hv
      have h2 := mem_ball.1 hh
      push_cast at h1
      omega
    have hBT : Disjoint B (sph z k) := Finset.disjoint_left.2 fun y hy hyT => sph_off hyT (hBin y hy)
    have hBV : Disjoint B V := Finset.disjoint_left.2 fun y hy hyV => hVout y hyV (hBin y hy)
    have hsep := hM (ball z k : Set Site) (N ∪ sph z k) B V hBin hVout fun x y hxy hx hy =>
      Or.inr (Finset.mem_union_right _ (sph_edge hxy hx hy))
    have hin := fun σ τ => ih (by omega) (V := sph z k) (fun v hv => by rw [mem_sph.1 hv]; omega) σ τ
    rw [h.cpr_eq_cex_of_sep N n hBT hBV hsep ξ ζ, h.cpr_eq_cex_of_sep N n hBT hBV hsep ξ ζ']
    have hG : Gam μ N n (sph z k) V ≤ C₀ :=
      hL.gam_le (k := k + 1) (by omega) hMR z N n (fun y hy => by rw [mem_sph.1 hy]; push_cast; rfl) hTV
    refine (h.abs_cex_sub_le_of_Gam_le N n hdTV (FKGLaw.dependsOn_cpr_pins μ N (sph z k) n B ξ) hin hG ζ ζ').trans (le_of_eq ?_)
    rw [pow_succ]; ring

/-- The cross ratio of a small square and a distant set, for all pins. -/
theorem FKGLaw.Gam_small_square_le {μ : Measure Config} (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} {R : ℕ}
    (hL : LocalBound C₀ R μ) (z : Site) {k₀ : ℕ} (hk₀ : 1 ≤ k₀) {B : Finset Site} (hB : ∀ y ∈ B, latDist y z ≤ k₀) (N : Finset Site)
    (n : Config) (M : ℕ) (hMR : 4 ^ M * k₀ + 1 ≤ R) {V : Finset Site} (hV : ∀ v ∈ V, ((4 ^ (M + 1) * k₀ : ℕ) : ℤ) < latDist v z)
    (hsmall : (1 - Real.exp (-C₀)) ^ M * Real.exp C₀ ≤ 1 / 4) :
    Gam μ N n B V ≤ 6 * ((1 - Real.exp (-C₀)) ^ M * Real.exp C₀) := by
  refine h.Gam_le_of_osc N n (Finset.disjoint_left.2 fun y hy hyV => ?_) hsmall fun e ζ ζ' => ?_
  · have h1 := hB y hy
    have h2 := hV y hyV
    have h3 : k₀ ≤ 4 ^ (M + 1) * k₀ := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · rw [mul_assoc]
    exact h.abs_cpr_sub_le_small_square hM hL z hk₀ hB N n M hMR hV _ ζ ζ'

end IsingParticleCounting
