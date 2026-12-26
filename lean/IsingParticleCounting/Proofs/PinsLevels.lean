-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.PinsBox

@[expose] public section

/-!
# Several separators around a set

`Shells R A K J b`: around a finite set `A` of centres, the sets `b i j`, `j ∈ J i`, in unit squares cover the outer boundary of the union
of the squares of radius `K i`. If the cross ratios of the patches of a separator and the spins beyond the next one have a sum at most
`q`, we call the separator good. Each good separator contracts the influence of distant spins on the centres by the factor `q`
(`FKGLaw.abs_cpr_sub_le_levels`).
-/

open MeasureTheory

namespace IsingParticleCounting

variable {μ : Measure Config}

/-- The outer boundaries of the unions of squares of radii `K 0 < K 1 < …` around the centres in `A`, covered by unit patches. -/
structure Shells (R : ℕ) (A : Finset Site) (K : ℕ → ℕ) {ι : Type*} (J : ℕ → Finset ι) (b : ℕ → ι → Finset Site) : Prop where
  covered : ∀ i, ∀ j ∈ J i, CoveredBy R 1 (b i j : Set Site)
  far : ∀ i, ∀ j ∈ J i, ∀ y ∈ b i j, ∀ a ∈ A, (K i : ℤ) + 1 ≤ latDist y a
  near : ∀ i, ∀ j ∈ J i, ∀ y ∈ b i j, ∃ a ∈ A, latDist y a ≤ K i + 1
  edge : ∀ i x y, Adj x y → (∃ a ∈ A, latDist x a ≤ K i) → (¬ ∃ a ∈ A, latDist y a ≤ K i) → y ∈ (J i).biUnion (b i)

theorem exists_shells {R : ℕ} (hR : 1 ≤ R) (A : Finset Site) (K : ℕ → ℕ) :
    ∃ (J : ℕ → Finset (Site × (Bool × Bool) × ℕ)) (b : ℕ → Site × (Bool × Bool) × ℕ → Finset Site), Shells R A K J b ∧
      (∀ i, (J i).card ≤ A.card * (4 * (2 * (K i + 1) / R + 1))) ∧ ∀ i, ∀ j ∈ J i, (b i j).Nonempty := by
  classical
  choose J b hJ h1 h2 h3 using fun i => exists_shell_cover hR A (K i)
  refine ⟨fun i => (J i).filter fun j => (b i j).Nonempty, b,
    { covered := fun i j hj => h1 i j (Finset.mem_filter.1 hj).1
      far := fun i j hj y hy => (h2 i j (Finset.mem_filter.1 hj).1 y hy).1
      near := fun i j hj y hy => (h2 i j (Finset.mem_filter.1 hj).1 y hy).2
      edge := fun i x y hxy hx hy => ?_ }, fun i => (Finset.card_filter_le _ _).trans (hJ i), fun i j hj => (Finset.mem_filter.1 hj).2⟩
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 (h3 i x y hxy hx hy)
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨hj, y, hyj⟩, hyj⟩

/-- **Contraction by good separators.** Let `B` be in the unit square around a centre. If the good separators have the factor `q`, two
assignments on a set `W` beyond the radius `K i` change every conditional probability on `B` by at most `q^g e^{C₀}` times its value
without `W`, where `g` is the number of the good separators below `i`. -/
theorem FKGLaw.abs_cpr_sub_le_levels (h : FKGLaw μ) (hM : MarkovLaw μ) {C₀ : ℝ} {R : ℕ} (hL : LocalBound C₀ R μ) (hR : 1 ≤ R)
    {A : Finset Site} {K : ℕ → ℕ} (hK : ∀ i, K i < K (i + 1)) (hK0 : 2 * R ≤ K 0) {ι : Type*} {J : ℕ → Finset ι}
    {b : ℕ → ι → Finset Site} (hS : Shells R A K J b) (N : Finset Site) (n : Config) {B : Finset Site} {a : Site} (ha : a ∈ A)
    (hB : ∀ y ∈ B, latDist y a ≤ R) (good : ℕ → Prop) [DecidablePred good] {q : ℝ}
    (hgood : ∀ i, good i → ∀ W : Finset Site, (∀ w ∈ W, ∀ a ∈ A, (K (i + 1) : ℤ) < latDist w a) →
      ∑ j ∈ J i, Gam μ N n (b i j) W ≤ q) (ξ : Config) (i : ℕ) (W : Finset Site) (hW : ∀ w ∈ W, ∀ a ∈ A, (K i : ℤ) < latDist w a)
    (ζ ζ' : Config) :
    |cpr μ (N ∪ W) (N.piecewise n ζ) B ξ - cpr μ (N ∪ W) (N.piecewise n ζ') B ξ| ≤
      q ^ ((Finset.range i).filter good).card * (Real.exp C₀ * cpr μ N n B ξ) := by
  have hKi : ∀ i, 2 * R ≤ K i := fun i => by
    induction i with
    | zero => exact hK0
    | succ i ih => exact ih.trans (hK i).le
  have hBW : ∀ (i : ℕ) (W : Finset Site), (∀ w ∈ W, ∀ a ∈ A, (K i : ℤ) < latDist w a) → ∀ y ∈ B, ∀ w ∈ W, (R : ℤ) < latDist y w := by
    intro i W hW y hy w hw
    have h1 := latDist_triangle w y a
    have h2 := hW w hw a ha
    have h3 := hB y hy
    have h4 := hKi i
    rw [latDist_comm w y] at h1
    omega
  have hdis : ∀ (i : ℕ) (W : Finset Site), (∀ w ∈ W, ∀ a ∈ A, (K i : ℤ) < latDist w a) → Disjoint B W := fun i W hW =>
    Finset.disjoint_left.2 fun y hy hyW => by
      have := hBW i W hW y hy y hyW
      rw [latDist_self] at this
      omega
  induction i generalizing W ζ ζ' with
  | zero =>
    rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    refine h.abs_cpr_sub_le_of_Gam_le N n (hdis 0 W hW) (hL.gam_le hR le_rfl a N n hB fun y hy w hw => ?_) ξ ζ ζ'
    have := hBW 0 W hW y hy w hw
    omega
  | succ i ih =>
    have hWi : ∀ w ∈ W, ∀ a ∈ A, (K i : ℤ) < latDist w a := fun w hw a ha => by
      have h1 := hW w hw a ha
      have h2 := hK i
      omega
    by_cases hg : good i
    · set T := (J i).biUnion (b i) with hT
      have hTK : ∀ y ∈ T, ∀ a ∈ A, (K i : ℤ) < latDist y a := fun y hy a ha => by
        obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.1 hy
        have := hS.far i j hj y hyj a ha
        omega
      have hbW : ∀ j ∈ J i, Disjoint (b i j) W := fun j hj => Finset.disjoint_left.2 fun y hy hyW => by
        obtain ⟨a', ha', h1⟩ := hS.near i j hj y hy
        have h2 := hW y hyW a' ha'
        have h3 := hK i
        omega
      have hsep := hM {x | ∃ a ∈ A, latDist x a ≤ K i} (N ∪ T) B W
        (fun y hy => ⟨a, ha, by have h1 := hB y hy; have h2 := hKi i; omega⟩)
        (fun w hw => by
          rintro ⟨a', ha', h1⟩
          have := hWi w hw a' ha'
          omega)
        fun x y hxy hx hy => Or.inr (Finset.mem_union_right _ (hS.edge i x y hxy hx hy))
      rw [h.cpr_eq_cex_of_sep N n (hdis i T hTK) (hdis i W hWi) hsep ξ ζ,
        h.cpr_eq_cex_of_sep N n (hdis i T hTK) (hdis i W hWi) hsep ξ ζ']
      refine (h.abs_cex_sub_le_of_sum N n W (J i) (b i) hbW (FKGLaw.dependsOn_cpr_pins μ N T n B ξ) (fun σ τ => ih T hTK σ τ)
        (hgood i hg W hW) ζ ζ').trans (le_of_eq ?_)
      rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left hg, Finset.card_insert_of_notMem (by simp), pow_succ]
      ring
    · rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hg]
      exact ih W hWi ζ ζ'

end IsingParticleCounting
