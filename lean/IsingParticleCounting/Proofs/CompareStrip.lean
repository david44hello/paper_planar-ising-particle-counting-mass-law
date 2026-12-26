-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.GapSpins
public import IsingParticleCounting.Proofs.PlusBoundary
public import IsingParticleCounting.Proofs.RowSemigroup

@[expose] public section

/-!
# The stationary strip and the plane

Given plus spins on the outer boundary of a long rectangle, the spins inside have the law of the rectangle, and a long rectangle tends to the
stationary strip. The ratio bound does not depend on the length of the rectangle. So the probabilities of assignments in the middle part
of two rows of the strip differ from those of the plane by a small relative error.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology LatticeGibbs TransferGap
open scoped Matrix

variable {u : ℝ} {R : ℕ}

/-- The strip at the scale `R` with `N` active columns. -/
noncomputable def scaledStrip (u : ℝ) (R N : ℕ) : Strip (Fin N → Bool) (Fin N) :=
  rowStrip N (betaR_nonneg R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))

/-- Two pieces of rows of the length `L` are covered by `2 L` unit squares. -/
theorem coveredBy_two_rows {L n : ℕ} (hR : 1 ≤ R) {U : Finset Site}
    (hU : ∀ x ∈ U, (0 ≤ x.1 ∧ x.1 < L * R) ∧ (x.2 = 0 ∨ x.2 = n)) : CoveredBy R (2 * L) (U : Set Site) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hRz : (0 : ℤ) < R := by exact_mod_cast hR
  refine ⟨fun k => (((k.1 % L : ℕ) : ℝ) + 1 / 2, if k.1 < L then 0 else (n : ℝ) / R), fun x hx => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hU x (Finset.mem_coe.1 hx)
  -- the unit interval of the column
  set j : ℕ := (x.1 / R).toNat with hj
  have hj0 : 0 ≤ x.1 / (R : ℤ) := Int.ediv_nonneg h1 hRz.le
  have hjL : j < L := by
    have : x.1 / (R : ℤ) < L := Int.ediv_lt_of_lt_mul hRz h2
    omega
  have hjz : (j : ℤ) = x.1 / R := Int.toNat_of_nonneg hj0
  have hcol : |(x.1 : ℝ) / R - ((j : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    have h4 : (j : ℤ) * R ≤ x.1 := by rw [hjz]; exact Int.ediv_mul_le _ hRz.ne'
    have h5 : x.1 < ((j : ℤ) + 1) * R := by rw [hjz]; exact Int.lt_ediv_add_one_mul_self _ hRz
    have h6 : (j : ℝ) * R ≤ x.1 := by exact_mod_cast h4
    have h7 : (x.1 : ℝ) < ((j : ℝ) + 1) * R := by exact_mod_cast h5
    have h8 : (j : ℝ) ≤ (x.1 : ℝ) / R := (le_div_iff₀ hR0).2 h6
    have h9 : (x.1 : ℝ) / R < (j : ℝ) + 1 := (div_lt_iff₀ hR0).2 h7
    rw [abs_le]
    constructor <;> linarith
  rcases h3 with h3 | h3
  · refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · simpa only [Nat.mod_eq_of_lt hjL] using hcol
    · simp [hjL, h3]
  · refine ⟨⟨j + L, by omega⟩, ?_, ?_⟩
    · simpa only [Nat.add_mod_right, Nat.mod_eq_of_lt hjL] using hcol
    · have : ¬ j + L < L := by omega
      simp only [this, ite_false, h3]
      simp

/-- **The strip and the plane**: the probabilities of assignments in the middle part of two rows. -/
theorem strip_ratio {C c : ℝ} (hu : 0 ≤ u) (hR : 1 ≤ R) {L D n N : ℕ} (hN : N = (L + 2 * D) * R) (hL : 1 ≤ L) (hn : 1 ≤ n)
    (h : RatioMixing C c u R) (hD : C * aU u ((2 * L : ℕ) : ℝ) ≤ D) {U : Finset Site}
    (hU : ∀ x ∈ U, (0 ≤ x.1 ∧ x.1 < L * R) ∧ (x.2 = 0 ∨ x.2 = n)) (ξ : Config) (f g : (Fin N → Bool) → ℝ)
    (hfg : ∀ σ, (cyl U ξ).indicator (fun _ => (1 : ℝ)) σ =
      f (rowPiece (-((D * R : ℕ) : ℤ)) N 0 σ) * g (rowPiece (-((D * R : ℕ) : ℤ)) N (0 + (n : ℤ)) σ)) :
    |∑ ζ, (scaledStrip u R N).π ζ * f ζ * (((scaledStrip u R N).P ^ n) *ᵥ g) ζ - pr (law u R) U ξ| ≤
      C * Real.exp (-c * D) * pr (law u R) U ξ := by
  classical
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  set a : ℤ := -((D * R : ℕ) : ℤ) with ha
  have hNz : (N : ℤ) = L * R + 2 * (D * R : ℕ) := by rw [hN]; push_cast; ring
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by rw [hN]; positivity)
  obtain ⟨μ, hμ, he⟩ := exists_law hu R
  have hlim := tendsto_boxMean_rect (betaR_nonneg R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ))) a 0 hN1 f g hn
  refine le_of_tendsto (hlim.sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop (D * R)] with M hM
  set Λ : Finset Site := rect a (0 - (M : ℤ)) N (M + n + 1 + M) with hΛ
  have hUΛ : U ⊆ Λ := fun x hx => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hU x hx
    rw [hΛ, mem_rect]
    push_cast
    push_cast at hNz ha
    rcases h3 with h3 | h3 <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hF : DependsOn ((cyl U ξ).indicator fun _ => (1 : ℝ)) (Λ : Set Site) := dependsOn_mono hUΛ (dependsOn_indicator_cyl U ξ)
  have h1 := cex_outerBdry (betaR_nonneg R) (field_nonneg hu R) hμ Λ hF
  rw [← he] at h1
  have h2 : (fun σ => f (rowPiece a N 0 σ) * g (rowPiece a N (0 + (n : ℤ)) σ)) = (cyl U ξ).indicator fun _ => (1 : ℝ) :=
    funext fun σ => (hfg σ).symm
  rw [h2, ← h1]
  -- the distance from the boundary of the rectangle
  have hdist : ∀ x ∈ U, ∀ y ∈ (outerBdry Λ : Set Site), (D : ℝ) ≤ siteDist R x y := by
    intro x hx y hy
    obtain ⟨⟨h3, h4⟩, h5⟩ := hU x hx
    have hy' := (mem_outerBdry.1 (Finset.mem_coe.1 hy)).1
    rw [hΛ, mem_rect] at hy'
    unfold siteDist
    rw [le_div_iff₀ hR0]
    have h6 : ((D * R : ℕ) : ℤ) ≤ max |x.1 - y.1| |x.2 - y.2| := by
      have hLR : (0 : ℤ) ≤ (L : ℤ) * R := by positivity
      have hMz : ((D * R : ℕ) : ℤ) ≤ M := by exact_mod_cast hM
      push_cast at hy'
      rw [le_max_iff, le_abs, le_abs]
      generalize ((D * R : ℕ) : ℤ) = d at *
      generalize (L : ℤ) * R = l at *
      omega
    exact_mod_cast h6
  have hV : MeasurableSet[spinAlg (outerBdry Λ : Set Site)] (cyl (outerBdry Λ) fun _ => true) :=
    measurableSet_spinAlg_cyl (fun x hx => hx) _
  have h3 := h (2 * L) U (outerBdry Λ : Set Site) D (coveredBy_two_rows hR hU) hD hdist ξ _ hV
  have hpos : 0 < (law u R).real (cyl (outerBdry Λ) fun _ => true) := (law_fkg hu R).pos _ _
  have h4 : ∫ σ in cyl (outerBdry Λ) fun _ => true, (cyl U ξ).indicator (fun _ => (1 : ℝ)) σ ∂(law u R) =
      (law u R).real (cyl U ξ ∩ cyl (outerBdry Λ) fun _ => true) := by
    rw [integral_indicator_const _ (measurableSet_cyl U ξ), smul_eq_mul, mul_one, measureReal_restrict_apply (measurableSet_cyl U ξ)]
  rw [cex, h4]
  change |(law u R).real _ / (law u R).real _ - (law u R).real (cyl U ξ)| ≤ _ * (law u R).real (cyl U ξ)
  generalize (law u R).real (cyl (outerBdry Λ) fun _ => true) = q at *
  generalize (law u R).real (cyl U ξ ∩ cyl (outerBdry Λ) fun _ => true) = r at *
  generalize (law u R).real (cyl U ξ) = p at *
  have h5 : r / q - p = (r - p * q) / q := by field_simp
  rw [h5, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact h3.trans_eq (by ring)

end IsingParticleCounting
