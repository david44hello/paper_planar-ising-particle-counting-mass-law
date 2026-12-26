-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.LocalMix
public import IsingParticleCounting.Proofs.PlusBoundary
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.InfluencePin

@[expose] public section

/-!
# The influence of the boundary of a finite set of sites

The bounds for a boundary field on a finite graph, read for the Ising laws in a finite set `Λ` of sites of the square lattice with plus or
minus spins outside: `siteInfl β h Λ x` is the influence on the mean of `σ_x`, `pinInfl β h Λ B` the one on the logarithm of the
probability of plus spins on `B`, and `boxRatio β h Λ` the logarithm of the quotient of the partition functions.
-/

open LatticeGibbs

namespace IsingParticleCounting

/-- The influence of the sign of the boundary of `Λ` on the mean of `σ_x`. -/
noncomputable def siteInfl (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (x : Site) : ℝ :=
  finMean β h Λ (fun _ => true) (fun σ => spin (σ x)) - finMean β h Λ (fun _ => false) (fun σ => spin (σ x))

/-- The influence of the sign of the boundary of `Λ` on the logarithm of the probability of plus spins on `B`. -/
noncomputable def pinInfl (β : ℝ) (h : Site → ℝ) (Λ B : Finset Site) : ℝ :=
  Real.log (finPr β h Λ (fun _ => true) B (fun _ => true) / finPr β h Λ (fun _ => false) B (fun _ => true))

theorem influence_eq (R : ℕ) (g : Site → ℝ) (Λ B : Finset Site) :
    influence R g Λ B = (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ B, siteInfl (betaR R) (scaledField R g) Λ x := rfl

theorem logInfluence_eq (R : ℕ) (g : Site → ℝ) (Λ B : Finset Site) :
    logInfluence R g Λ B = pinInfl (betaR R) (scaledField R g) Λ B := rfl

/-- The field of plus spins outside `Λ`. -/
noncomputable def edgeField (β : ℝ) (Λ : Finset Site) (x : Λ) : ℝ := ∑ _y ∈ nbrs x \ Λ, β

/-- The logarithm of the quotient of the partition functions with plus and minus spins outside `Λ`. -/
noncomputable def boxRatio (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) : ℝ :=
  logZRatio (boxJ (nnCoupling β) Λ) (edgeField β Λ) fun x => h x

variable {β : ℝ} {h : Site → ℝ} {Λ : Finset Site}

theorem bdField_true (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) :
    bdField β h Λ (fun _ => true) = fun x : Λ => h x + edgeField β Λ x := by
  funext x; simp [bdField, edgeField, spin]

theorem bdField_false (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) :
    bdField β h Λ (fun _ => false) = fun x : Λ => h x - edgeField β Λ x := by
  funext x; simp [bdField, edgeField, spin, sub_eq_add_neg]

theorem edgeField_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (x : Λ) : 0 ≤ edgeField β Λ x := Finset.sum_nonneg fun _ _ => hβ

theorem extendBy_mem {τ : Config} (σ : Λ → Bool) {x : Site} (hx : x ∈ Λ) : extendBy Λ τ σ x = σ ⟨x, hx⟩ := dite_eq_left hx

theorem extendBy_notMem {τ : Config} (σ : Λ → Bool) {x : Site} (hx : x ∉ Λ) : extendBy Λ τ σ x = τ x := dite_eq_right hx

theorem finMean_spin (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) {x : Site} (hx : x ∈ Λ) :
    finMean β h Λ τ (fun σ => spin (σ x)) = spinMean (boxJ (nnCoupling β) Λ) (bdField β h Λ τ) ⟨x, hx⟩ := by
  unfold finMean spinMean
  congr 1
  funext σ
  change spin (extendBy Λ τ σ x) = _
  rw [extendBy_mem σ hx]

theorem siteInfl_eq (β : ℝ) (h : Site → ℝ) (x : Λ) :
    siteInfl β h Λ x = spinInfl (boxJ (nnCoupling β) Λ) (edgeField β Λ) (fun y => h y) x := by
  rw [siteInfl, finMean_spin β h Λ _ x.2, finMean_spin β h Λ _ x.2, bdField_true, bdField_false]
  rfl

theorem finPr_true (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) {B : Finset Site} (hB : B ⊆ Λ) :
    finPr β h Λ τ B (fun _ => true) =
      gibbsMean (boxJ (nnCoupling β) Λ) (bdField β h Λ τ) (plusInd (B.subtype (· ∈ Λ))) := by
  unfold finPr finMean
  congr 1
  funext σ
  have hiff : extendBy Λ τ σ ∈ cyl B (fun _ => true) ↔ ∀ x ∈ B.subtype (· ∈ Λ), σ x = true := by
    constructor
    · intro hh x hx
      have := hh x (Finset.mem_subtype.1 hx)
      rwa [extendBy_mem σ x.2] at this
    · intro hh x hx
      rw [extendBy_mem σ (hB hx)]
      exact hh ⟨x, hB hx⟩ (Finset.mem_subtype.2 hx)
  by_cases hσ : extendBy Λ τ σ ∈ cyl B (fun _ => true)
  · rw [Set.indicator_of_mem hσ, plusInd, ite_eq_left (hiff.1 hσ)]
  · rw [Set.indicator_of_notMem hσ, plusInd, ite_eq_right fun hh => hσ (hiff.2 hh)]

theorem pinInfl_eq (β : ℝ) (h : Site → ℝ) {B : Finset Site} (hB : B ⊆ Λ) :
    pinInfl β h Λ B = logPin (boxJ (nnCoupling β) Λ) (edgeField β Λ) (fun x => h x) (B.subtype (· ∈ Λ)) := by
  rw [pinInfl, finPr_true β h Λ _ hB, finPr_true β h Λ _ hB, bdField_true, bdField_false]
  rfl

theorem boxJ_nonneg (hβ : 0 ≤ β) (Λ : Finset Site) (x y : Λ) : 0 ≤ boxJ (nnCoupling β) Λ x y := nnCoupling_nonneg hβ _ _

theorem siteInfl_nonneg (hβ : 0 ≤ β) (h : Site → ℝ) {x : Site} (hx : x ∈ Λ) : 0 ≤ siteInfl β h Λ x := by
  rw [siteInfl_eq β h ⟨x, hx⟩]
  exact spinInfl_nonneg (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) _ _

theorem pinInfl_nonneg (hβ : 0 ≤ β) (hh : ∀ x ∈ Λ, 0 ≤ h x) {B : Finset Site} (hB : B ⊆ Λ) : 0 ≤ pinInfl β h Λ B := by
  rw [pinInfl_eq β h hB]
  exact logPin_nonneg (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) (fun x => hh x x.2) _

theorem pinInfl_anti (hβ : 0 ≤ β) {h' : Site → ℝ} (hh : ∀ x ∈ Λ, 0 ≤ h x) (hhh : ∀ x ∈ Λ, h x ≤ h' x) {B : Finset Site} (hB : B ⊆ Λ) :
    pinInfl β h' Λ B ≤ pinInfl β h Λ B := by
  rw [pinInfl_eq β h hB, pinInfl_eq β h' hB]
  exact logPin_anti (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) (fun x => hh x x.2) (fun x => hhh x x.2) _

theorem pinInfl_biUnion_le (hβ : 0 ≤ β) (hh : ∀ x ∈ Λ, 0 ≤ h x) {ι : Type*} (I : Finset ι) (f : ι → Finset Site) {B : Finset Site}
    (hBΛ : B ⊆ Λ) (hf : ∀ i ∈ I, f i ⊆ Λ) (hB : ∀ x ∈ B, ∃ i ∈ I, x ∈ f i) : pinInfl β h Λ B ≤ ∑ i ∈ I, pinInfl β h Λ (f i) := by
  rw [pinInfl_eq β h hBΛ, Finset.sum_congr rfl fun i hi => pinInfl_eq β h (hf i hi)]
  refine logPin_biUnion_le (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) (fun x => hh x x.2) I (fun i => (f i).subtype (· ∈ Λ)) fun x hx => ?_
  obtain ⟨i, hi, hxi⟩ := hB x (Finset.mem_subtype.1 hx)
  exact ⟨i, hi, Finset.mem_subtype.2 hxi⟩

theorem sum_siteInfl_eq (β : ℝ) (h d : Site → ℝ) (Λ : Finset Site) : ∑ x ∈ Λ, d x * siteInfl β h Λ x =
    ∑ x : Λ, d x * spinInfl (boxJ (nnCoupling β) Λ) (edgeField β Λ) (fun y => h y) x := by
  rw [← Finset.sum_coe_sort Λ]
  exact Finset.sum_congr rfl fun x _ => by rw [siteInfl_eq β h x]

theorem boxRatio_sub_le (hβ : 0 ≤ β) {d : Site → ℝ} (hh : ∀ x ∈ Λ, 0 ≤ h x) (hd : ∀ x ∈ Λ, 0 ≤ d x) :
    boxRatio β (fun x => h x + d x) Λ - boxRatio β h Λ ≤ ∑ x ∈ Λ, d x * siteInfl β h Λ x := by
  rw [sum_siteInfl_eq]
  exact logZRatio_sub_le (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) (fun x => hh x x.2) fun x => hd x x.2

theorem le_boxRatio_sub (hβ : 0 ≤ β) {d : Site → ℝ} (hh : ∀ x ∈ Λ, 0 ≤ h x) (hd : ∀ x ∈ Λ, 0 ≤ d x) :
    ∑ x ∈ Λ, d x * siteInfl β (fun x => h x + d x) Λ x ≤ boxRatio β (fun x => h x + d x) Λ - boxRatio β h Λ := by
  rw [sum_siteInfl_eq]
  exact le_logZRatio_sub (boxJ_nonneg hβ Λ) (edgeField_nonneg hβ Λ) (fun x => hh x x.2) fun x => hd x x.2

theorem boxRatio_zero (β : ℝ) (Λ : Finset Site) : boxRatio β (fun _ => 0) Λ = 0 := logZRatio_zero _ _

theorem siteInfl_zero (β : ℝ) {x : Site} (hx : x ∈ Λ) :
    siteInfl β (fun _ => 0) Λ x = 2 * finMean β (fun _ => 0) Λ (fun _ => true) fun σ => spin (σ x) := by
  rw [siteInfl_eq β _ ⟨x, hx⟩, spinInfl_zero, finMean_spin β _ Λ _ hx, bdField_true]

/-- **A ring of plus spins.** If `T` contains all neighbours of `F` outside `F`, a field on `F` changes the logarithm of the quotient of
the partition functions at most by the influence of the boundary on `T`. -/
theorem boxRatio_sub_le_pinInfl (hβ : 0 ≤ β) {d : Site → ℝ} (hh : ∀ x ∈ Λ, 0 ≤ h x) (hd : ∀ x ∈ Λ, 0 ≤ d x) {F T : Finset Site}
    (hF : F ⊆ Λ) (hT : T ⊆ Λ) (hFT : Disjoint F T) (hnb : ∀ x ∈ F, ∀ y, Adj x y → y ∉ F → y ∈ T) (hdF : ∀ x, x ∉ F → d x = 0) :
    boxRatio β (fun x => h x + d x) Λ - boxRatio β h Λ ≤ pinInfl β h Λ T := by
  rw [pinInfl_eq β h hT]
  refine logZRatio_sub_le_logPin (F := F.subtype (· ∈ Λ)) (boxJ_nonneg hβ Λ) (fun x y => nnCoupling_comm β _ _) (edgeField_nonneg hβ Λ)
    (fun x => hh x x.2) (fun x => hd x x.2) (fun x hx y hy hyT => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_
  · exact nnCoupling_eq_zero fun hxy => hyT (Finset.mem_subtype.2 (hnb x (Finset.mem_subtype.1 hx) y hxy fun hh => hy (Finset.mem_subtype.2 hh)))
  · refine Finset.sum_eq_zero fun y hy => ?_
    exfalso
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hy
    by_cases hyF : y ∈ F
    · exact h2 (hF hyF)
    · exact h2 (hT (hnb x (Finset.mem_subtype.1 hx) y (mem_nbrs.1 h1) hyF))
  · exact hdF x fun hh => hx (Finset.mem_subtype.2 hh)
  · exact Finset.disjoint_left.2 fun x hx hy => Finset.disjoint_left.1 hFT (Finset.mem_subtype.1 hx) (Finset.mem_subtype.1 hy)

end IsingParticleCounting
