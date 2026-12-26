-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Rows
public import IsingParticleCounting.External.FoundationA.Weak
public import IsingParticleCounting.External.Strip.ScaleHierarchy
public import IsingParticleCounting.Defs.Main
public import IsingParticleCounting.Proofs.FKGLaw

@[expose] public section

/-!
# Properties of a law of planar spins that enter the mixing estimates

Everything is stated for a measure `μ` on the configurations of the plane and a scale `R` (lattice steps per unit length).
-/

namespace IsingParticleCounting

open MeasureTheory

/-- Nearest neighbours in the square lattice. -/
def Adj (x y : Site) : Prop := |x.1 - y.1| + |x.2 - y.2| = 1

/-- The Markov property: if every bond between a region `D` and its complement has an end in the finite set `S`, the spins on `U ⊆ D`
and on `V ⊆ Dᶜ` are independent given the spins on `S`. The sets `U` and `V` may meet `S`. -/
def MarkovLaw (μ : Measure Config) : Prop :=
  ∀ (D : Set Site) (S U V : Finset Site), (∀ x ∈ U, x ∈ D) → (∀ x ∈ V, x ∉ D) →
    (∀ x y, Adj x y → x ∈ D → y ∉ D → x ∈ S ∨ y ∈ S) →
    ∀ σ : Config, pr μ (S ∪ U ∪ V) σ * pr μ S σ = pr μ (S ∪ U) σ * pr μ (S ∪ V) σ

/-- Bounded cross ratios at every scale `r ≤ 1`, for all pins: `Γ_n(U, V) ≤ C₀` if `U` lies in a square of radius `r` and the distance
of `U` and `V` is at least `r / 2`. -/
def LocalBound (C₀ : ℝ) (R : ℕ) (μ : Measure Config) : Prop :=
  ∀ (r : ℝ) (x : Site) (N U V : Finset Site) (n : Config), (R : ℝ)⁻¹ ≤ r → r ≤ 1 → (∀ y ∈ U, siteDist R x y ≤ r) →
    FarApart R (r / 2) U V → Gam μ N n U V ≤ C₀

/-- `Y(s) ≤ y`: for constant signs on one unit patch `U` and on a set `V` at distance at least `s`, the joint probability is the
product of the probabilities up to the relative error `y`. -/
def PatchRatio (R : ℕ) (μ : Measure Config) (s y : ℝ) : Prop :=
  ∀ U V : Finset Site, CoveredBy R 1 (U : Set Site) → FarApart R s U V → ∀ b c : Bool,
    |pr μ (U ∪ V) (two U b c) - pr μ U (fun _ => b) * pr μ V (fun _ => c)| ≤ y * (pr μ U (fun _ => b) * pr μ V (fun _ => c))

/-- `K(s) ≤ y`: the same for two unit patches. -/
def TwoPatchRatio (R : ℕ) (μ : Measure Config) (s y : ℝ) : Prop :=
  ∀ U V : Finset Site, CoveredBy R 1 (U : Set Site) → CoveredBy R 1 (V : Set Site) → FarApart R s U V → ∀ b c : Bool,
    |pr μ (U ∪ V) (two U b c) - pr μ U (fun _ => b) * pr μ V (fun _ => c)| ≤ y * (pr μ U (fun _ => b) * pr μ V (fun _ => c))

/-- The ratio bound of the main estimate, for a general law. -/
def RatioMixingOf (μ : Measure Config) (C c u : ℝ) (R : ℕ) : Prop :=
  ∀ (p : ℕ) (U : Finset Site) (V : Set Site) (d : ℝ), CoveredBy R p U → C * aU u p ≤ d →
    (∀ x ∈ U, ∀ y ∈ V, d ≤ siteDist R x y) → ∀ (ξ : Config) (A : Set Config), MeasurableSet[spinAlg V] A →
    |μ.real (cyl U ξ ∩ A) - μ.real (cyl U ξ) * μ.real A| ≤ C * Real.exp (-c * d) * (μ.real (cyl U ξ) * μ.real A)

theorem ratioMixing_iff (C c u : ℝ) (R : ℕ) : RatioMixing C c u R ↔ RatioMixingOf (law u R) C c u R := Iff.rfl

theorem PatchRatio.mono {R : ℕ} {μ : Measure Config} {s y y' : ℝ} (h : PatchRatio R μ s y) (hy : y ≤ y') : PatchRatio R μ s y' :=
  fun U V h1 h2 b c => (h U V h1 h2 b c).trans (mul_le_mul_of_nonneg_right hy (mul_nonneg measureReal_nonneg measureReal_nonneg))

theorem mem_sqr {x y : Site} {k : ℕ} : y ∈ sqr x k ↔ max |x.1 - y.1| |x.2 - y.2| ≤ (k : ℤ) := by
  simp only [sqr, Finset.mem_product, Finset.mem_Icc, max_le_iff, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem mem_Qr {R : ℕ} (hR : 1 ≤ R) {r : ℝ} (hr : 0 ≤ r) {x y : Site} : y ∈ Qr R r x ↔ siteDist R x y ≤ r := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h0 : 0 ≤ max |x.1 - y.1| |x.2 - y.2| := le_max_of_le_left (abs_nonneg _)
  rw [Qr, mem_sqr, siteDist, div_le_iff₀ hR0, Int.natCast_floor_eq_floor (by positivity : (0 : ℝ) ≤ r * R), Int.le_floor]

end IsingParticleCounting
