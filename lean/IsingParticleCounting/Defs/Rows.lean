-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Defs.Main

@[expose] public section

/-!
# The rows of the planar model, and the statement of Theorem 2.1

The Hilbert space of a row, its reversible semigroup, the conditional expectations on intervals, and the low-energy projections.
Intervals of a row are the sets `Finset.Ico i j` of integers, their length is `(j - i) / R`. Times are `n / R`.
-/

namespace IsingParticleCounting

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

/-- The sigma-algebra of the spins on `A`. -/
@[reducible] def spinAlg {S : Type*} (A : Set S) : MeasurableSpace (S → Bool) :=
  ⨆ x ∈ A, MeasurableSpace.comap (fun σ : S → Bool => σ x) ⊤

theorem spinAlg_le {S : Type*} (A : Set S) : spinAlg A ≤ (inferInstance : MeasurableSpace (S → Bool)) :=
  iSup₂_le fun x _ => Measurable.comap_le (measurable_pi_apply x)

/-- The set `U` is covered by `p` unit squares. -/
def CoveredBy (R p : ℕ) (U : Set Site) : Prop :=
  ∃ c : Fin p → ℝ × ℝ, ∀ x ∈ U, ∃ i, |(x.1 : ℝ) / R - (c i).1| ≤ 1 / 2 ∧ |(x.2 : ℝ) / R - (c i).2| ≤ 1 / 2

/-- The row of spins at the time `n` (in lattice steps). -/
def rowAt (n : ℤ) (σ : Config) : ℤ → Bool := fun i => σ (i, n)

/-- The law `π_R` of a row. -/
noncomputable def rowLaw (u : ℝ) (R : ℕ) : Measure (ℤ → Bool) := (law u R).map (rowAt 0)

/-- The Hilbert space `L²(π_R)` of a row. -/
abbrev RowSpace (u : ℝ) (R : ℕ) : Type := Lp ℂ 2 (rowLaw u R)

open Classical in
/-- A function of a row, read in the row at the time `n`. (The law is invariant under translations, so this is an isometry.) -/
noncomputable def readRow (u : ℝ) (R : ℕ) (n : ℤ) : RowSpace u R →L[ℂ] Lp ℂ 2 (law u R) :=
  if h : MeasurePreserving (rowAt n) (law u R) (rowLaw u R) then
    (Lp.compMeasurePreservingₗᵢ ℂ (rowAt n) h).toContinuousLinearMap else 0

/-- `e^{-(n/R) H_R}`: the reversible semigroup of the rows over `n` lattice steps, `f ↦ E[f(σ_(n)) | σ_(0)]`. -/
noncomputable def transfer (u : ℝ) (R : ℕ) (n : ℕ) : RowSpace u R →L[ℂ] RowSpace u R :=
  (ContinuousLinearMap.adjoint (readRow u R 0)).comp (readRow u R n)

/-- `E_I`: the conditional expectation given the spins on `I` in the row. -/
noncomputable def rowExp (u : ℝ) (R : ℕ) (I : Set ℤ) : RowSpace u R →L[ℂ] RowSpace u R :=
  (lpMeas ℂ ℂ (spinAlg I) 2 (rowLaw u R)).subtypeL.comp (condExpL2 ℂ ℂ (μ := rowLaw u R) (spinAlg_le I))

open Classical in
/-- The constant function one: the vacuum of the row. -/
noncomputable def rowVac (u : ℝ) (R : ℕ) : RowSpace u R :=
  if h : rowLaw u R Set.univ ≠ ∞ then indicatorConstLp 2 MeasurableSet.univ h 1 else 0

section Spectral
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- `g(T)` for a self-adjoint operator `T` and a continuous real function `g`. -/
noncomputable def funOf (g : ℝ → ℝ) (T : X →L[ℂ] X) : X →L[ℂ] X := cfc g T

/-- The spectral subspace of the self-adjoint operator `T` for `[c, ∞)`: the vectors killed by `g(T)` for every continuous `g`
that vanishes on `[c, ∞)`. -/
noncomputable def specAbove (T : X →L[ℂ] X) (c : ℝ) : Submodule ℂ X :=
  ⨅ g : {g : ℝ → ℝ // Continuous g ∧ ∀ x, c ≤ x → g x = 0}, LinearMap.ker (funOf g.1 T).toLinearMap

theorem isClosed_specAbove (T : X →L[ℂ] X) (c : ℝ) : IsClosed (specAbove T c : Set X) := by
  unfold specAbove
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun g => (funOf g.1 T).isClosed_ker

end Spectral

/-- The vectors with energies in `(0, y]`: orthogonal to the constants, and in the spectral subspace of `e^{-H_R/R}` for
`[e^{-y/R}, ∞)`. -/
noncomputable def lowSpace (u : ℝ) (R : ℕ) (y : ℝ) : Submodule ℂ (RowSpace u R) :=
  (ℂ ∙ rowVac u R)ᗮ ⊓ specAbove (transfer u R 1) (Real.exp (-(y / R)))

theorem isClosed_lowSpace (u : ℝ) (R : ℕ) (y : ℝ) : IsClosed (lowSpace u R y : Set (RowSpace u R)) := by
  unfold lowSpace
  rw [Submodule.coe_inf]
  exact (Submodule.isClosed_orthogonal _).inter (isClosed_specAbove _ _)

instance (u : ℝ) (R : ℕ) (y : ℝ) : CompleteSpace (lowSpace u R y) :=
  (isClosed_lowSpace u R y).completeSpace_coe

/-- `P_R(y)`: the projection onto the energies in `(0, y]`. -/
noncomputable def lowProj (u : ℝ) (R : ℕ) (y : ℝ) : RowSpace u R →L[ℂ] RowSpace u R := (lowSpace u R y).starProjection

open Classical in
/-- The normalized indicator of the assignment `η` on the finite set `I` of a row. For different `η : I → Bool` these are
an orthonormal basis of the functions of the spins on `I`. -/
noncomputable def cellVec (u : ℝ) (R : ℕ) (I : Finset ℤ) (η : ℤ → Bool) : RowSpace u R :=
  if h : MeasurableSet (cyl I η) ∧ rowLaw u R (cyl I η) ≠ ∞ then
    indicatorConstLp 2 h.1 h.2 (((Real.sqrt ((rowLaw u R).real (cyl I η)))⁻¹ : ℝ) : ℂ) else 0

/-- An assignment on `I`, continued by minus spins. -/
def extendOff {S : Type*} [DecidableEq S] (I : Finset S) (η : I → Bool) (x : S) : Bool := if h : x ∈ I then η ⟨x, h⟩ else false

/-- The square of the Hilbert--Schmidt norm of `A E_I` for a finite set `I` of a row. -/
noncomputable def hsSq (u : ℝ) (R : ℕ) (A : RowSpace u R →L[ℂ] RowSpace u R) (I : Finset ℤ) : ℝ :=
  ∑ η : I → Bool, ‖A (cellVec u R I (extendOff I η))‖ ^ 2

/-! ## The uniform estimates on a row in a weak field -/

/-- `a_u(p) = u^(-21/20) + log (2 + p)`. -/
noncomputable def aU (u p : ℝ) : ℝ := u ^ (-(21 / 20 : ℝ)) + Real.log (2 + p)

/-- Part (i), the row gap: at least `7`. -/
def RowGap (u : ℝ) (R : ℕ) : Prop :=
  ∀ f : RowSpace u R, inner ℂ (rowVac u R) f = 0 → ‖transfer u R 1 f‖ ≤ Real.exp (-(7 / R)) * ‖f‖

/-- Part (i), the ratio: if `U` is covered by `p` unit squares and the distance of `V` from `U` is at least `d ≥ C a_u(p)`, the
spins on `U` and `V` are independent up to a relative error `C e^{-cd}`. The set `V` may be infinite: the bound holds for every
event that depends on the spins of `V`, that is, for the density almost everywhere. -/
def RatioMixing (C c u : ℝ) (R : ℕ) : Prop :=
  ∀ (p : ℕ) (U : Finset Site) (V : Set Site) (d : ℝ), CoveredBy R p U → C * aU u p ≤ d →
    (∀ x ∈ U, ∀ y ∈ V, d ≤ siteDist R x y) → ∀ (ξ : Config) (A : Set Config), MeasurableSet[spinAlg V] A →
    |(law u R).real (cyl U ξ ∩ A) - (law u R).real (cyl U ξ) * (law u R).real A| ≤
      C * Real.exp (-c * d) * ((law u R).real (cyl U ξ) * (law u R).real A)

/-- Part (ii), the kernel: at the times `n / R ≥ C a_u(L)` the operator `e^{-tH_R} E_I` has a kernel between `0` and `2` with
respect to `π_R`, for every interval `I` of the length `L`. -/
def KernelBound (C u : ℝ) (R : ℕ) : Prop :=
  ∀ (i j : ℤ) (n : ℕ), i ≤ j → C * aU u ((j - i : ℤ) / R) ≤ (n : ℝ) / R →
    ∃ k : (ℤ → Bool) × (ℤ → Bool) → ℝ, Measurable k ∧ (∀ p, 0 ≤ k p ∧ k p ≤ 2) ∧
      ∀ f : RowSpace u R, ∀ᵐ x ∂(rowLaw u R),
        (transfer u R n (rowExp u R (Finset.Ico i j) f)) x = ∫ z, (k (x, z) : ℂ) * f z ∂(rowLaw u R)

/-- Part (ii), the tail: `‖(1 - E_{I^s}) e^{-tH_R} E_I‖_HS ≤ C e^{-cs}`, where `I^s` contains the sites at distance at most `s`
from `I`. -/
def TailBound (C c u : ℝ) (R : ℕ) : Prop :=
  ∀ (i j : ℤ) (n : ℕ) (s : ℝ) (I' : Set ℤ), i ≤ j → C * aU u ((j - i : ℤ) / R) ≤ (n : ℝ) / R →
    C * aU u ((j - i : ℤ) / R) ≤ s → (∀ x : ℤ, (∃ y ∈ Finset.Ico i j, (|x - y| : ℤ) ≤ s * R) → x ∈ I') →
    hsSq u R (transfer u R n - (rowExp u R I').comp (transfer u R n)) (Finset.Ico i j) ≤ (C * Real.exp (-c * s)) ^ 2

/-- Part (iii): the product of the two end projections at energies in `(0, 9]`. The interval `J = [i, j)` is covered by the left
interval `A = [i, k)` and the right interval `B = [l, j)`, which overlap by `d = (k - l) / R`. -/
def EndsBound (C c u : ℝ) (R : ℕ) : Prop :=
  ∀ i j k l : ℤ, i ≤ l → l ≤ k → k ≤ j → C * aU u ((j - i : ℤ) / R) ≤ ((k - l : ℤ) : ℝ) / R →
    ‖((rowExp u R (Finset.Ico i j) - rowExp u R (Finset.Ico i k)).comp
      (rowExp u R (Finset.Ico i j) - rowExp u R (Finset.Ico l j))).comp (lowProj u R 9)‖ ≤
      C * Real.exp (-c * (((k - l : ℤ) : ℝ) / R))

/-- All parts of the uniform estimates, for one field and one scale. -/
structure RowEstimates (C c u : ℝ) (R : ℕ) : Prop where
  gap : RowGap u R
  ratio : RatioMixing C c u R
  kernel : KernelBound C u R
  tail : TailBound C c u R
  ends : EndsBound C c u R

/-- **Theorem 2.1.** There are constants `c, C > 0`, independent of the field `0 < u ≤ 1`, such that all the estimates hold for
all sufficiently large `R`. The threshold for `R` may depend on `u`. -/
def MixingStatement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ᶠ R : ℕ in atTop, RowEstimates C c u R

end IsingParticleCounting
