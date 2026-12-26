-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

/-!
# Theorem 1.1: statement

D. Goel, *Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling
Limit*. Theorem numbers as in version 1.

This file needs nothing but Mathlib. It contains all definitions that the theorem uses, word for word as in
`IsingParticleCounting/Defs/Main.lean`, and the theorem with an open proof. The library proves it from the hypotheses that stand in the
statement. The hypotheses are results of other papers:
* `PartFourInputs`: bounds for Ising laws in finite sets near the critical temperature,
* `PartPInputs constWidths`: the spontaneous magnetization of the plane without a field, and estimates for the transfer matrix of a strip of
  fixed half-width in a weak field,
* `WeakFieldMasses`: isolated masses, the existence of the `j`th particle for small fields, and the upper bounds of the mass shifts,
* `WignerRealization`: the irreducible representations of the connected Poincaré group in two dimensions with positive mass.
`ScalingTheory u` is the theory of the scaling limit at the field `u`. Its existence is cited, too.

Lattice sites are pairs `(space, time)`. Lengths in the statements are in units of `R` lattice steps.
-/

/-! ## Ising laws in finite sets and their limits -/

namespace LatticeGibbs

open Filter Topology MeasureTheory

/-- The value `±1` of a Boolean spin. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

section Finite
variable {V : Type*} [Fintype V]

/-- The exponent `½ ∑_{u,v} J_{uv} σ_u σ_v + ∑_u g_u σ_u` of the Gibbs weight. For a symmetric `J` with zero diagonal each pair counts once. -/
noncomputable def interaction (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + ∑ u, g u * spin (σ u)

/-- The Gibbs weight. -/
noncomputable def weight (J : V → V → ℝ) (g : V → ℝ) (σ : V → Bool) : ℝ := Real.exp (interaction J g σ)

variable [DecidableEq V]

/-- The partition function. -/
noncomputable def partitionFn (J : V → V → ℝ) (g : V → ℝ) : ℝ := ∑ σ : V → Bool, weight J g σ

/-- The mean of `F` under the Gibbs law. -/
noncomputable def gibbsMean (J : V → V → ℝ) (g : V → ℝ) (F : (V → Bool) → ℝ) : ℝ := (∑ σ : V → Bool, weight J g σ * F σ) / partitionFn J g

end Finite

/-- Free boundary conditions, or plus spins outside. -/
inductive Boundary where
  | free
  | plus
deriving DecidableEq

section Boxes
variable {S : Type*}

/-- `F` depends on finitely many spins. -/
def Local (F : (S → Bool) → ℝ) : Prop := ∃ A : Finset S, ∀ σ τ : S → Bool, (∀ x ∈ A, σ x = τ x) → F σ = F τ

/-- The couplings inside the finite set `Λ`. -/
def boxJ (J : S → S → ℝ) (Λ : Finset S) (x y : Λ) : ℝ := J x y

/-- The field in `Λ`: with plus spins outside, the couplings to the outside act as a field. -/
noncomputable def boxField (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S) (x : Λ) : ℝ :=
  match b with
  | .free => h x
  | .plus => h x + ((∑' y, J x y) - ∑ y ∈ Λ, J x y)

variable [DecidableEq S]

/-- A configuration in `Λ`, continued by plus spins. -/
def extend (Λ : Finset S) (σ : Λ → Bool) (x : S) : Bool := if hx : x ∈ Λ then σ ⟨x, hx⟩ else true

/-- The mean of `F` in the finite set `Λ`. -/
noncomputable def boxMean (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (Λ : Finset S) (F : (S → Bool) → ℝ) : ℝ :=
  gibbsMean (boxJ J Λ) (boxField J b h Λ) (fun σ => F (extend Λ σ))

/-- `μ` is the limit of the laws in the finite sets `Λ`, `Λ` increasing to all of `S`, for every function of finitely many spins. -/
def IsLimit (J : S → S → ℝ) (b : Boundary) (h : S → ℝ) (μ : ProbabilityMeasure (S → Bool)) : Prop :=
  ∀ F, Local F → Tendsto (fun Λ => boxMean J b h Λ F) atTop (𝓝 (∫ σ, F σ ∂(μ : Measure (S → Bool))))

end Boxes

end LatticeGibbs

namespace IsingParticleCounting

/-! ## The Airy function and the constants -/

/-- The coefficients of `x^(3n)` in the first Airy power series: `a₀ = 1`, `a_{n+1} = a_n / ((3n+3)(3n+2))`. -/
noncomputable def airyA : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyA n / (((3 * (n + 1) : ℕ) : ℝ) * (((3 * (n + 1) - 1 : ℕ) : ℝ)))

/-- The coefficients of `x^(3n+1)` in the second Airy power series: `b₀ = 1`, `b_{n+1} = b_n / ((3n+4)(3n+3))`. -/
noncomputable def airyB : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyB n / (((3 * (n + 1) + 1 : ℕ) : ℝ) * (((3 * (n + 1) : ℕ) : ℝ)))

/-- Fundamental Airy solution `f(x) = ∑_{n≥0} a_n x^{3n}` with `f(0) = 1`, `f'(0) = 0`. -/
noncomputable def airyF (x : ℝ) : ℝ := ∑' n : ℕ, airyA n * x ^ (3 * n)

/-- Fundamental Airy solution `g(x) = ∑_{n≥0} b_n x^{3n+1}` with `g(0) = 0`, `g'(0) = 1`. -/
noncomputable def airyG (x : ℝ) : ℝ := ∑' n : ℕ, airyB n * x ^ (3 * n + 1)

/-- Standard Airy normalization constant `c₁ = 1 / (3^{2/3} Γ(2/3)) = Ai(0)`. -/
noncomputable def airyC1 : ℝ := ((3 : ℝ) ^ (2 / 3 : ℝ) * Real.Gamma (2 / 3))⁻¹

/-- Standard Airy normalization constant `c₂ = 1 / (3^{1/3} Γ(1/3)) = -Ai'(0)`. -/
noncomputable def airyC2 : ℝ := ((3 : ℝ) ^ (1 / 3 : ℝ) * Real.Gamma (1 / 3))⁻¹

/-- Real Airy function of the first kind `Ai(x) = c₁ f(x) - c₂ g(x)`. -/
noncomputable def airyAi (x : ℝ) : ℝ := airyC1 * airyF x - airyC2 * airyG x

/-- Planar Ising critical inverse temperature `β_c = (1/2) log(1 + √2)`. -/
noncomputable def betaC : ℝ := (1 / 2 : ℝ) * Real.log (1 + Real.sqrt 2)

/-- Near-critical inverse temperature `β_R = β_c + 1 / R`. -/
noncomputable def betaR (R : ℝ) : ℝ := betaC + 1 / R

/-- Kramers-Wannier dual coupling `β^*(β) = (1/2) log(coth β) = (1/2) log(cosh β / sinh β)`. -/
noncomputable def betaStar (β : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh β / Real.sinh β)

/-- Exact zero-field single-wall mass / interface tension `κ = 4`. -/
def kappa : ℝ := 4

/-- Exact zero-field two-wall threshold `μ = 2 κ = 8`. -/
def mu : ℝ := 2 * kappa

/-- Exact spontaneous magnetization amplitude `M_0 = (8 √2)^{1/8}`. -/
noncomputable def M0 : ℝ := (8 * Real.sqrt 2) ^ (1 / 8 : ℝ)

/-- Exact finite-`R` axial inverse correlation length `κ_R = 2 R (β_R - β^*(β_R))`. -/
noncomputable def kappaR (R : ℝ) : ℝ := 2 * R * (betaR R - betaStar (betaR R))

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

/-! ## Airy levels -/

/-- The zeros of `s ↦ Ai(-s)` on `(0, ∞)` in increasing order: `airyZero (j+1)` is the next zero after `airyZero j`,
and `airyZero 0 = 0`. So `-airyZero j` is the `j`th negative zero of the Airy function, `j ≥ 1`. -/
noncomputable def airyZero : ℕ → ℝ
  | 0 => 0
  | j + 1 => sInf {s : ℝ | airyZero j < s ∧ airyAi (-s) = 0}

/-- The Airy levels `λ_j = z_j (2 M₀)^(2/3) κ^(-1/3)`, `j ≥ 1`. -/
noncomputable def airyLevel (j : ℕ) : ℝ := airyZero j * (2 * M0) ^ (2 / 3 : ℝ) * kappa ^ (-(1 / 3 : ℝ))

/-! ## The lattice model -/

/-- Sites of the square lattice: `(space, time)`. -/
abbrev Site := ℤ × ℤ

/-- Spin configurations, `true` for `+1` and `false` for `-1`. -/
abbrev Config := Site → Bool

/-- The nearest-neighbour coupling `β`. -/
noncomputable def nnCoupling (β : ℝ) (x y : Site) : ℝ := if |x.1 - y.1| + |x.2 - y.2| = 1 then β else 0

open Classical in
/-- The infinite-volume law with weights `exp (β ∑ σ_x σ_y + h ∑ σ_x)`: the limit of the laws in finite sets with plus spins
outside, on every finite set of sites. (The limit exists for `β, h ≥ 0`.) -/
noncomputable def plusLaw (β h : ℝ) : Measure Config :=
  if H : ∃ μ : ProbabilityMeasure Config, LatticeGibbs.IsLimit (nnCoupling β) .plus (fun _ => h) μ then
    (H.choose : Measure Config) else 0

/-- The law at the scale `R`: inverse temperature `β_c + 1/R` and field `u R^(-15/8)`. -/
noncomputable def law (u : ℝ) (R : ℕ) : Measure Config := plusLaw (betaR R) (u * (R : ℝ) ^ (-(15 / 8 : ℝ)))

/-- The lattice field `X_R(f) = R^(-15/8) ∑_x f(x/R) σ_x`. -/
noncomputable def latticeField (R : ℕ) (f : ℝ × ℝ → ℝ) (σ : Config) : ℝ :=
  (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ᶠ x : Site, f ((x.1 : ℝ) / R, (x.2 : ℝ) / R) * LatticeGibbs.spin (σ x)

/-- The configurations that agree with `ξ` on the finite set `A`. -/
def cyl {S : Type*} (A : Finset S) (ξ : S → Bool) : Set (S → Bool) := {σ | ∀ x ∈ A, σ x = ξ x}

/-- The distance of two sites in the maximum norm, in units of `R` lattice steps. -/
noncomputable def siteDist (R : ℕ) (x y : Site) : ℝ := (max |x.1 - y.1| |x.2 - y.2| : ℤ) / (R : ℝ)

/-! ## The theory of the scaling limit -/

/-- Points of the plane `(space, time)`, and momenta `(momentum, energy)`. -/
abbrev Vec := ℝ × ℝ

/-- Test functions: smooth, with compact support. -/
def IsTest (f : Vec → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f

/-- Test functions with support at positive times. -/
def IsPosTest (f : Vec → ℝ) : Prop := IsTest f ∧ tsupport f ⊆ {x | 0 < x.2}

/-- The reflection of the time. -/
def reflectTime (x : Vec) : Vec := (x.1, -x.2)

/-- The translate of a test function by `a`. -/
def translate (a : Vec) (f : Vec → ℝ) : Vec → ℝ := fun x => f (x - a)

/-- Continuous functions of at most polynomial growth. -/
def PolyGrowth {d : ℕ} (F : (Fin d → ℝ) → ℂ) : Prop :=
  Continuous F ∧ ∃ (C : ℝ) (N : ℕ), ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ N

/-- The Minkowski product; the second component is the energy or the time. -/
def mink (k a : Vec) : ℝ := k.2 * a.2 - k.1 * a.1

/-- The mass `(E² - p²)^(1/2)` of an energy-momentum vector with `p² ≤ E²`. -/
noncomputable def massOf (k : Vec) : ℝ := Real.sqrt (k.2 ^ 2 - k.1 ^ 2)

/-- The energy `(m² + p²)^(1/2)` of a particle of mass `m`. -/
noncomputable def omega (m p : ℝ) : ℝ := Real.sqrt (m ^ 2 + p ^ 2)

/-- The boost with the rapidity `η`. -/
noncomputable def boostMap (η : ℝ) (k : Vec) : Vec :=
  (Real.cosh η * k.1 + Real.sinh η * k.2, Real.sinh η * k.1 + Real.cosh η * k.2)

/-- Two space-time points are spacelike to each other. -/
def Spacelike (x y : Vec) : Prop := (x.2 - y.2) ^ 2 < (x.1 - y.1) ^ 2

/-- The theory of the scaling limit `R → ∞` (through integers) at the field `u`: the Hilbert space, the vacuum, the Hamiltonian, the
representation of the connected Poincaré group, and the joint spectral projections of momentum and energy. Scalar products of functionals
of the Euclidean field at positive times are the limits of the lattice expectations. The existence and these properties are Theorem 8.1
with Section 3 of D. Goel, *Two-Dimensional Ising and φ⁴ Field Theories Consist Entirely of Particles in a Magnetic Field and in the
Symmetric Phase*, doi:10.5281/zenodo.25610937. Only what is listed here is used: of the boosts, that they are a strongly continuous
unitary representation with the right covariance of the translations. -/
structure ScalingTheory (u : ℝ) where
  /-- the Hilbert space -/
  H : Type
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the vacuum `Ω` -/
  vac : H
  /-- `F(X(f₁), …, X(f_d)) Ω` for tests at positive Euclidean times -/
  locVec : ∀ d : ℕ, (Fin d → Vec → ℝ) → ((Fin d → ℝ) → ℂ) → H
  /-- `e^{-tH}` -/
  heat : ℝ → H →L[ℂ] H
  /-- the translations `U(a) = exp i (a⁰ H - a¹ P)` -/
  U : Vec → H →L[ℂ] H
  /-- the boosts -/
  boost : ℝ → H →L[ℂ] H
  /-- the spectral projections of momentum and energy -/
  E : Set Vec → H →L[ℂ] H
  /-- the spectral measure of momentum and energy in a vector -/
  spec : H → Measure Vec
  vac_norm : ‖vac‖ = 1
  /-- scalar products are limits of lattice expectations -/
  locVec_inner : ∀ (d d' : ℕ) (f : Fin d → Vec → ℝ) (f' : Fin d' → Vec → ℝ) (F : (Fin d → ℝ) → ℂ) (F' : (Fin d' → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) → (∀ i, IsPosTest (f' i)) → PolyGrowth F → PolyGrowth F' →
    Tendsto (fun R : ℕ => ∫ σ, star (F fun i => latticeField R (fun x => f i (reflectTime x)) σ) *
      F' (fun i => latticeField R (f' i) σ) ∂(law u R)) atTop (𝓝 ⟪locVec d f F, locVec d' f' F'⟫_ℂ)
  locVec_one : ∀ f, locVec 0 f (fun _ => 1) = vac
  locVec_dense : (Submodule.span ℂ {v | ∃ (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ),
    (∀ i, IsPosTest (f i)) ∧ PolyGrowth F ∧ v = locVec d f F}).topologicalClosure = ⊤
  heat_locVec : ∀ (t : ℝ) (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ), 0 ≤ t → (∀ i, IsPosTest (f i)) → PolyGrowth F →
    heat t (locVec d f F) = locVec d (fun i => translate (0, t) (f i)) F
  U_locVec : ∀ (a : ℝ) (d : ℕ) (f : Fin d → Vec → ℝ) (F : (Fin d → ℝ) → ℂ), (∀ i, IsPosTest (f i)) → PolyGrowth F →
    U (a, 0) (locVec d f F) = locVec d (fun i => translate (a, 0) (f i)) F
  /-- a strongly continuous unitary representation of the translations and boosts -/
  U_zero : U 0 = ContinuousLinearMap.id ℂ H
  U_add : ∀ a b ψ, U (a + b) ψ = U a (U b ψ)
  U_norm : ∀ a ψ, ‖U a ψ‖ = ‖ψ‖
  U_cont : ∀ ψ, Continuous fun a => U a ψ
  boost_zero : boost 0 = ContinuousLinearMap.id ℂ H
  boost_add : ∀ η η' ψ, boost (η + η') ψ = boost η (boost η' ψ)
  boost_norm : ∀ η ψ, ‖boost η ψ‖ = ‖ψ‖
  boost_cont : ∀ ψ, Continuous fun η => boost η ψ
  boost_U : ∀ η a ψ, boost η (U a ψ) = U (boostMap η a) (boost η ψ)
  /-- the joint spectral theorem, with the spectrum in the closed forward cone -/
  spec_finite : ∀ ψ, IsFiniteMeasure (spec ψ)
  spec_E : ∀ A, MeasurableSet A → ∀ ψ, ((spec ψ).real A : ℂ) = ⟪ψ, E A ψ⟫_ℂ
  E_symm : ∀ A, MeasurableSet A → ∀ ψ φ, ⟪E A ψ, φ⟫_ℂ = ⟪ψ, E A φ⟫_ℂ
  E_inter : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ ψ, E (A ∩ B) ψ = E A (E B ψ)
  spec_U : ∀ ψ a, ⟪ψ, U a ψ⟫_ℂ = ∫ k, Complex.exp (Complex.I * (mink k a : ℝ)) ∂(spec ψ)
  spec_heat : ∀ ψ t, 0 ≤ t → ⟪ψ, heat t ψ⟫_ℂ = ((∫ k, Real.exp (-(t * k.2)) ∂(spec ψ) : ℝ) : ℂ)
  spec_cone : ∀ ψ, spec ψ {k | ¬ (0 ≤ k.2 ∧ k.1 ^ 2 ≤ k.2 ^ 2)} = 0
  /-- the vacuum is unique, and there is a mass gap -/
  vac_unique : ∀ ψ, (∀ a, U a ψ = ψ) → ∃ c : ℂ, ψ = c • vac
  gap : ∃ m : ℝ, 0 < m ∧ ∀ ψ, ⟪vac, ψ⟫_ℂ = 0 → spec ψ {k | massOf k < m} = 0

attribute [instance] ScalingTheory.normed ScalingTheory.innerSpace ScalingTheory.complete

/-! ## Particles -/

section Particles
variable {u : ℝ} (T : ScalingTheory u)

/-- The states whose mass lies in `A`. -/
noncomputable def ScalingTheory.massSpace (A : Set ℝ) : Submodule ℂ T.H := LinearMap.range (T.E {k | massOf k ∈ A}).toLinearMap

/-- The subspace is invariant under the translations and boosts. -/
def ScalingTheory.Invariant (W : Submodule ℂ T.H) : Prop :=
  (∀ a, ∀ ψ ∈ W, T.U a ψ ∈ W) ∧ ∀ η, ∀ ψ ∈ W, T.boost η ψ ∈ W

/-- A particle of the mass `m` (used for `m > 0` only): an irreducible summand of the representation of the connected Poincaré group on the eigenspace of
the mass operator for `m`, that is, a closed invariant subspace that is not zero and has no other closed invariant subspaces. -/
structure ScalingTheory.IsParticle (m : ℝ) (W : Submodule ℂ T.H) : Prop where
  closed : IsClosed (W : Set T.H)
  le : W ≤ T.massSpace {m}
  invariant : T.Invariant W
  ne_bot : W ≠ ⊥
  irreducible : ∀ W' : Submodule ℂ T.H, IsClosed (W' : Set T.H) → T.Invariant W' → W' ≤ W → W' = ⊥ ∨ W' = W

/-- There are `n` particles of the mass `m` that are orthogonal to each other. -/
def ScalingTheory.HasParticles (m : ℝ) (n : ℕ) : Prop :=
  ∃ W : Fin n → Submodule ℂ T.H, (∀ i, T.IsParticle m (W i)) ∧ ∀ i j, i ≠ j → W i ⟂ W j

/-- The particle multiplicity of the mass `m`: the largest number of particles of the mass `m` that are orthogonal to each other. -/
noncomputable def ScalingTheory.mult (m : ℝ) : ℕ := sSup {n | T.HasParticles m n}

/-- The particle masses strictly below `2μ`. -/
def ScalingTheory.masses : Set ℝ := {m | 0 < m ∧ m < 2 * mu ∧ T.HasParticles m 1}

/-- The number of particles below `2μ` with masses in `A`, counted with multiplicity. -/
noncomputable def ScalingTheory.count (A : Set ℝ) : ℕ := ∑ᶠ m ∈ T.masses ∩ A, T.mult m

/-- `m_j`: the `j`th particle mass below `2μ` in nondecreasing order, each repeated according to its multiplicity (`j ≥ 1`), that is,
the smallest `m` such that at least `j` particles have masses at most `m`. -/
noncomputable def ScalingTheory.nthMass (j : ℕ) : ℝ := sInf {m | m ∈ T.masses ∧ j ≤ T.count (Set.Iic m)}

end Particles

/-- Positive fields. -/
abbrev PosField := {u : ℝ // 0 < u}

/-- The limit `u ↓ 0`. -/
def smallField : Filter PosField := Filter.comap Subtype.val (𝓝 0)

/-- The scaled mass shift `(m - μ) / u^(2/3)`. -/
noncomputable def shift (u m : ℝ) : ℝ := (m - mu) / u ^ (2 / 3 : ℝ)

/-- **Theorem 1.1**, for one theory of the scaling limit at each field. For every fixed `j ≥ 1` the `j`th particle exists below `2μ`
for all sufficiently small fields, and `(m_j(u) - μ) / u^(2/3) → λ_j`. Every fixed initial segment of the list consists of simple
masses for all sufficiently small fields. For every bounded interval `I` with the endpoints `a, b`, neither of them a level, the number
of scaled mass shifts in `I`, counted with multiplicity, is eventually the number of the levels in `I`. -/
def AiryMassLaw (T : ∀ u : PosField, ScalingTheory u) : Prop :=
  (∀ j : ℕ, 1 ≤ j → (∀ᶠ u : PosField in smallField, j ≤ (T u).count (Set.Iio (2 * mu))) ∧
    Tendsto (fun u : PosField => shift u ((T u).nthMass j)) smallField (𝓝 (airyLevel j))) ∧
  (∀ J : ℕ, ∀ᶠ u : PosField in smallField, ∀ j : ℕ, 1 ≤ j → j ≤ J →
    (T u).nthMass j < (T u).nthMass (j + 1) ∧ (T u).mult ((T u).nthMass j) = 1) ∧
  ∀ a b : ℝ, (∀ j, 1 ≤ j → airyLevel j ≠ a) → (∀ j, 1 ≤ j → airyLevel j ≠ b) →
    ∀ I : Set ℝ, Set.Ioo a b ⊆ I → I ⊆ Set.Icc a b →
      ∀ᶠ u : PosField in smallField, (T u).count {m | shift u m ∈ I} = Set.ncard {j : ℕ | 1 ≤ j ∧ airyLevel j ∈ I}

/-! ## Cited: isolated masses, existence and upper bounds

D. Goel, *Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit*,
doi:10.5281/zenodo.25630120, Theorem 1.1(i), (iv) and (v). -/

/-- From Theorem 1.1(i) of the cited paper for one theory: on the orthogonal complement of the vacuum the spectral measures of the mass
operator are carried in `[0, 2μ]` by finitely many eigenvalues above `μ`, each with finitely many particles. -/
structure IsolatedMasses {u : ℝ} (T : ScalingTheory u) : Prop where
  finite : {m : ℝ | 0 ≤ m ∧ m ≤ 2 * mu ∧ ∃ ψ : T.H, ⟪T.vac, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 ∧ ψ ∈ T.massSpace {m}}.Finite
  above : ∀ m : ℝ, 0 ≤ m → m ≤ mu → ∀ ψ : T.H, ⟪T.vac, ψ⟫_ℂ = 0 → ψ ∈ T.massSpace {m} → ψ = 0
  only : ∀ ψ : T.H, ⟪T.vac, ψ⟫_ℂ = 0 →
    T.spec ψ {k | massOf k ≤ 2 * mu ∧ ¬∃ φ : T.H, ⟪T.vac, φ⟫_ℂ = 0 ∧ φ ≠ 0 ∧ φ ∈ T.massSpace {massOf k}} = 0
  mult_finite : ∀ m : ℝ, 0 < m → m ≤ 2 * mu → ∃ N : ℕ, ∀ n, T.HasParticles m n → n ≤ N

/-- Theorem 1.1(i), (iv), (v) of the cited paper: isolated masses for every positive field, and for every `j ≥ 1` the `j`th mass
exists for all sufficiently small fields and `limsup (m_j(u) - μ) / u^(2/3) ≤ λ_j`. -/
structure WeakFieldMasses (T : ∀ u : PosField, ScalingTheory u) : Prop where
  isolated : ∀ u, IsolatedMasses (T u)
  exists_nth : ∀ j : ℕ, 1 ≤ j → ∀ᶠ u : PosField in smallField, j ≤ (T u).count (Set.Iio (2 * mu))
  upper : ∀ j : ℕ, 1 ≤ j → ∀ ε > 0, ∀ᶠ u : PosField in smallField, shift (u : ℝ) ((T u).nthMass j) ≤ airyLevel j + ε

/-! ## Cited: the irreducible representations of positive mass

E. Wigner, *On Unitary Representations of the Inhomogeneous Lorentz Group*, Ann. of Math. 40 (1939), 149--204. In two space-time
dimensions the stabilizer of a point of the mass shell in the connected Lorentz group is trivial, so for each mass `m > 0` there is one
irreducible unitary representation of the connected Poincaré group with positive energy. This form is in Section 3 of
doi:10.5281/zenodo.25610937. -/

/-- Every particle of the mass `m > 0` is realized on `L²(ℝ, dp)`, `p` the momentum: the translation `U(a)` acts as the multiplication by
`e^{i(a⁰ω_m(p) - a¹p)}`. (The density `dp / ω_m(p)` of the invariant measure is absorbed in the wave function.) -/
def WignerRealization {u : ℝ} (T : ScalingTheory u) : Prop :=
  ∀ (m : ℝ) (W : Submodule ℂ T.H), 0 < m → T.IsParticle m W →
    ∃ Φ : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] T.H, LinearMap.range Φ.toLinearMap = W ∧
      ∀ (a : Vec) (f g : Lp ℂ 2 (volume : Measure ℝ)),
        (∀ᵐ p : ℝ, g p = Complex.exp (Complex.I * ((a.2 * omega m p - a.1 * p : ℝ) : ℂ)) * f p) → T.U a (Φ f) = Φ g

/-! ## Cited: mixing near the critical temperature

D. Goel, *Two-Dimensional Ising and φ⁴ Field Theories Consist Entirely of Particles in a Magnetic Field and in the Symmetric Phase*,
doi:10.5281/zenodo.25610937: Proposition 7.4(i), (ii), and Lemma 7.5 for the upper field parameter one. The inverse temperature is `β_c + 1/R`
(the parameter `c` there is one), and `S = R^(15/8)`. All spins outside the finite set have prescribed values. So these values can also be
pins at any other sites. -/

section FiniteSets
open LatticeGibbs

/-- The four neighbours of a site. -/
def nbrs (x : Site) : Finset Site := {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}

/-- The sites outside `Λ` with a neighbour in `Λ`. -/
def outerBdry (Λ : Finset Site) : Finset Site := (Λ.biUnion nbrs) \ Λ

/-- The distance of the sets `U` and `V` is at least `d`, in units of `R` lattice steps. -/
def FarApart (R : ℕ) (d : ℝ) (U V : Set Site) : Prop := ∀ x ∈ U, ∀ y ∈ V, d ≤ siteDist R x y

/-- The field that acts on the spins in `Λ`: the external field `h`, and the spins `τ` at the neighbours outside `Λ`. -/
noncomputable def bdField (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) (x : Λ) : ℝ :=
  h x + ∑ y ∈ nbrs x \ Λ, β * spin (τ y)

/-- The configuration with the spins `σ` in `Λ` and `τ` outside. -/
def extendBy (Λ : Finset Site) (τ : Config) (σ : Λ → Bool) (x : Site) : Bool := if hx : x ∈ Λ then σ ⟨x, hx⟩ else τ x

/-- The mean of `F` under the Ising law in `Λ` with the spins `τ` outside, that is, with the weights
`exp (β ∑ σ_x σ_y + ∑ h_x σ_x)`, where the first sum contains the pairs of neighbours that meet `Λ`. -/
noncomputable def finMean (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) (F : Config → ℝ) : ℝ :=
  gibbsMean (boxJ (nnCoupling β) Λ) (bdField β h Λ τ) fun σ => F (extendBy Λ τ σ)

/-- The probability of the assignment `ξ` on `A` under this law. -/
noncomputable def finPr (β : ℝ) (h : Site → ℝ) (Λ : Finset Site) (τ : Config) (A : Finset Site) (ξ : Config) : ℝ :=
  finMean β h Λ τ ((cyl A ξ).indicator fun _ => 1)

/-- The square of radius `k` lattice steps with the centre `x`. -/
def sqr (x : Site) (k : ℕ) : Finset Site := Finset.Icc (x.1 - k) (x.1 + k) ×ˢ Finset.Icc (x.2 - k) (x.2 + k)

/-- `Q_r(x)`: the sites at distance at most `r` from `x`. -/
noncomputable def Qr (R : ℕ) (r : ℝ) (x : Site) : Finset Site := sqr x ⌊r * R⌋₊

/-- The point `z = λ w` of the lattice `λ ℤ²`, for `λ = ℓ / R`. -/
def cellPt (l : ℕ) (w : Site) : Site := (l * w.1, l * w.2)

/-- The cell `b_z = Q_λ(z)` with `z = λ w`, for `λ = ℓ / R`. -/
def cell (l : ℕ) (w : Site) : Finset Site := sqr (cellPt l w) l

/-- The field `g / S`. -/
noncomputable def scaledField (R : ℕ) (g : Site → ℝ) (x : Site) : ℝ := g x * (R : ℝ) ^ (-(15 / 8 : ℝ))

/-- `I_g(B) = μ⁺_g(X(B)) - μ⁻_g(X(B))` with `X(B) = S⁻¹ ∑_{x ∈ B} σ_x`: the laws in `Λ` with plus or minus spins outside. -/
noncomputable def influence (R : ℕ) (g : Site → ℝ) (Λ B : Finset Site) : ℝ :=
  (R : ℝ) ^ (-(15 / 8 : ℝ)) * ∑ x ∈ B, (finMean (betaR R) (scaledField R g) Λ (fun _ => true) (fun σ => spin (σ x)) -
    finMean (betaR R) (scaledField R g) Λ (fun _ => false) (fun σ => spin (σ x)))

/-- `U_g(B) = log (μ⁺_g(B+) / μ⁻_g(B+))`. -/
noncomputable def logInfluence (R : ℕ) (g : Site → ℝ) (Λ B : Finset Site) : ℝ :=
  Real.log (finPr (betaR R) (scaledField R g) Λ (fun _ => true) B (fun _ => true) /
    finPr (betaR R) (scaledField R g) Λ (fun _ => false) B (fun _ => true))

/-! ### The statements -/

/-- Proposition 7.4(i): for `1 / R ≤ r ≤ 1`, the logarithms of the cross ratios of `B ⊆ Q_r(x)` and a set `V` at distance at least `r / 2` from `B` are at
most `C₀`, for all fields and all pins at further sites. -/
def CrossBound (C₀ : ℝ) (R : ℕ) : Prop :=
  ∀ (r : ℝ) (x : Site) (h : Site → ℝ) (Λ B V : Finset Site) (τ : Config), (R : ℝ)⁻¹ ≤ r → r ≤ 1 → B ⊆ Λ → V ⊆ Λ → B ⊆ Qr R r x →
    FarApart R (r / 2) (B : Set Site) V → ∀ ξ ξ' η η' : Config,
      finPr (betaR R) h Λ τ (B ∪ V) (B.piecewise ξ η) * finPr (betaR R) h Λ τ (B ∪ V) (B.piecewise ξ' η') ≤
        Real.exp C₀ * (finPr (betaR R) h Λ τ (B ∪ V) (B.piecewise ξ η') * finPr (betaR R) h Λ τ (B ∪ V) (B.piecewise ξ' η))

/-- Proposition 7.4(ii): for `1 / R ≤ r ≤ 1`, without a field and with plus spins on `∂Q_r(x)` the mean of `σ_x` is at most `C₀ (r R)^(-1/8)`. -/
def PlusMeanBound (C₀ : ℝ) (R : ℕ) : Prop :=
  ∀ (r : ℝ) (x : Site), (R : ℝ)⁻¹ ≤ r → r ≤ 1 →
    finMean (betaR R) (fun _ => 0) (Qr R r x) (fun _ => true) (fun σ => spin (σ x)) ≤ C₀ * (r * R) ^ (-(1 / 8 : ℝ))

/-- Lemma 7.5 for `u = 1`: there is `λ₁ > 0`, and for every `0 < λ₀ ≤ λ₁` there is `K₁`, such that for `λ = ⌊λ₀ R⌋ / R` and large `R` the
following holds. The sites of `∂Q_{Hλ}(z)`, `z ∈ λ ℤ²`, are covered by the cells `b_{z'}` with `z'` in a set `A(z)` of at most `N`
points at distance at most `(H + 1) λ` from `z`, and each `z'` belongs to at most `N` of the sets `A(z)`. If `Q_{(H+2)λ}(z) ⊆ Λ` and
`0 ≤ g ≤ 1` on `Λ`, then `U_g(b_z) ≤ K₁ I_g(b_z) + (4N)⁻¹ ∑_{z' ∈ A(z)} U_g(b_{z'})`. -/
def LocalTest (H : ℝ) (N : ℕ) : Prop :=
  ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l₀ : ℝ, 0 < l₀ → l₀ ≤ l₁ → ∃ (K₁ : ℝ) (R₁ : ℕ), ∀ R : ℕ, R₁ ≤ R → ∀ l : ℕ, l = ⌊l₀ * R⌋₊ →
    ∃ A : Site → Finset Site,
      (∀ w, ∀ y ∈ outerBdry (sqr (cellPt l w) ⌊H * l⌋₊), ∃ w' ∈ A w, y ∈ cell l w') ∧
      (∀ w, (A w).card ≤ N) ∧ (∀ w, ∀ w' ∈ A w, ((max |w.1 - w'.1| |w.2 - w'.2| : ℤ) : ℝ) ≤ H + 1) ∧
      (∀ (w' : Site) (Z : Finset Site), (∀ w ∈ Z, w' ∈ A w) → Z.card ≤ N) ∧
      ∀ (Λ : Finset Site) (g : Site → ℝ) (w : Site), sqr (cellPt l w) ⌊(H + 2) * l⌋₊ ⊆ Λ → (∀ x ∈ Λ, 0 ≤ g x ∧ g x ≤ 1) →
        logInfluence R g Λ (cell l w) ≤
          K₁ * influence R g Λ (cell l w) + 1 / (4 * N) * ∑ w' ∈ A w, logInfluence R g Λ (cell l w')

/-- The cited statements. -/
structure PartFourInputs : Prop where
  /-- Proposition 7.4(i) -/
  cross : ∃ (C₀ : ℝ) (R₀ : ℕ), ∀ R : ℕ, R₀ ≤ R → CrossBound C₀ R
  /-- Proposition 7.4(ii) -/
  plusMean : ∃ (C₀ : ℝ) (R₀ : ℕ), ∀ R : ℕ, R₀ ≤ R → PlusMeanBound C₀ R
  /-- Lemma 7.5, for some `H ≥ 4` and `N` -/
  localTest : ∃ (H : ℝ) (N : ℕ), 4 ≤ H ∧ LocalTest H N

end FiniteSets

/-! ## Cited: the transfer matrix of a strip in a weak field

D. Goel, *McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit*,
doi:10.5281/zenodo.25643382, Section 2 (the strip with plus spins at both sides). First the objects of that section, all given by formulas:

* `Proofs.stripTransfer0`, `Proofs.kaufmanM2`, `Proofs.jwGammaTilde`: the transfer matrix without a field, the matrix `M₂` by which
  the quadratic (fermionic) form of the transfer matrix acts on the Majorana operators, and these operators,
* `T0`, `B`, `H0`: the transfer matrix at the scale `R`, normalized by its largest eigenvalue, and the Hamiltonian `-R log B`,
* `fieldOp`, `sqrtB`, `vacuumShift`: the field `V_I`, the operator `B^(1/2)` and the shift `E₀(v 1_I)` of the vacuum energy,
* `number`, `sector2`, `sector4`: the number of fermions, and the projections onto two and onto at least four fermions,
* `twoWall`: the amplitude of the two-fermion part of a vector as a function of the positions of two walls.

Then the cited estimates, one statement for each: `MagnetizationLimit` (the plane without a field), `VacuumBound`, `TwoSidedBound`, `CommutatorBound`, `TwoWallPotential`, `UltraBound`,
`FourBound`, collected in `PartPInputs`. The free-fermion structure of Lemma 2.2 (i), (ii), the inequality of Lemma 2.3 (iii), the
inequality for one vector in the proof of Lemma 2.4, and the identities for the norm and the energy of the map of the two-fermion sector
to functions of two positions are proved in this package, not cited. -/

namespace Proofs

open Matrix BigOperators

/-- A monomial matrix `(monomialMat f c) σ τ = if τ = f σ then c σ else 0`. -/
def monomialMat {α : Type*} [DecidableEq α] (f : α → α) (c : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun σ τ => if τ = f σ then c σ else 0

/-- Spin configuration on the `N + 1` sites `{0, 1, ..., N}`. -/
abbrev SpinCfg (N : ℕ) := Fin (N + 1) → Bool

/-- Complex spin value `±1` for a boolean spin. -/
def sBit (b : Bool) : ℂ := if b then 1 else -1

/-- Real spin value `±1` for a boolean spin. -/
def sBitR (b : Bool) : ℝ := if b then 1 else -1

/-- Flip bit `j` of a configuration `σ`. -/
def flipBit {N : ℕ} (j : Fin (N + 1)) (σ : SpinCfg N) : SpinCfg N :=
  fun k => if k = j then !σ k else σ k

/-- Flip bits strictly less than `j` (`k < j`). -/
def jwFlip {N : ℕ} (j : Fin (N + 1)) (σ : SpinCfg N) : SpinCfg N :=
  fun k => if k.val < j.val then !σ k else σ k

/-- Flip bits less than or equal to `j` (`k ≤ j`). -/
def jwFlipIncl {N : ℕ} (j : Fin (N + 1)) (σ : SpinCfg N) : SpinCfg N :=
  fun k => if k.val ≤ j.val then !σ k else σ k

/-- Pauli `σ_j^x` on `H_{N+1}`. -/
def sigmaX {N : ℕ} (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  monomialMat (flipBit j) (fun _ => 1)

/-- Jordan–Wigner Majorana `p_j = (∏_{k < j} σ_k^x) σ_j^z`. -/
def jwP {N : ℕ} (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  monomialMat (jwFlip j) (fun σ => sBit (σ j))

/-- Jordan–Wigner Majorana `q_j = (∏_{k < j} σ_k^x) (-σ_j^y)`. -/
def jwQ {N : ℕ} (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  monomialMat (jwFlipIncl j) (fun σ => Complex.I * sBit (σ j))

/-- Extended `p_{j+1}` for `0 ≤ j ≤ N`, with `p_{N+1} := -p_0`. -/
def jwPNext {N : ℕ} (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  if h : j.val + 1 < N + 1 then jwP ⟨j.val + 1, h⟩ else -jwP ⟨0, Nat.zero_lt_succ N⟩

/-- Ordered Majorana vector `γ̃ = (q_0, i p_1, q_1, ..., i p_N, q_N, i p_{N+1})` of length `2(N+1)`.
Even indices `2j` carry `q_j` (`(γ̃_{2j})² = 1`, Hermitian); odd indices `2j+1` carry `i p_{j+1}`
(`(γ̃_{2j+1})² = -1`, skew-Hermitian). -/
def jwGammaTilde (N : ℕ) (a : Fin (2 * (N + 1))) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  if a.val % 2 = 0 then
    jwQ ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩
  else
    Complex.I • jwPNext ⟨a.val / 2, Nat.div_lt_of_lt_mul a.isLt⟩

/-- Single-site transverse factor `cosh t · 1 + sinh t · σ_j^x`. -/
noncomputable def expSigmaX {N : ℕ} (t : ℝ) (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  (Real.cosh t : ℂ) • 1 + (Real.sinh t : ℂ) • sigmaX j

/-- `Ṽ₁ = ∏_{j=1}^N exp(t σ_j^x)` on `H_{N+1}` (sites `1, ..., N`; site `0` is untouched). It is used with `t = β^*`. -/
noncomputable def stripV1 (N : ℕ) (t : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  (List.finRange N).foldl (fun acc j => acc * expSigmaX t j.succ) 1

/-- Diagonal spin bond transfer factor `Ṽ₂(t) = exp(t (∑_{j=0}^{N-1} σ_j^z σ_{j+1}^z + σ_N^z σ_0^z))`. -/
noncomputable def stripV2 (N : ℕ) (t : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  Matrix.diagonal fun σ : SpinCfg N =>
    (Real.exp (t * ((∑ j : Fin N, sBitR (σ j.castSucc) * sBitR (σ j.succ)) +
      sBitR (σ ⟨N, Nat.lt_succ_self N⟩) * sBitR (σ ⟨0, Nat.zero_lt_succ N⟩))) : ℂ)

/-- `Z₂`-invariant symmetric transfer matrix `T̃₀ = Ṽ₂(β/2) Ṽ₁(β^*) Ṽ₂(β/2)` on `H_{N+1}`. -/
noncomputable def stripTransferTilde (N : ℕ) (β : ℝ) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  stripV2 N (β / 2) * stripV1 N (betaStar β) * stripV2 N (β / 2)

/-- Embed an `N`-spin configuration `η : Fin N → Bool` into `SpinCfg N` with pinned boundary `σ 0 = b`. -/
def pinSpin0 {N : ℕ} (b : Bool) (η : Fin N → Bool) : SpinCfg N :=
  Fin.cons b η

/-- Concrete `2^N × 2^N` `(+,+)` strip transfer matrix `T₀` on `(Fin N → Bool) → ℂ`:
restriction of `T̃₀` to the pinned boundary sector `σ 0 = true`. -/
noncomputable def stripTransfer0 (N : ℕ) (β : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun η₁ η₂ => stripTransferTilde N β (pinSpin0 true η₁) (pinSpin0 true η₂)

/-- Explicit unitary isometry `ι : H_N → H_{N+1}` onto `{P_flip = +1}`:
`(ι ψ)(σ) = (1 / √2) * (if σ 0 then ψ (tail σ) else ψ (flip (tail σ)))`. -/
noncomputable def stripIso (N : ℕ) (ψ : (Fin N → Bool) → ℂ) : SpinCfg N → ℂ :=
  fun σ => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    if σ ⟨0, Nat.zero_lt_succ N⟩ then ψ (Fin.tail σ) else ψ (fun j => !Fin.tail σ j)

/-- Real `(2N + 2) × (2N + 2)` parity sign matrix `J = diag(1, -1, 1, -1, ...)`. -/
def kaufmanJ (N : ℕ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.diagonal fun a => if a.val % 2 = 0 then 1 else -1

/-- Real `(2N + 2) × (2N + 2)` block-diagonal matrix `S₂(t)` with `2 × 2` blocks
`[[cosh(2t), sinh(2t)], [sinh(2t), cosh(2t)]]` on `(2j, 2j + 1)` (`0 ≤ j ≤ N`). -/
noncomputable def kaufmanS2 (N : ℕ) (t : ℝ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.of fun a b =>
    if a = b then Real.cosh (2 * t)
    else if (a.val % 2 = 0 ∧ b.val = a.val + 1) ∨ (b.val % 2 = 0 ∧ a.val = b.val + 1) then
      Real.sinh (2 * t)
    else 0

/-- Real `(2N + 2) × (2N + 2)` block-diagonal matrix `S₁(t)` with `2 × 2` blocks
`[[cosh(2t), -sinh(2t)], [-sinh(2t), cosh(2t)]]` on `(2j - 1, 2j)` (`1 ≤ j ≤ N`)
and `1` on indices `0` and `2N + 1`. -/
noncomputable def kaufmanS1 (N : ℕ) (t : ℝ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  Matrix.of fun a b =>
    if a = b then
      if a.val = 0 ∨ a.val = 2 * N + 1 then 1 else Real.cosh (2 * t)
    else if (a.val % 2 = 1 ∧ b.val = a.val + 1 ∧ a.val < 2 * N + 1) ∨
            (b.val % 2 = 1 ∧ a.val = b.val + 1 ∧ b.val < 2 * N + 1) then
      -Real.sinh (2 * t)
    else 0

/-- Real `(2N + 2) × (2N + 2)` Kaufman single-particle matrix `M₂ = S₂(β/2) S₁(β^*) S₂(β/2)`. -/
noncomputable def kaufmanM2 (N : ℕ) (β : ℝ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  kaufmanS2 N (β / 2) * kaufmanS1 N (betaStar β) * kaufmanS2 N (β / 2)

end Proofs

/-- The mean distance of the two walls in units of `R` lattice steps, `⟨g, d g⟩` with `d = |j₂ - j₁| / R`. -/
noncomputable def pairDist (R : ℕ) {n : ℕ} (g : Fin n → Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / R * ‖g i j‖ ^ 2

/-- The half-widths `W_R` tend to `W`, and `|N_R - 2 W_R R| ≤ 1` for the numbers `N_R` of active sites, for all large `R`. -/
def StripWidths (W : ℝ) (WR : ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  Tendsto WR atTop (𝓝 W) ∧ ∀ᶠ R : ℕ in atTop, |(N R : ℝ) - 2 * WR R * R| ≤ 1

/-- The constant sequences of half-widths. -/
def constWidths : Set (ℕ → ℝ) := {WR | ∃ W : ℝ, ∀ R, WR R = W}

open Matrix
open Proofs (kaufmanM2 kaufmanJ jwGammaTilde SpinCfg stripIso stripTransfer0)

namespace PartP

/-! ### Vectors and operators on a row of `N` spins -/

/-- Operators on the functions of a row of `N` spins. -/
abbrev Op (N : ℕ) : Type := Matrix (Fin N → Bool) (Fin N → Bool) ℂ

/-- `‖ψ‖²`. -/
noncomputable def normSq {N : ℕ} (ψ : (Fin N → Bool) → ℂ) : ℝ := ∑ η, ‖ψ η‖ ^ 2

/-- The quadratic form `⟨ψ, M ψ⟩`. -/
noncomputable def form {N : ℕ} (M : Op N) (ψ : (Fin N → Bool) → ℂ) : ℝ := (star ψ ⬝ᵥ (M *ᵥ ψ)).re

/-- The operator norm. -/
noncomputable def opNorm {N : ℕ} (M : Op N) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖

/-- The largest eigenvalue. -/
noncomputable def topEig {N : ℕ} (M : Op N) : ℝ := sSup (spectrum ℝ M)

/-- The commutator. -/
def comm {N : ℕ} (M M' : Op N) : Op N := M * M' - M' * M

/-! ### The strip without a field -/

/-- `T₀ = V₂^(1/2) V₁ V₂^(1/2)` at the inverse temperature `β_c + 1/R`. -/
noncomputable def T0 (R N : ℕ) : Op N := stripTransfer0 N (betaR R)

/-- `B = T₀ / Λ₀(0)`, where `Λ₀(0)` is the largest eigenvalue of `T₀`. -/
noncomputable def B (R N : ℕ) : Op N := (((topEig (T0 R N))⁻¹ : ℝ) : ℂ) • T0 R N

/-- `H₀ = -R log B`. -/
noncomputable def H0 (R N : ℕ) : Op N := cfc (fun x : ℝ => -R * Real.log x) (B R N)

open Classical in
/-- `Ω₀`: a normalized ground state of `T₀`. -/
noncomputable def vacuum (R N : ℕ) : (Fin N → Bool) → ℂ :=
  if h : ∃ ψ : (Fin N → Bool) → ℂ, normSq ψ = 1 ∧ T0 R N *ᵥ ψ = ((topEig (T0 R N) : ℝ) : ℂ) • ψ then h.choose else 0

/-! ### The field -/

/-- `m_{R,0}`: the magnetization of the plane with plus spins at infinity, without a field. -/
noncomputable def magnetization (R : ℕ) : ℝ := ∫ σ, LatticeGibbs.spin (σ (0, 0)) ∂(law 0 R)

/-- `R^(-7/8) ∑_{j ∈ I} (σ_j - m_{R,0})`. The site `j` of the row has the index `j - 1`. -/
noncomputable def fieldSum (R : ℕ) {N : ℕ} (I : Finset (Fin N)) (η : Fin N → Bool) : ℝ :=
  (R : ℝ) ^ (-(7 / 8 : ℝ)) * ∑ j ∈ I, (LatticeGibbs.spin (η j) - magnetization R)

/-- `V_I`, a diagonal operator. `V_L` is the case of all sites. -/
noncomputable def fieldOp (R N : ℕ) (I : Finset (Fin N)) : Op N := Matrix.diagonal fun η => (fieldSum R I η : ℂ)

/-- `B^(1/2)`. -/
noncomputable def sqrtB (R N : ℕ) : Op N := cfc (fun x : ℝ => x ^ (1 / 2 : ℝ)) (B R N)

/-- `E₀(v 1_I) = -R log (Λ₀(v 1_I) / Λ₀(0))`: here `Λ₀(v 1_I) / Λ₀(0)` is the largest eigenvalue of
`B^(1/2) exp (v V_I / R) B^(1/2)`. -/
noncomputable def vacuumShift (v : ℝ) (R N : ℕ) (I : Finset (Fin N)) : ℝ :=
  -R * Real.log (topEig (sqrtB R N * (Matrix.diagonal fun η => (Real.exp (v / R * fieldSum R I η) : ℂ)) * sqrtB R N))

/-! ### Fermions -/

/-- The spectral projection `Π₊` of the matrix `M₂` for `(1, ∞)`: onto the vectors `e_m⁺`. -/
noncomputable def posProj (R N : ℕ) : Matrix (Fin (2 * (N + 1))) (Fin (2 * (N + 1))) ℝ :=
  cfc (fun x : ℝ => if 1 < x then 1 else 0) (kaufmanM2 N (betaR R))

/-- The operator that creates a wall at the position `j`: `∑_m w_m(j) b_m†`, where `b_m† = 2^(-1/2) ⟨e_m⁻, γ̃⟩`, `e_m⁻ = J e_m⁺` and
`w_m(j) = √2 e_m⁺(2j)`. The sum over the modes `m` is the row `2j` of `Π₊ J`. -/
noncomputable def wallCreate (R N : ℕ) (j : Fin (N + 1)) : Matrix (SpinCfg N) (SpinCfg N) ℂ :=
  ∑ a, (((posProj R N * kaufmanJ N) ⟨2 * j.val, Nat.mul_lt_mul_of_pos_left j.isLt Nat.two_pos⟩ a : ℝ) : ℂ) • jwGammaTilde N a

/-- The matrix of the isometry of the row with `N` spins into the row with one more spin. -/
noncomputable def isoMatrix (N : ℕ) : Matrix (SpinCfg N) (Fin N → Bool) ℂ := Matrix.of fun σ η => stripIso N (Pi.single η 1) σ

/-- The number of fermions `∑_m b_m† b_m = ∑_j a_j† a_j`. -/
noncomputable def number (R N : ℕ) : Op N :=
  (isoMatrix N)ᴴ * (∑ j, wallCreate R N j * (wallCreate R N j)ᴴ) * isoMatrix N

/-- `P₂`: the projection onto the sector with two fermions. -/
noncomputable def sector2 (R N : ℕ) : Op N := cfc (fun x : ℝ => if x = 2 then 1 else 0) (number R N)

/-- `P_{≥4}`: the projection onto the sectors with at least four fermions. -/
noncomputable def sector4 (R N : ℕ) : Op N := cfc (fun x : ℝ => if 4 ≤ x then 1 else 0) (number R N)

/-- The amplitude of the two-fermion part of `ψ` at two positions: `f(j₁, j₂) = 2^(-1/2) ⟨a†_{j₁} a†_{j₂} Ω₀, ψ⟩`. For
`ψ = ½ ∑ U_{mn} b_m† b_n† Ω₀` with `U_{nm} = -U_{mn}` this is `2^(-1/2) ∑ U_{mn} w_m(j₁) w_n(j₂)`. -/
noncomputable def twoWall (R N : ℕ) (ψ : (Fin N → Bool) → ℂ) (i j : Fin (N + 1)) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    ∑ σ, star ((wallCreate R N i *ᵥ (wallCreate R N j *ᵥ stripIso N (vacuum R N))) σ) * stripIso N ψ σ

/-! ### Energy windows, the bulk, and the resolvent -/

/-- `Q_mid`: two fermions with an energy at most `1.9 μ`. -/
noncomputable def Qmid (R N : ℕ) : Op N := cfc (fun E : ℝ => if E ≤ 1.9 * mu then 1 else 0) (H0 R N) * sector2 R N

/-- `Q_ultra`: two fermions with an energy above `1.9 μ`. -/
noncomputable def Qultra (R N : ℕ) : Op N := cfc (fun E : ℝ => if 1.9 * mu < E then 1 else 0) (H0 R N) * sector2 R N

/-- `P_low`: two fermions with an energy in `(0, 1.4 μ]`; its range is `H₂^low`. -/
noncomputable def Plow (R N : ℕ) : Op N := cfc (fun E : ℝ => if 0 < E ∧ E ≤ 1.4 * mu then 1 else 0) (H0 R N) * sector2 R N

/-- `D₁ = 2 ℓ`, `ℓ = (40 / (c₀ κ)) log (1/u)`, `c₀ = 1/400`. -/
noncomputable def collar (u : ℝ) : ℝ := 2 * (40 / (1 / 400 * kappa) * Real.log (1 / u))

/-- `B_bulk`: the sites `x` with `min (x, N + 1 - x) > D₁ R`; the index of `x` is `x - 1`. -/
noncomputable def bulk (u : ℝ) (R N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun j => collar u * R < min ((j.val : ℝ) + 1) (N - j.val)

/-- `V_bulk`. -/
noncomputable def Vbulk (u : ℝ) (R N : ℕ) : Op N := fieldOp R N (bulk u R N)

/-- `R̃_R(H₀) = (2/R) ∑_{n ≥ 1} B^n`, as a function of `H₀`, on the energies `E > 0`. At `E = 0`, the vacuum, the series diverges and Lean's sum
is zero. The estimates below use the operator only between projections onto positive energies. -/
noncomputable def resolvent (R N : ℕ) : Op N := cfc (fun E : ℝ => 2 / R * ∑' n : ℕ, Real.exp (-((n + 1) * E / R))) (H0 R N)

/-- The smooth cutoffs `χ₁, χ₂` on `[0, ∞)`: values in `[0, 1]`, `χ₁² + χ₂² = 1`, `χ₁ = 1` on `[0, 1.2 μ]`, `χ₁ = 0` on `[1.4 μ, ∞)`. -/
structure IsCutoffPair (χ₁ χ₂ : ℝ → ℝ) : Prop where
  smooth₁ : ContDiffOn ℝ (⊤ : ℕ∞) χ₁ (Set.Ici 0)
  smooth₂ : ContDiffOn ℝ (⊤ : ℕ∞) χ₂ (Set.Ici 0)
  mem₁ : ∀ E, 0 ≤ E → 0 ≤ χ₁ E ∧ χ₁ E ≤ 1
  mem₂ : ∀ E, 0 ≤ E → 0 ≤ χ₂ E ∧ χ₂ E ≤ 1
  sq_add_sq : ∀ E, 0 ≤ E → χ₁ E ^ 2 + χ₂ E ^ 2 = 1
  eq_one : ∀ E, 0 ≤ E → E ≤ 1.2 * mu → χ₁ E = 1
  eq_zero : ∀ E, 1.4 * mu ≤ E → χ₁ E = 0

/-- The double commutator `C_IMS = [χ₁(H₀), [χ₁(H₀), Q_mid V_bulk Q_mid]] + [χ₂(H₀), [χ₂(H₀), Q_mid V_bulk Q_mid]]`. -/
noncomputable def doubleComm (χ₁ χ₂ : ℝ → ℝ) (u : ℝ) (R N : ℕ) : Op N :=
  comm (cfc χ₁ (H0 R N)) (comm (cfc χ₁ (H0 R N)) (Qmid R N * Vbulk u R N * Qmid R N)) +
    comm (cfc χ₂ (H0 R N)) (comm (cfc χ₂ (H0 R N)) (Qmid R N * Vbulk u R N * Qmid R N))

/-! ### The cited estimates -/

/-- The half-widths of the section: `W ∈ [u^(-9/8) / 2, 2 u^(-5/4)]`. -/
def WidthRange (u W : ℝ) : Prop := u ^ (-(9 / 8 : ℝ)) / 2 ≤ W ∧ W ≤ 2 * u ^ (-(5 / 4 : ℝ))

/-- Lemma 2.3 (ii), the bounds for the vacuum: there are constants `C₁, χ₀ > 0`, independent of `R ≥ 1`, `W ≥ 1` and `I`, with
`0 ≤ -E₀(v 1_I) ≤ C₁ v + ½ χ₀ (|I| / R) v²` for all `v ≥ 0`. -/
def VacuumBound : Prop :=
  ∃ C₁ χ₀ : ℝ, 0 < C₁ ∧ 0 < χ₀ ∧ ∀ R : ℕ, 1 ≤ R → ∀ W : ℝ, 1 ≤ W → ∀ N : ℕ, |(N : ℝ) - 2 * W * R| ≤ 1 →
    ∀ (I : Finset (Fin N)) (v : ℝ), 0 ≤ v →
      0 ≤ -vacuumShift v R N I ∧ -vacuumShift v R N I ≤ C₁ * v + 1 / 2 * χ₀ * (I.card / R) * v ^ 2

/-- Lemma 2.7 (ii): `‖C_IMS‖ ≤ C D₁`. -/
def CommutatorBound (𝒲 : Set (ℕ → ℝ)) (χ₁ χ₂ : ℝ → ℝ) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, WidthRange u W →
    ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, StripWidths W WR N → ∀ᶠ R : ℕ in atTop, opNorm (doubleComm χ₁ χ₂ u R (N R)) ≤ C * collar u

/-- Lemma 2.6 (iii), the field in the positions of two walls:
`Q_mid V_bulk Q_mid = Q_mid (-2 M₀ |j₂ - j₁| / R) Q_mid + O(D₁ + W e^(-κ_R D₁ / 4) + W o_R(1))`, where `o_R(1) → 0` as `R → ∞` at fixed
`u` and `W`. The bound of the norm of the symmetric error is stated for its quadratic form. -/
def TwoWallPotential (𝒲 : Set (ℕ → ℝ)) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, WidthRange u W →
    ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, StripWidths W WR N → ∃ o : ℕ → ℝ, Tendsto o atTop (𝓝 0) ∧ ∀ᶠ R : ℕ in atTop,
      ∀ ψ : (Fin (N R) → Bool) → ℂ,
        |form (Qmid R (N R) * Vbulk u R (N R) * Qmid R (N R)) ψ + 2 * M0 * pairDist R (twoWall R (N R) (Qmid R (N R) *ᵥ ψ))| ≤
          C * (collar u + WR R * Real.exp (-kappaR R * collar u / 4) + WR R * o R) * normSq ψ

/-- Lemma 2.7 (iii): `⟨ũ, V_bulk Q_ultra R̃_R(H₀) Q_ultra V_bulk ũ⟩ ≤ C W` for every normalized `ũ` in `H₂^low`. -/
def UltraBound (𝒲 : Set (ℕ → ℝ)) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, WidthRange u W →
    ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, StripWidths W WR N → ∀ᶠ R : ℕ in atTop,
      ∀ ψ : (Fin (N R) → Bool) → ℂ, Plow R (N R) *ᵥ ψ = ψ → normSq ψ = 1 →
        form (Vbulk u R (N R) * Qultra R (N R) * resolvent R (N R) * Qultra R (N R) * Vbulk u R (N R)) ψ ≤ C * WR R

/-- Lemma 2.8: `⟨ũ, V_bulk P_{≥4} R̃_R(H₀) P_{≥4} V_bulk ũ⟩ ≤ C W log (1/u)` for every normalized `ũ` in `H₂^low`. -/
def FourBound (𝒲 : Set (ℕ → ℝ)) : Prop :=
  ∃ C u₀ : ℝ, 0 < C ∧ 0 < u₀ ∧ ∀ u : ℝ, 0 < u → u ≤ u₀ → ∀ W : ℝ, WidthRange u W →
    ∀ WR ∈ 𝒲, ∀ N : ℕ → ℕ, StripWidths W WR N → ∀ᶠ R : ℕ in atTop,
      ∀ ψ : (Fin (N R) → Bool) → ℂ, Plow R (N R) *ᵥ ψ = ψ → normSq ψ = 1 →
        form (Vbulk u R (N R) * sector4 R (N R) * resolvent R (N R) * sector4 R (N R) * Vbulk u R (N R)) ψ ≤
          C * WR R * Real.log (1 / u)

/-- `R^(1/8) m_{R,0} → M₀`: the spontaneous magnetization near the critical temperature, `m_{R,0} = M₀ R^(-1/8) (1 + o(1))`. -/
def MagnetizationLimit : Prop := Tendsto (fun R : ℕ => (R : ℝ) ^ (1 / 8 : ℝ) * magnetization R) atTop (𝓝 M0)

/-- `W_I = v⁻¹ H₀ + c_v(|I| / R)` with `c_v(ℓ) = C₁ + 2 ℓ R^(1/8) m_{R,0} + ½ ℓ χ₀ v`. -/
noncomputable def collarWeight (C₁ χ₀ v : ℝ) (R N : ℕ) (I : Finset (Fin N)) : Op N :=
  ((v⁻¹ : ℝ) : ℂ) • H0 R N +
    ((C₁ + 2 * (I.card / R) * ((R : ℝ) ^ (1 / 8 : ℝ) * magnetization R) + 1 / 2 * (I.card / R) * χ₀ * v : ℝ) : ℂ) • 1

/-- Lemma 2.3 (iv): `-W_I ≤ V_I ≤ W_I` and `V_I W_I⁻¹ V_I ≤ W_I` for every `I` and every `v > 0`, with constants `C₁, χ₀ > 0` independent of
`R ≥ 1`, `W ≥ 1` and `I`. The operator inequalities are stated for the quadratic forms. -/
def TwoSidedBound : Prop :=
  ∃ C₁ χ₀ : ℝ, 0 < C₁ ∧ 0 < χ₀ ∧ ∀ R : ℕ, 1 ≤ R → ∀ W : ℝ, 1 ≤ W → ∀ N : ℕ, |(N : ℝ) - 2 * W * R| ≤ 1 →
    ∀ (I : Finset (Fin N)) (v : ℝ), 0 < v → ∀ ψ : (Fin N → Bool) → ℂ,
      |form (fieldOp R N I) ψ| ≤ form (collarWeight C₁ χ₀ v R N I) ψ ∧
      form (fieldOp R N I * (collarWeight C₁ χ₀ v R N I)⁻¹ * fieldOp R N I) ψ ≤ form (collarWeight C₁ χ₀ v R N I) ψ

end PartP

/-- **The cited estimates for the strip in a weak field**, for the half-widths `W_R` in the class `𝒲`: the bounds hold for all large `R`
depending on `u`, `W = lim W_R` and the sequence, with the actual half-width `W_R`. The cited paper prints them for a fixed half-width,
that is, for `𝒲 = constWidths`. Lemma 2.3 has no such restriction, because its constants and its range do not depend on `W`. -/
structure PartPInputs (𝒲 : Set (ℕ → ℝ)) : Prop where
  /-- the spontaneous magnetization, before Lemma 2.2 -/
  magnetization : PartP.MagnetizationLimit
  /-- Lemma 2.3 (ii) -/
  vacuum : PartP.VacuumBound
  /-- Lemma 2.3 (iv) -/
  twoSided : PartP.TwoSidedBound
  /-- the choice of the cutoffs, with Lemma 2.7 (ii) for it -/
  commutator : ∃ χ₁ χ₂ : ℝ → ℝ, PartP.IsCutoffPair χ₁ χ₂ ∧ PartP.CommutatorBound 𝒲 χ₁ χ₂
  /-- Lemma 2.6 (iii) -/
  potential : PartP.TwoWallPotential 𝒲
  /-- Lemma 2.7 (iii) -/
  ultra : PartP.UltraBound 𝒲
  /-- Lemma 2.8 -/
  four : PartP.FourBound 𝒲

/-! ## The compared theorem -/

/-- **Theorem 1.1.** The leading Airy mass law at every fixed level. The masses `m_j(u)` of the particles below `2μ`, in nondecreasing
order and counted with multiplicity, satisfy `(m_j(u) - μ) / u^(2/3) → λ_j` as `u ↓ 0`, where the `j`th particle exists for all small fields.
Every fixed initial segment of the list is simple for all small fields. The number of scaled mass shifts in a bounded interval whose
endpoints are no levels is eventually the number of the levels in it.

Hypotheses, all of them results of other papers: `T u` is the theory of the scaling limit at the field `u` (doi:10.5281/zenodo.25610937,
Theorem 8.1); `hF` are Proposition 7.4(i), (ii) and Lemma 7.5 of the same paper; `hP` are the spontaneous magnetization and Lemmas
2.3(ii), (iv), 2.6(iii), 2.7(ii), (iii), 2.8 of doi:10.5281/zenodo.25643382, for fixed half-widths as printed there; `hN` is Theorem
1.1(i), (iv), (v) of doi:10.5281/zenodo.25630120, which contains the existence of the `j`th particle for small fields and the upper bounds
of the mass shifts; `hW` is Wigner's classification (1939) of the irreducible representations of positive mass. -/
theorem theorem_1_1 (hF : PartFourInputs) (hP : PartPInputs constWidths) (T : ∀ u : PosField, ScalingTheory u)
    (hN : WeakFieldMasses T) (hW : ∀ u, WignerRealization (T u)) : AiryMassLaw T := by
  sorry

end IsingParticleCounting
