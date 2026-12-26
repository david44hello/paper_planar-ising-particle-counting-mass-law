-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingParticleCounting.Proofs.MassLawOf
public import IsingParticleCounting.Proofs.MixingTheorem
public import IsingParticleCounting.Proofs.StripTheorem
public import IsingParticleCounting.Proofs.Compare
public import IsingParticleCounting.Proofs.TraceLowerBound

@[expose] public section

/-!
# The main statements of the paper

D. Goel, *Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling
Limit*. Theorem numbers as in version 1.

The hypotheses are results of other papers. All of them are defined in `Defs/Main.lean`. The conclusions are defined there for Theorem
1.1, in `Defs/Rows.lean` for Theorem 2.1, in `Defs/Strip.lean` for Theorem 4.1, and in `Defs/Trace.lean` for the two propositions. The hypotheses:
* `PartFourInputs`: bounds for Ising laws in finite sets near the critical temperature,
* `PartPInputs constWidths`: the spontaneous magnetization of the plane without a field, and estimates for the transfer matrix of a strip of
  fixed half-width in a weak field,
* `WeakFieldMasses`: isolated masses, the existence of the `j`th particle for small fields, and the upper bounds of the mass shifts,
* `WignerRealization`: the irreducible representations of the connected Poincaré group in two dimensions with positive mass.
`ScalingTheory u` is the theory of the scaling limit at the field `u`. Its existence is cited, too.
-/

namespace IsingParticleCounting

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
    (hN : WeakFieldMasses T) (hW : ∀ u, WignerRealization (T u)) : AiryMassLaw T :=
  airyMassLaw_of (mixingStatement_of hF) hN (fun u hu => traceLower u.2 (T u) (hW u) (rowPins_of hF u.2 hu)) (stripCountStatement_of hP)
    (compare_of (mixingStatement_of hF) (stripHeat_of (stripDom_of hP.vacuum)) (stripCoarse_of (stripDom_of hP.vacuum)))

/-- **Theorem 2.1.** Uniform estimates on a row in a weak field: there are constants `c, C > 0`, such that for every field `0 < u ≤ 1` and
all sufficiently large `R` (depending on `u`) the following hold: (i) the row gap is at least `7`, and the spins on a set covered by `p` unit
squares and on a set at distance at least `d ≥ C (u^(-21/20) + log (2 + p))` are independent up to a relative error `C e^(-cd)`; (ii) for
an interval `I` of length `L` and `t, s ≥ C (u^(-21/20) + log (2 + L))` the kernel of `e^(-tH_R) E_I` is bounded by `2`, and its
Hilbert--Schmidt tail outside the `s`-neighbourhood of `I` is at most `C e^(-cs)`; (iii) the product of the two end projections of an interval of
length `L` at energies up to `9` is at most `C e^(-cd)`, if the two parts overlap by `d ≥ C (u^(-21/20) + log (2 + L))`.

Hypothesis: `hF` are Proposition 7.4(i), (ii) and Lemma 7.5 of doi:10.5281/zenodo.25610937, bounds for Ising laws in finite sets near the
critical temperature. The row gap is proved without this hypothesis. -/
theorem theorem_2_1 (hF : PartFourInputs) : MixingStatement := mixingStatement_of hF

/-- **Theorem 4.1.** The low energies of a strip whose width `L = 2W` is comparable to `u^(-6/5)`: the number of energies up to
`μ + b u^(2/3)` is at most `L u^(1/3)` times `(2 √κ / π) ∑_j √(b - λ_j)₊ + ε` for small `u` and then large `R`, and the number of energies up to
`9` is at most `C L²`. Here the half-width `W` is fixed while `R` grows, and the numbers `N_R` of active sites are arbitrary with
`|N_R - 2 W R| ≤ 1` for all large `R`. The paper prints the theorem for all sequences of half-widths `W_R → W`. With the sharp constant that generality
is not proved in this package, and Theorem 1.1 does not use it.

Hypothesis: `hP` are the spontaneous magnetization and Lemmas 2.3(ii), (iv), 2.6(iii), 2.7(ii), (iii), 2.8 of doi:10.5281/zenodo.25643382, for
fixed half-widths as printed there. -/
theorem theorem_4_1 (hP : PartPInputs constWidths) : StripCountStatement constWidths := stripCountStatement_of hP

/-- **Proposition 3.4.** For all sufficiently small fields and all `0 < a ≤ 9`, the density of the momentum states of the particles below
the energy `a` is at most the localized trace on `[0, L₀)` per unit length, up to the printed errors. The density has its meaning when the particles below `2μ`
are finitely many, which Theorem 1.1(i) of doi:10.5281/zenodo.25630120 says and this statement does not assume.

Hypotheses: `hF` as in Theorem 2.1, and `T`, `hW` as in Theorem 1.1. -/
theorem proposition_3_4 (hF : PartFourInputs) (T : ∀ u : PosField, ScalingTheory u) (hW : ∀ u, WignerRealization (T u)) : TraceStatement T :=
  trace_of (theorem_2_1 hF) T fun u hu => traceLower u.2 (T u) (hW u) (rowPins_of hF u.2 hu)

/-- **Proposition 5.1.** For fixed `b, η > 0` the localized trace on `[0, L₀)` at the energy `μ + b u^(2/3)` is at most one plus the number of the
energies up to `μ + (b + η) u^(2/3)` of the strip with the active sites `[-D₀, L₀ + D₀)`, up to an error that tends to zero with the field.

Hypotheses: `hF` as in Theorem 2.1, and `hvac` is Lemma 2.3(ii) of doi:10.5281/zenodo.25643382. -/
theorem proposition_5_1 (hF : PartFourInputs) (hvac : PartP.VacuumBound) : CompareStatement :=
  compare_of (theorem_2_1 hF) (stripHeat_of (stripDom_of hvac)) (stripCoarse_of (stripDom_of hvac))

end IsingParticleCounting
