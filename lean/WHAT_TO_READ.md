# Proof Guide: the Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling Limit, Given Cited Results (Version 1)

Theorem numbers follow version 1 of the paper *Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling Limit* by Dave Goel (`doi:10.5281/zenodo.25646086`; all versions `doi:10.5281/zenodo.25646085`).

## Note on library comments

The comment above the compared theorem, and the comments above the other four theorems in `Paper/Statements.lean`, name all their hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The definitions of the statements

All definitions that Theorem 1.1 uses stand in one file, `IsingParticleCounting/Defs/Main.lean`, and once more in `RegistryChallenge.lean`. The conclusions of the other four theorems are defined in `Defs/Rows.lean` (Theorem 2.1), `Defs/Strip.lean` (Theorem 4.1) and `Defs/Trace.lean` (the two propositions). Sites are pairs `(space, time)`, and lengths are in units of `R` lattice steps.

**The model**

- `plusLaw β h` is the limit of the Ising laws in finite sets with plus spins outside, on every finite set of sites, with the weights `exp (β ∑ σ_x σ_y + h ∑ σ_x)`, each bond once. `law u R` is this law at `β_c + 1/R` and the field `u R^(-15/8)`. The library proves that the limit exists for the parameters that are used (`exists_law`).
- `airyAi` is the Airy function, by its power series. `airyZero j` is the `j`th zero of `s ↦ Ai(-s)` on `(0, ∞)`, and `airyLevel j` is `λ_j`. The library proves that the zeros are infinitely many and strictly increasing.

**The rows** (`Defs/Rows.lean`)

- `rowLaw` is the law of a row, `RowSpace` its Hilbert space `L²`, `transfer u R n` the operator `e^{-(n/R) H_R}`, that is, the conditional expectation of a function of the row at time `n` given the row at time zero. `rowExp I` is the conditional expectation given the spins on `I`.
- `lowProj u R y` is the projection onto the energies in `(0, y]`: the vectors orthogonal to the constants in the spectral subspace of `transfer u R 1` for `[e^{-y/R}, ∞)`.
- `hsSq A I` is the square of the Hilbert–Schmidt norm of `A E_I` for a finite set `I`.
- `RowGap`, `RatioMixing`, `KernelBound`, `TailBound` and `EndsBound` are the parts of Theorem 2.1, and `MixingStatement` is the theorem with its constants.

**The theory of the scaling limit and its particles**

- `ScalingTheory u` has the Hilbert space, the vacuum, the vectors of functionals of the field at positive Euclidean times, `e^{-tH}`, the translations, the boosts and the joint spectral projections of momentum and energy. The tests are smooth with compact support at positive times, and the functionals continuous with polynomial growth. The scalar products of the vectors are the limits of the lattice expectations, and their linear span is dense. This connects the theory with the Ising model.
- `IsParticle m W`, for `m > 0`: a closed subspace `W` of the eigenspace of the mass operator for `m`, not zero, invariant under translations and boosts, and without smaller closed invariant subspaces other than zero. `mult m` is the largest number of such subspaces that are orthogonal to each other.
- `nthMass j` is the `j`th positive mass below `2μ`, counted with multiplicity.
- `AiryMassLaw T` is the conclusion of Theorem 1.1.

**The strip** (`Defs/Strip.lean`)

- `stripMatrix N β h` is the symmetric transfer matrix of `N` active sites between two columns of plus spins: half of the energy of each row and the bonds between two rows. `stripEnergy i = -R log (τ_i / τ_0)`, and `stripCount a` counts the energies up to `a` without the vacuum. This matrix and the operator `T̂_u` of the cited paper have the same ratios of eigenvalues. The library proves it for `R, N ≥ 1` (`Proofs/StripSimilar.lean`), because the cited estimates are about the second one.
- `StripCountStatement 𝒲` is the conclusion of Theorem 4.1 for the half-widths in the class `𝒲`. `theorem_4_1` is the case of constant half-widths, `𝒲 = constWidths`. The paper prints the case of all sequences with a limit.

**Values that Lean fills in.** The multiplicity of a mass is a supremum in the natural numbers, which would be zero for an unbounded set. For the masses in question the cited Theorem 1.1(i) gives finiteness. The count of particles is a finite sum over the masses, which are finitely many by the same theorem. Proposition 3.4 does not assume this theorem. In its density a mass with unbounded multiplicity contributes zero, and if infinitely many masses below `a` have nonzero summands, the finite sum returns zero. The cited theorem excludes both. `nthMass j` is an infimum. In Theorem 1.1 the `j`th particle exists for small fields, so the set is not empty. The Airy sum has finitely many terms that are not zero.

## The inputs

`README.md` gives the source of each. In `Defs/Main.lean` `ScalingTheory` stands under "The theory of the scaling limit" and the others in sections with the title "Cited".

- `PartFourInputs`: `CrossBound` (Proposition 7.4(i)), `PlusMeanBound` (Proposition 7.4(ii)), `LocalTest` (Lemma 7.5), each for the Ising laws in finite sets of sites with prescribed spins outside.
- `PartPInputs 𝒲`: `MagnetizationLimit`, `VacuumBound` (Lemma 2.3(ii)), `TwoSidedBound` (Lemma 2.3(iv)), `CommutatorBound` (Lemma 2.7(ii)), `TwoWallPotential` (Lemma 2.6(iii)), `UltraBound` (Lemma 2.7(iii)) and `FourBound` (Lemma 2.8). The objects of these lemmas are given by formulas: the transfer matrix without a field, the field, the fermions, the projections onto two and onto at least four fermions, the positions of two walls, the bulk and the resolvent. The two smooth cutoffs are not: the hypothesis says that there is a pair of smooth functions on `[0, ∞)` with values in `[0, 1]`, `χ₁² + χ₂² = 1`, `χ₁ = 1` on `[0, 1.2 μ]` and `χ₁ = 0` on `[1.4 μ, ∞)` (`IsCutoffPair`), for which `CommutatorBound` holds. The last four take a class `𝒲` of sequences of half-widths. They are printed for constant half-widths, and Theorems 1.1 and 4.1 assume them only for these.
- `WeakFieldMasses`: Theorem 1.1(i), (iv), (v) of the cited paper, for the given theories.
- `WignerRealization`: every particle of mass `m > 0` is realized on `L²(ℝ, dp)`, where the translations act by multiplication with the characters of the mass shell.

All inputs of Theorem 1.1 are meant for one family of objects. `T u` is the theory of the scaling limit at the field `u > 0` that the first cited paper constructs. The third cited paper proves the statements of `WeakFieldMasses` for the same theory, and `WignerRealization` is about its particles. The strip is used with the half-width `W = (L₀ + 2 D₀) / 2`, which does not depend on `R`, and with exactly `(L₀ + 2 D₀) R` active sites, so the case of constant half-widths is the one that is needed.

The inputs are statements about these concrete objects and not about abstract parameters. So no simple model stands beside them that would show their consistency. It rests on the cited proofs.

## The order of the proof

1. **Finite spin systems.** `External/FoundationA` (inequalities of Griffiths, of Griffiths, Hurst and Sherman, association, limits of finite volumes), `Proofs/FKG*` (the calculus of conditional probabilities for laws with the lattice condition, the cross ratio, pins), `RowLimit`, `GlobalMarkov` (the law in the plane has the lattice condition and the Markov property, also for infinite separating sets).
2. **The row gap.** `External/Strip` (the free fermions of the strip without a field), `StripSecond`, `StripEnergy`, `StripPath`, `GapSpins`, `GapDense`, `RowGap`.
3. **The starting bounds.** `GapStart` (two distant patches), `FiniteInputs`, `Influence*`, `DistantSign`, `DistantReveal`, `DistantStep`, `DistantPatch`, `DistantDecay`, `PatchStart` (a distant set and one patch, from the cited statements in finite sets).
4. **Theorem 2.1.** `Separator*` (a rate that does not depend on the field), `Pins*` (Lemma 2.2), `KernelPair`, `KernelTail` (part (ii)), `Ends*` (part (iii)), `RowEstimates`, `MixingOf`, `MixingTheorem`.
5. **The local trace.** `RowSpace`, `RowBasis`, `RowSemigroup`, `RowLow` (the operators of a row), `TraceNuclear` (Lemma 3.1), `TraceSub` (Lemma 3.2), `LocalPins`, `RowRep`, `EnergyCutoff`, `ParticleWaves`, `NearOrthonormal`, `TraceLowerBound` (Lemma 3.3), `TraceIter` (Proposition 3.4).
6. **The strip.** `StripTransfer`, `StripFree` (the energies without a field, the coarse count and the heat trace), `StripFock`, `StripIMS`, `TwoSectorStep`, `TwoSector`, `StripReduction` (comparison with the energies without a field, reduction to two walls), `StripResolvent`, `StripSpectral` (the energy of two walls and a smoothed amplitude), `StripInterp`, `StripSquare` (interpolation from the lattice to a square), `AirySpectral`, `HalfLineForm`, `StripPlane` (the coordinates of the two walls), `RealPair`, `PairCount` (the count in the continuum), `StripCount` (the count for the strip), `StripTheorem` (Theorem 4.1).
7. **Interval and strip.** `PlusBoundary`, `CompareStrip`, `CompareSpectral`, `CompareAlg`, `CompareScale`, `Compare` (Proposition 5.1).
8. **The mass law.** `Combine` (the bound of the scaled density), `Saturation`, `Finish`, `MassLawOf`, and `Paper/Statements` (the five theorems).

## The checks

- `./scripts/check.sh` compares the hashes of the files with the five statements, their definitions, the registry file and the settings of Comparator (`FROZEN_STATEMENTS_SHA256SUMS`), scans all Lean files for open proofs, axioms and unsafe constructs (only `RegistryChallenge.lean` has one open proof, on purpose), builds the library, and confirms the axioms of every declaration in the claim map.
- `lake comparator --config comparator.json` checks with Lean's kernel that `RegistrySolution` proves the statement of `RegistryChallenge.lean`, with the same definitions and only the three standard axioms. With `--paranoid` it also runs the five other checkers that come with Lean 4.37.1: `leanchecker-paranoid`, lean4lean, nanoda, con-leche and con-ron.
- The axiom list of a theorem does not show its hypotheses. The cited results stand in the statements themselves, before the colon.
