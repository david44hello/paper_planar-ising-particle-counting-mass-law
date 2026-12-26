<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem 1.1, the main theorem of the paper, is proved, given cited results of other papers, which are listed below. So are the theorems and propositions on the way to it: Theorem 2.1, Proposition 3.4, Theorem 4.1 for strips of fixed half-width, and Proposition 5.1. The paper prints Theorem 4.1 also for half-widths that vary with the lattice scale. With the sharp constant that case is not in Lean, and Theorem 1.1 does not need it. The cited results are hypotheses of the Lean theorems, and no axiom is added to Lean's three standard ones.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the proved Theorem 1.1 is exactly the theorem that we state in `RegistryChallenge.lean`; the other four theorems are not compared | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planar-ising-particle-counting-mass-law/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling Limit

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law).

## What is proved

Five theorems, all in `IsingParticleCounting/Paper/Statements.lean`. They speak about the objects of the paper: the nearest-neighbour Ising model on the square lattice at inverse temperature `β_c + 1/R` and field `u R^(-15/8)`, its rows and their transfer operators, the strip with plus spins at both sides, and the theory of the scaling limit with its particles. `κ = 4`, `μ = 8`, `M₀ = (8 √2)^(1/8)`, and `λ_j = z_j (2 M₀)^(2/3) κ^(-1/3)`, where `-z_j` are the zeros of the Airy function.

1. **Theorem 1.1** (`theorem_1_1`), the mass law. Let `m_j(u)` be the masses of the particles below `2μ` in nondecreasing order, counted with multiplicity. For every fixed `j ≥ 1` the `j`th particle exists for all small `u > 0`, and `(m_j(u) - μ) / u^(2/3)` tends to `λ_j` as `u ↓ 0`. Every fixed initial segment of the list consists of simple masses for all small `u`. In every bounded interval whose endpoints are no `λ_j` the number of scaled mass shifts, counted with multiplicity, is eventually the number of the `λ_j` in it.
2. **Theorem 2.1** (`theorem_2_1`), the estimates on a row, with constants that do not depend on the field `0 < u ≤ 1`: the row gap `7`, the mixing in the form of a ratio, the bounds of the kernel and of its Hilbert–Schmidt tail, and the product of the two end projections. Times, distances and overlaps are at least a constant times `u^(-21/20) + log(2 + p)`, where `p` is the number of unit squares or the length of the interval.
3. **Proposition 3.4** (`proposition_3_4`): for all small `u` and in the limit of large `R`, the density of the momentum states of the particles below an energy `0 < a ≤ 9` is at most the localized trace on an interval of length `⌈u^(-6/5)⌉` per unit length, up to the printed errors.
4. **Theorem 4.1** (`theorem_4_1`), the count of the low energies of a strip whose width is comparable to `u^(-6/5)`, with the sharp constant, and the coarse count up to energy `9`. In Lean the half-width `W` is fixed while `R` grows, and the numbers `N_R` of active sites are arbitrary with `|N_R - 2 W R| ≤ 1` for all large `R`. The paper prints the theorem for all sequences of half-widths `W_R → W`. See the note on widths below.
5. **Proposition 5.1** (`proposition_5_1`): for fixed `b, η > 0`, small `u` and large `R`, the localized trace at the energy `μ + b u^(2/3)` is at most one plus the number of the strip energies up to `μ + (b + η) u^(2/3)`, up to an error that tends to zero with `u`.

The file `RegistryChallenge.lean` has Theorem 1.1 together with every definition that it uses, and Comparator compares this theorem. Its proof is left open there on purpose, the library has it. The other four theorems are steps of its proof. They are proved in the library and are not compared.

## What is assumed

Every assumption is a named hypothesis in the statement of the theorem that uses it. All of them are defined in `IsingParticleCounting/Defs/Main.lean`. Three of the four sources are papers by the same author.

1. **The theory of the scaling limit** (`ScalingTheory u`), used in Theorem 1.1 and Proposition 3.4. For each field `u > 0` a Hilbert space with a vacuum, the Hamiltonian, a representation of the connected Poincaré group and the joint spectral projections of energy and momentum are given, with the spectrum in the forward cone, a unique vacuum and a mass gap. Scalar products of functionals of the field at positive Euclidean times are the limits of the lattice expectations. The existence is Theorem 8.1, with Section 3, of D. Goel, *Two-Dimensional Ising and φ⁴ Field Theories Consist Entirely of Particles in a Magnetic Field and in the Symmetric Phase*, https://doi.org/10.5281/zenodo.25610937
2. **Bounds in finite sets near the critical temperature** (`PartFourInputs`), used in Theorems 1.1 and 2.1 and both propositions: Proposition 7.4(i), (ii) and Lemma 7.5 of the same paper.
3. **The strip in a weak field** (`PartPInputs`), used in Theorems 1.1 and 4.1: the spontaneous magnetization `M₀ R^(-1/8) (1 + o(1))` and Lemmas 2.3(ii), 2.3(iv), 2.6(iii), 2.7(ii), 2.7(iii) and 2.8 of D. Goel, *McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit*, https://doi.org/10.5281/zenodo.25643382 . Proposition 5.1 needs only Lemma 2.3(ii).
4. **Isolated masses and their upper bounds** (`WeakFieldMasses`), used in Theorem 1.1: Theorem 1.1(i), (iv) and (v) of D. Goel, *Weak Magnetic Fields Create Arbitrarily Many Stable Particles in the Ordered Planar Ising Scaling Limit*, https://doi.org/10.5281/zenodo.25630120 . So the existence of the `j`th particle for all small fields and one half of the mass law, `limsup (m_j(u) - μ) / u^(2/3) ≤ λ_j`, are inputs here, as in the paper. The matching lower bound, the simplicity and the count are what this paper adds.
5. **The irreducible representations of positive mass** (`WignerRealization`), used in Theorem 1.1 and Proposition 3.4: E. Wigner, *On Unitary Representations of the Inhomogeneous Lorentz Group*, Ann. of Math. 40 (1939), 149–204, with the form for two space-time dimensions in Section 3 of https://doi.org/10.5281/zenodo.25610937 . The paper uses this realization without a citation.

**The widths in Theorem 4.1.** The cited paper prints Lemmas 2.6(iii), 2.7(ii), 2.7(iii) and 2.8 for a fixed half-width `W`, and the hypothesis `PartPInputs constWidths` says exactly this. So `theorem_4_1` is about fixed half-widths, and Theorem 1.1 uses only this case.

- The paper prints Theorem 4.1 for all sequences `W_R → W`, and argues in a few sentences of its proof that the four estimates hold with the actual half-width `W_R`. That argument is not in Lean, and it is not assumed in any of the five theorems.
- The library has two more general forms. The coarse count up to energy `9` is proved for all sequences `W_R → W` (`strip_count_coarse'`). The whole theorem holds for every class `𝒲` of sequences of half-widths for which the four estimates hold (`stripCountStatement_of`).

## Where the Lean proof differs from the printed one

- **Exceptional pins (Lemma 2.2).** The printed event asks that every separator has a bad centre. In Lean there are `2k` separators, and the event asks that at least `k` of them have one, so that one constant serves both bounds of the lemma.
- **Row gap and starting bounds (Theorem 2.1).** Lean proves the row gap from the free fermions of the strip without a field and the comparison of covariances. The starting bound for a distant set comes from the three cited statements in finite sets and the bound for two distant patches, which follows from the row gap.
- **Tail and ends (Theorem 2.1(ii), (iii)).** Lean works with the full distances and an `L¹` bound in place of a conditional Cauchy–Schwarz step.
- **Local vectors (Lemma 3.3).** The paper cites a mixing estimate with pins near a line, and mentions that the separator estimate in the proof of Theorem 2.1 gives the same. Lean uses the second way, so this citation is not needed.
- **Representatives (Lemma 3.3).** Convergent scalar products of lattice vectors take the place of the ultraproduct.
- **Reduction to two fermions (Theorem 4.1).** For the inequality for one vector the paper refers to the proof of Lemma 2.4 of the cited paper. It is proved here from Lemma 2.3(ii), (iv) of that paper, the spontaneous magnetization and the free fermions, for every admissible pair of cutoffs. Lemmas 2.6(iii), 2.7(ii), (iii) and 2.8, which are assumed, then give the form that this paper uses.
- **Second localization (Theorem 4.1).** A resolvent of the discrete Laplacian of one wall takes the place of the cutoffs `X₀`, `Y₀`.
- **Plane and strip (Proposition 5.1).** Lean compares the strip with the plane through a long rectangle with plus spins on its whole outer boundary.

## What is not in Lean

- Proofs of the cited results. They are stated in Lean and assumed.
- Theorem 4.1 with the sharp constant for half-widths that vary with `R`, see the note above.
- The lemmas of the paper in the form in which they are printed, where the Lean proof goes another way. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) says for each of them what Lean proves.
- The remark at the end of the proof of Theorem 1.1 that the scaled density of momentum states has the Airy sum as its limit. Lean has the upper bound that the proof uses.
- The remarks in Section 1 on the physical picture and on earlier work, and that the `λ_j` are the Dirichlet eigenvalues of the rescaled Airy operator. In Lean they are defined by the zeros of the Airy function.

## Guide and claim map

[`WHAT_TO_READ.md`](WHAT_TO_READ.md) explains the definitions, the inputs, the order of the files and the checks. [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) puts the theorems of the paper and the steps of their proofs beside their places in Lean.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves exactly the statement in `RegistryChallenge.lean`:

```bash
lake comparator --config comparator.json
lake comparator --paranoid --config comparator.json
```

Expected final line from each command:

```text
Your solution is okay!
```

To see the statements and their axioms:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE`. The symmetric Perron–Frobenius theorem in `IsingParticleCounting/External/FoundationA/Perron.lean` is adapted from the repository `ising-overlap-poles`, copyright (c) 2026 Repository Contributors, MIT License.
