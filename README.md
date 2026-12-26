# Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JLPDQ.NZZWL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25662410  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646085

## Abstract

In the McCoy-Wu picture, a weak magnetic field confines pairs of domain walls in the ordered planar Ising model. We prove the leading mass formula for every fixed particle index in the scaling limit, counting multiplicities. The scaled mass shifts converge to the successive Dirichlet Airy levels, each eventually represented by a single particle in its own fixed small neighbourhood. Previous work gave upper bounds at all fixed levels and equality at the lowest. To obtain the reverse bounds we count states per unit length. An estimate for two distant excitations gives an approximately subadditive local trace. Its comparison with a strip heat kernel retains the exact contribution of the free centre coordinate and excludes additional particles in the scaling window.

## Lean 4 Verification

Lean 4 proves Theorem 1.1 given results from three earlier Ising papers and Wigner’s classification of positive-mass representations. These are explicit inputs whose proofs remain outside Lean. For each fixed positive index j, the inputs give existence of the jth particle for sufficiently small fields and an upper bound on the limsup of its scaled mass shift. The proof gives the matching lower bound, eventual simplicity and the count with multiplicity in bounded intervals whose endpoints avoid the Airy levels. The sharp estimate in Theorem 4.1 covers half-widths fixed as the lattice scale changes. This suffices for Theorem 1.1. The general sharp estimate for varying half-widths remains outside Lean.

Lean 4 source: https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/tree/main/lean

`lake comparator` compares Theorem 1.1 alone. The checks include `nanoda 0.4.32`. See the [checks and assumptions](lean/README.md) and [proof guide](lean/WHAT_TO_READ.md).

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planar-ising-particle-counting-mass-law/

## Contents

- `paper/planar_ising_particle_counting_mass_law_v2.pdf`: the paper (v2, 13 pages).
- `paper/planar_ising_particle_counting_mass_law_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v1.01/SHA256SUMS.txt) (189 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 15:57:36 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 15:57 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:55:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981638** (`2026-12-26 04:22:39 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 17:15:54 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981712** (`2026-12-26 17:54:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
