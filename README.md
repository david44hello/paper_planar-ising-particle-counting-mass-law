# Counting Particles Proves McCoy and Wu's (1978) Leading Airy Mass Law at Every Fixed Level of the Ordered Planar Ising Scaling Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/JLPDQ.NZZWL  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25646086  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25646085

## Abstract

In the McCoy-Wu picture, a weak magnetic field confines pairs of domain walls in the ordered planar Ising model. We prove the leading mass formula for every fixed particle index in the scaling limit, counting multiplicities. The scaled mass shifts converge to the successive Dirichlet Airy levels, each eventually represented by a single particle in its own fixed small neighbourhood. Previous work gave upper bounds at all fixed levels and equality at the lowest. To obtain the reverse bounds we count states per unit length. An estimate for two distant excitations gives an approximately subadditive local trace. Its comparison with a strip heat kernel retains the exact contribution of the free centre coordinate and excludes additional particles in the scaling window.

## Formal verification (Lean 4)

Theorem numbers as in version 1 of the paper.

Lean 4 proves Theorem 1.1 given results from three earlier Ising papers and Wigner’s classification of positive-mass representations. These are explicit inputs whose proofs remain outside Lean. For each fixed positive index j, the inputs give existence of the jth particle for sufficiently small fields and an upper bound on the limsup of its scaled mass shift. The proof gives the matching lower bound, eventual simplicity and the count with multiplicity in bounded intervals whose endpoints avoid the Airy levels. The sharp estimate in Theorem 4.1 covers half-widths fixed as the lattice scale changes. This suffices for Theorem 1.1. The general sharp estimate for varying half-widths remains outside Lean.

Lean 4 source: https://github.com/david44hello/paper_planar-ising-particle-counting-mass-law/tree/main/lean

`lake comparator` compares Theorem 1.1 alone. The checks include `nanoda 0.4.32`. See the [checks and assumptions](lean/README.md) and [proof guide](lean/WHAT_TO_READ.md).

## Contents

- `paper/planar_ising_particle_counting_mass_law_v1.pdf`: the paper (v1, 13 pages).
- `paper/planar_ising_particle_counting_mass_law_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `LICENSE-APACHE`, `NOTICE`: license and third-party attribution notices.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`) and repository documentation: Apache License 2.0 (see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1.01`** — [`timestamps/v1.01/TIMESTAMP_PROOF.md`](timestamps/v1.01/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1.01/SHA256SUMS.txt`](timestamps/v1.01/SHA256SUMS.txt) (189 files: lean/) | RFC 3161 (DigiCert): `2026-12-26 15:57:36 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-26 15:57 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 03:55:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981638** (`2026-12-26 04:22:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
