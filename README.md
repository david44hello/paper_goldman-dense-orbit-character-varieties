# Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/CRZCF.ZATOZ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25685317  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25323499  
**Hexagon Math:** https://hexagonmath.org/2612.06323

## Abstract

We solve Goldman's dense orbit problem for every compact connected Lie group and every closed, connected, oriented surface of genus at least two. On each component of the character variety, an orbit under the orientation-preserving mapping class group (or any subgroup containing a positive power of each nonseparating Dehn twist) is dense if and only if it is real Zariski dense, and if and only if the representation satisfies a pointwise criterion on centralizers, abelian density, infinitesimal twists, and cyclic twist motion on each simple factor. Dense image alone does not suffice: we construct a genus-two representation with dense image in SU(3) whose orbit lies in a proper fixed locus. Finally, on each component, normalized symplectic volume is the unique Borel probability invariant under this group giving full mass to the dense-orbit locus, while every other ergodic invariant Borel probability is supported in a proper real algebraic subset.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000200&version=1). All 3 checked main statements (Theorem 1.1, Theorem 1.2, and the SU(3) example of Section 10), for closed connected G <= U(n) with the trace inner product, are proved from six named results of the literature (Lickorish's twist-generation theorem [FM, 4.13, 8.1], component structure [PX, (A.3)] and [Go], top-stratum stratification [H, 1.4(2), 2.3, 2.4], nondegeneracy [G, 1.7], finite symplectic volume [H, 1.7] and [HP, 4.1], and ergodicity together with volume invariance [PX, (0.2)]) and the existence of a symplectic volume measure passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Two short remarks of Section 2.2 on reading [H] in terms of connections lie outside Lean and are named in the guide; curves are given as words without proving in Lean that those substitutions are Dehn twists about Lickorish's curves; and the final remarks of Section 10 are not among the compared statements.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_goldman-dense-orbit-character-varieties/

## Contents

- `paper/goldman_dense_orbit_character_varieties_v3.pdf`: the paper (v3, 24 pages).
- `paper/goldman_dense_orbit_character_varieties_v3.tex`: its LaTeX source.
- `paper/figures/fig1_goldman_landscape.pdf, paper/figures/fig2_su3_root_walls.pdf, paper/figures/fig3_su3_hyperelliptic.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:03:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 12:10:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981832** (`2026-12-27 12:25:00 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
