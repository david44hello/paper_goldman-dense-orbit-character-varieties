# Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group*.

## Summary

We give necessary and sufficient conditions for a mapping class group orbit to be dense in its component of the character variety of a closed oriented surface. The criterion holds for every genus at least two and every compact connected Lie group. Ordinary orbit density is equivalent to real Zariski density of the orbit. We also give a test at the representation itself using the algebra of infinitesimal twists, density in the abelian quotient, and the motion of individual twists on the simple factors.

Dense image alone does not suffice. We construct a dense representation of a genus-two surface group in `SU(3)` whose orbit lies in a proper fixed locus. On the locus of dense orbits in each component, normalized symplectic volume is the unique invariant Borel probability. Every other ergodic invariant probability is supported on a proper real algebraic subset.

The results hold even for subgroups containing a positive power of each nonseparating Dehn twist. We prove a generation theorem for the tangent endomorphism algebra by taking limits along twisting sequences and separating roots on a maximal torus. This allows successive twist averages to produce a measure with a nonzero absolutely continuous part from every point satisfying the criterion.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goldman_dense_orbit_character_varieties_v1.pdf` | Frozen `v1` manuscript PDF (15 pages) |
| `paper/goldman_dense_orbit_character_varieties.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`GoldmanDenseOrbits`, `19` `PROVED` declarations across `20` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`19` `PROVED` declarations, `0` custom axioms; character variety, mapping class group, and symplectic volume kept in paper):** We verify selected steps in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`. For abstract group actions we prove the deduction of the ergodicity of the subgroup (Lemma 8.1) and of both main theorems (Section 9.1) from the paper's intermediate results. We also prove the root-system and linear-algebra steps behind the maximal twist algebra (Lemma 5.1 and Section 6.2), the uniform exponent for roots of unity (Lemma 7.1), and the computations of the genus-two `SU(3)` example (Section 10), including that for an irrational angle ratio the image of the even subgroup is dense in `SU(3)`. The character variety, the mapping class group, and the symplectic volume remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
