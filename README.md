# Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Preprint (MathPreprints):** [https://mathpreprints.org/CRZCF.ZATOZ](https://mathpreprints.org/CRZCF.ZATOZ)
**Zenodo (v2):** [https://doi.org/10.5281/zenodo.25548228](https://doi.org/10.5281/zenodo.25548228) (all versions: [https://doi.org/10.5281/zenodo.25323499](https://doi.org/10.5281/zenodo.25323499))
**Palomar Registry:** [PALOMAR-2026-12-22-000200](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000200&version=1)
**GitHub (v2):** [https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2)

## Abstract

We give necessary and sufficient conditions for a mapping class group orbit to be dense in its component of the character variety of a closed oriented surface. The criterion holds for every genus at least two and every compact connected Lie group. Ordinary orbit density is equivalent to real Zariski density of the orbit. We also give a test at the representation itself using the algebra of infinitesimal twists, density in the abelian quotient and the motion of individual twists on the simple factors.

Dense image alone does not suffice. We construct a dense representation of a genus-two surface group in SU(3) whose orbit lies in a proper fixed locus. On the locus of dense orbits in each component, normalized symplectic volume is the unique invariant Borel probability. Every other ergodic invariant probability is supported on a proper real algebraic subset.

The results hold even for subgroups containing a positive power of each nonseparating Dehn twist. We prove a generation theorem for the tangent endomorphism algebra by taking limits along twisting sequences and separating roots on a maximal torus. This allows successive twist averages to produce a measure with a nonzero absolutely continuous part from every point satisfying the criterion.

## Contents

- `paper/goldman_dense_orbit_character_varieties_v2.pdf`: compiled PDF (`15` pages, v2).
- `paper/goldman_dense_orbit_character_varieties.tex`: standalone LaTeX source.
- `lean/` and `comparator/`: Lean 4 formalization and `lake comparator` challenge configuration (`nanoda 0.4.32`).
- `timestamps/`: cryptographic timestamp proofs (RFC 3161 + OpenTimestamps).
- `CITATION.cff` and `SHA256SUMS`: citation metadata and file checksums.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties/tree/v2/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000200&version=1). All 3 checked main statements (Theorem 1.1, Theorem 1.2, and the SU(3) example of Section 10), for closed connected G <= U(n) with the trace inner product, are proved from six named results of the literature (Lickorish's twist-generation theorem [FM, 4.13, 8.1], component structure [PX, (A.3)] and [Go], top-stratum stratification [H, 1.4(2), 2.3, 2.4], nondegeneracy [G, 1.7], finite symplectic volume [H, 1.7] and [HP, 4.1], and ergodicity together with volume invariance [PX, (0.2)]) and the existence of a symplectic volume measure passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Two short remarks of Section 2.2 on reading [H] in terms of connections lie outside Lean and are named in the guide; curves are given as words without proving in Lean that those substitutions are Dehn twists about Lickorish's curves; and the final remarks of Section 10 are not among the compared statements.

## Build

```bash
cd paper
pdflatex -interaction=nonstopmode goldman_dense_orbit_character_varieties.tex
pdflatex -interaction=nonstopmode goldman_dense_orbit_character_varieties.tex
pdflatex -interaction=nonstopmode goldman_dense_orbit_character_varieties.tex
```

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:03:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

## Acknowledgments

This work was done overwhelmingly by AI models, under author's supervision and steer, variously using Anthropic's Claude, OpenAI's ChatGPT and Google's Gemini. The author stands behind every result in this paper and assumes full responsibility for its correctness.

## Rights

- Manuscript (`paper/`): All rights reserved. Copyright (C) 2026 Dave Goel.
- Lean 4 formalization (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE-APACHE`).
