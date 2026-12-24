<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-22-000200](https://palomar-registry.org/entry?id=PALOMAR-2026-12-22-000200&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 22, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_goldman-dense-orbit-character-varieties/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_goldman-dense-orbit-character-varieties).

This folder proves the main results of *Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group* in Lean 4:

- **Theorem 1.1** (`thm_1_1`): for a surface of genus `g ≥ 2`, a closed connected subgroup `G` of `U(n)` (every compact connected Lie group is isomorphic to one) and a group `Λ` of mapping classes containing a positive power of every nonseparating Dehn twist, the orbit of a character is dense in its component exactly when it is real Zariski dense there, and exactly when four tests on the representation hold.
- **Theorem 1.2** (`thm_1_2`): on each component, the normalized symplectic volume is the only invariant probability giving full mass to the characters with dense orbit. Every other ergodic invariant probability on the component is supported in the zero set of an invariant polynomial that does not vanish on the whole component.
- **The example of Section 10** (`sec10_dense_image_orbit_not_dense`): a representation of the genus-two surface group in `SU(3)` with dense image whose orbit is not dense in its component.

The two theorems take six cited results as hypotheses, and the symplectic volume as a measure with its defining property. The example takes one of the six. All other steps of the proofs are carried out in Lean. The hypotheses, their sources, the way two of the sources are read, and the modeling choices are in [WHAT_TO_READ.md](WHAT_TO_READ.md).

Every checked declaration uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The one file with open proofs is `RegistryChallenge.lean`, which holds the compared statements for `lake comparator`.

## How to verify

Install Lean with `elan` (the version is pinned in `lean-toolchain`) and run this in the `lean/` folder:

```bash
bash scripts/check.sh
```

The script checks the hashes of the statement files, scans all sources, builds the library and compares the reported axioms with `AUDIT.md`. The last line reads `PASS Build, source scan and mapped declaration audit.` The comparison with `RegistryChallenge.lean` is a separate command, `lake comparator --config=comparator.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
