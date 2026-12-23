# What to read

This guide belongs to the Lean 4 formalization of *Goldman's Dense Orbit Problem Solved for Every Compact Connected Lie Group* (doi:10.5281/zenodo.25323499, all versions).

## The three main results

| Paper | Lean declaration (`GoldmanDenseOrbits.*`) | File | Cited results it takes |
|---|---|---|---|
| Theorem 1.1 | `thm_1_1` | `Main/Theorems.lean` | all six |
| Theorem 1.2 | `thm_1_2` | `Main/Theorems.lean` | all six |
| Example of Section 10 | `sec10_dense_image_orbit_not_dense` | `Example/SU3.lean` | `LickorishGenerate 2` |

The remark at the end of Section 10, that it is the algebra test that fails for this representation, is not formalized.

All definitions behind these statements are in one file, `Statement/Defs.lean`. `RegistryChallenge.lean` repeats this file and adds the three statements, so it can be read on its own with Mathlib only.

## The cited results

Each is a proposition in `Statement/Defs.lean` and appears as a hypothesis of the theorems. None of them is a result of the paper.

| Hypothesis | Content | Source |
|---|---|---|
| `LickorishGenerate g` | up to inner automorphisms, every mapping class is a product of the `3g - 1` Lickorish twists and their inverses | [FM], Theorem 4.13, with Theorem 8.1 (Dehn, Nielsen, Baer) |
| `ComponentsFact g G` | there is a group `K` that maps onto `G`; the kernel is central and meets the commutator subgroup of `K` in a finite group; every element of this commutator subgroup is a commutator; two representations lie in one component exactly when some lifts of their generators to `K` have the same product of commutators | in the sources `K` is the universal covering group: [PX], Proposition (A.3); [Go], Theorem; its standard structure, a vector group times a compact simply connected group |
| `TopStratumFact g G` | every character lies in an open and closed set that contains a connected, open and dense subset on which all centralizers are conjugate | in the source this set consists of the characters of the flat connections on one principal bundle: [H], Theorems 1.4(2) and 2.3, Lemma 2.4. Bundles are not modeled in Lean |
| `NondegenerateFact g G` | on the top stratum the form `ω` is nondegenerate on cohomology | [G], Theorem 1.7, with the word formula of 3.8 to 3.10 |
| `FiniteVolumeFact g G ν` | the connected pieces of the top stratum have finite symplectic volume | [H], Theorem 1.7, with [HP], Theorem 4.1 for the symplectic form |
| `ErgodicFact g G ν` | the symplectic volume is invariant under the mapping class group, which acts ergodically on every component | [PX], Corollary (0.2) and the paragraph before it |

Theorem 1.2 also states that the normalized volume is invariant. This part is taken from [PX].

The theorems speak about a measure `ν` with `IsSymplecticVolume ν`: it is Lebesgue measure with the density `√|det ω(∂_i, ∂_j)|` in every analytic chart of the top stratum and gives no mass to the complement. That such a measure exists is part of the cited theory ([H], Theorem 1.2). It is not proved here.

To read [H] in this form one uses that central Yang–Mills connections on a bundle with a flat connection are flat, and that the symplectic form there is the cup product form. The paper explains both in Section 2.2. They concern connections and are not part of the Lean files. Two further steps of Section 2.2 are proved in Lean: the product of commutators does not depend on the lifts, and the open and closed set in `TopStratumFact` is a component.

## How the objects are modeled

1. **Groups.** `G` is a closed connected subgroup of the unitary group `U(n)`. Every compact connected Lie group is isomorphic to one of these. The Lie algebra `lieAlg G` consists of the matrices `X` with `exp (tX) ∈ G` for all real `t`. The inner product is `⟨X, Y⟩ = Re tr (X Y*)`. Neither the operators `N_c` nor the normalized volume of a component depend on the choice of the invariant inner product. This is not proved in Lean.
2. **Surface.** The surface enters through its fundamental group with generators `a_i, b_i` and the relator `R = [a_1, b_1] ⋯ [a_g, b_g]`. `mcg g` is the group of automorphisms of the free group that send `R` to a conjugate of `R`. It acts on characters through the orientation-preserving mapping class group.
3. **Curves and twists.** The nonseparating simple closed curves are the images of `a_1` under mapping classes. The twist about `ψ(a_1)` is the conjugate by `ψ` of the substitution `b_1 ↦ b_1 a_1`. The substitutions `twistA`, `twistB` and `twistC` are the twists about the `3g - 1` curves of Lickorish. This translation of curves into words is part of the model and is not proved in Lean. So is the word for the hyperelliptic involution in the example. Condition (1) is `ContainsTwistPowers Λ`: up to inner automorphisms, `Λ` contains a positive power of every such twist, with an exponent of its own for each curve. So `Λ` can be any subgroup of `mcg g` whose image in the mapping class group satisfies (1).
4. **Characters.** `CharSpace g G` is the space of representations modulo conjugation, with the quotient topology and its Borel sets. Components are connected components of this space.
5. **Real Zariski density.** `ZariskiDenseIn S X` says that every conjugation-invariant real polynomial in the matrix coordinates that vanishes on `S` vanishes on `X`.
6. **Cohomology.** Cocycles are functions on the surface group with `u (xy) = u x + Ad ρ(x) (u y)`. `omega` is the cup product paired with the inner product and evaluated on the fundamental class, written with the letters of the relator.
7. **The four tests.** `CentralizerTest`, `AbelianTest`, `AlgebraTest` and `MotionTest` are the four parts of condition 3. The maximal algebra (4) is described by `IsBlockOperator`: an operator that maps each simple block to itself and acts on the central block through an endomorphism of `H¹(S, ℝ)`.

## Where the steps of the proof are

| Paper | Declaration | Folder |
|---|---|---|
| Basic facts on the group and its Lie algebra | `lieFacts` | `Lie/Basic.lean` |
| Section 2, components and the free first pair | `componentFacts` | `Chart/` |
| Section 2, analytic charts, null sets | `chartFacts` | `Chart/` |
| Section 2, an invariant polynomial vanishes on a whole component or only on a null set of it | `volumeFacts` | `Main/Volume.lean` |
| Section 3, display (5) and the form `ω` | `omegaStmt` | `Cohomology/` |
| Proposition 4.2, the twists span the tangent space | `twistSpan` | `Span/` |
| Lemma 5.1, root squares and pairs in general position | `generic`, `goodPair` | `Lie/` |
| Proposition 6.1, the maximal algebra | `maxAlgebra` | `Algebra/` |
| Section 7, necessity of the tests | `polynomialFacts`, `necessity` | `Necessity/` |
| Section 8, display (16), the averaging kernels | `kernels` | `Average/` |
| Lemma 8.1, ergodicity of `Λ` | `lambda_ergodic` | `Main/Assembly.lean` |
| Proposition 9.1, the positive part | `positive` | `Average/` |
| Section 9.1, the two theorems | `criterion`, `measures` | `Main/Assembly.lean` |
| Inner automorphisms and condition (1) | `saturate`, `orbit_saturate` | `Main/Saturation.lean` |

These declarations take facts such as `OmegaStmt g G` as hypotheses where they use them. `Main/Plan.lean` states these facts, and each of them is proved in the declaration of the table. `Main/Theorems.lean` puts everything together, so that only the cited results and the given volume remain.

## Where the proofs differ from the paper

1. **Proposition 4.2** uses no semialgebraic geometry. It starts at one representation in general position with a real Zariski dense orbit, composes twists with independent parameters, and bounds the rank with a lemma on analytic functions that are algebraic over the rational functions (`Analytic/RankLemma.lean`).
2. **General position** is described by fixed vectors in tensor powers, without a maximal torus and without the Weyl integration formula.
3. **Lemma 5.1** uses the second-order expansion of the paper. That the root squares span is proved with commutators and not with paths in the Dynkin diagram.
4. **Proposition 9.1** is proved by contradiction. If every composition of averages gave a null set full mass, there would be an analytic family of maximal rank through the given representation that lies in the exceptional set for almost every parameter. The four tests at this representation show that the family is submersive at some parameter. No disks are used.

## Earlier declarations

`Paper/Statements.lean` keeps the 19 statements of the first version of this folder: computations for the `SU(3)` example, the algebraic steps of Sections 5 to 7, and the deductions of Section 9 for abstract group actions. The main theorems use some of them. `CLAIM_MAP.tsv` lists them after the main results.

## Checks

`bash scripts/check.sh` checks the hashes in `FROZEN_STATEMENTS_SHA256SUMS`, scans the sources, builds the library and compares the axioms of every declaration in `CLAIM_MAP.tsv` with `AUDIT.md`. `lake env lean PrintAxioms.lean` prints the three main statements with their axioms.

`lake comparator` checks that the library proves exactly the statements in `RegistryChallenge.lean`:

```bash
lake comparator --config=comparator.json
lake comparator --paranoid --config=comparator.json
```

## References

- [FM] B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press, 2012.
- [G] W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in Mathematics **54** (1984), 200–225.
- [Go] M. Gotô, *A theorem on compact semi-simple groups*, Journal of the Mathematical Society of Japan **1** (1949), 270–272.
- [H] J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The stratification*, Mathematische Zeitschrift **221** (1996), 83–92, doi:10.1007/BF02622101. Theorem numbers follow the author version dg-ga/9411007v1.
- [HP] J. Huebschmann, *Poisson structures on certain moduli spaces for bundles on a surface*, Annales de l'Institut Fourier **45** (1995), 65–91.
- [PX] D. Pickrell and E. Z. Xia, *Ergodicity of mapping class group actions on representation varieties, I. Closed surfaces*, Commentarii Mathematici Helvetici **77** (2002), 339–362.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
