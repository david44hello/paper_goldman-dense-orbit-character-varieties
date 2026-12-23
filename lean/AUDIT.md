# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GoldmanDenseOrbits.chartFacts` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.componentFacts` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.goodPair` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.kernels` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.lambda_ergodic` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.lem51_root_squares_span` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.lem71_uniform_exponent` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.lem81_deduction` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.maxAlgebra` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.necessity` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.omegaStmt` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.positive` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_Y_entries` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_Y_formula` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_adX0_sq` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_bracket_U` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_circle_dense` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_dense_even` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_dense_image_orbit_not_dense` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_inverse_not_conj` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_lieSpan_su3` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_relations` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_s1s2_circle` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec10_s_mem_SU3` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec1_finite_index_pow` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.sec62_rankOne_generate` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.thm11_deduction` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.thm12_dichotomy_deduction` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.thm12_unique_deduction` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.thm_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GoldmanDenseOrbits.twistSpan` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
