# Formal verification

The directory `lean/` contains a development in Lean 4 (version 4.37.1) with Mathlib. It verifies the statements of `theory.md`; the two manuscripts state the same results. This file maps each statement to its formal counterpart and lists what is not formalised.

## What is trusted

- No proof uses `sorry`, `native_decide` or an axiom other than `propext`, `Classical.choice` and `Quot.sound`. `lean/Trailcore/Audit.lean` checks this for every name in the table below when the project is built.
- Finite facts are checked by the kernel of Lean. Where a statement rests on the unsatisfiability of a propositional formula, the refutation was found by CaDiCaL and is stored in `lean/Trailcore/data`. `Sat.lean` contains a verified checker: every clause of the formula is given by a short description, the soundness of the descriptions is a theorem, and the kernel evaluates the function that recomputes the clauses and checks each step by unit propagation. Neither the solver nor the script that wrote the files (`lean/scripts/refutations.py`) is trusted.
- What remains to be checked by a reader is that the definitions say what the text says. The central ones are `TypedGraph`, `TypedGraph.Coverable`, `TypedGraph.Colourable` and `KonigN` in `Typed.lean`, `indepSys`, `Konig` and `splits` in `Konig.lean`, `SBRO` in `Criteria.lean`, `IsRerouting` in `Rerouting.lean`, `IsTrailCore` in `Core.lean`, `HasMinorIso` in `Blocks.lean`, and `WeightKonig` and `WeightCondition` in `Weights.lean`. Matroids and minors are those of Mathlib.

## Statements

All names are in the namespace `Trailcore`.

| Statement in `theory.md` | Formal statement | Remarks |
|---|---|---|
| Kőnig's theorem | `konig_edge_colouring` |  |
| Lemma 0.5 | `sbro_iff_reducible` |  |
| Theorem 1 | `konigN_of_two` |  |
| Lemma 2.1, Theorem 2 | `exists_matroid_of_konig` |  |
| Lemma 3.2 | `Reroutable.exists_system`, `exists_unsolvable` | one side of a graph; systems without solution |
| Lemma 3.3 | `realise` | with a bound for the size |
| Proposition 3.4 | `Konig.minor`, `Konig.dual`, `Konig.sum` |  |
| Theorem 3, Corollary 4.2(a) | `IsTrailCore.isRerouting`, `gluing_colourable`, `Reroutable.konig` | special case of Theorem 13 |
| Corollary 4.2(b) | `Reroutable.common_cover`, `SBRO.common_cover` |  |
| Lemma 4.3 | `isTrailCore_of_selfDual` |  |
| Theorem 4, Remark 4.4 | `SelfDualDominated.konig`, `SBRO.konig` |  |
| Computation 4.5 | `IsTrailCore.exists_matroid_of_six` | complete |
| Proposition 4.7 | `selfDual_classification`, `AG_exceptional`, `AGU_exceptional`, `D168_exceptional`, `D182_exceptional`, `basesAG_spec`, `basesAGU_spec`, `basesD168_spec`, `basesD182_spec`, `AG_minor`, `AGU_minor`, `D168_minor`, `D182_minor` | complete |
| Theorem 5 | `not_konigN_of_unseparated` |  |
| Proposition 5.1, Computation 5.2 | `MK4_not_konigN`, `MJ_not_konigN` |  |
| Theorem 6 | `classification`, `classification_of_exclusion`, `no_minor_of_konig` | for binary and ternary matroids Theorem 7 of [BS23] is a hypothesis |
| Corollary 6.2 | `excludedMinor_rank_le_four`, `MK4_excluded`, `MJ_excluded` |  |
| Computation 6.3 | `O₁_properties`, `O₂_properties` | the two matroids; not the number of blocks |
| Theorem 7 | `X10_konig_not_sbro`, `X10_excluded`, `sbro_of_konig_of_card_le_nine`, `basesX10_eq` |  |
| Theorem 8 | `exists_excludedMinor` |  |
| Theorem 9 | `IsSparsePaving.konig` |  |
| Corollary 9.1 | `exists_konig_not_sbro` |  |
| Theorem 10 | `weight_theorem` | condition (3) is stated for pairs of weights, not with suprema |
| Lemma 10.3 | `isRigid_of_line`, `step_of_end` |  |
| Lemma 10.3a | `IsRigid.not_konigN`, `IsRigid.sum_le` |  |
| Lemma 10.3b | `no_gap` |  |
| Theorem 15 | `step_of_edge`, `KonigN.polymatroid` |  |
| Corollary 10.4 | `exists_matroid_of_konigN`, `linear_system`, `box_of_konigN`, `konigN_box` |  |
| Example 10.6 | `holeSystem_not_konigN` |  |
| Proposition 10.7 | `exists_lift`, `konig_of_lift` |  |
| Lemma 11.1 | `exists_broadcaster` |  |
| Lemma 11.2 | `IsSplitFamily.exists_clause`, `isSplitFamily_splits` |  |
| Theorem 11, Corollary 11.3 | `two_colour_dichotomy` | the reduction; see below |
| Theorem 16 | `graph_reduction`, `triple_reduction`, `not_rigidBound` | the reductions; see below |
| Theorem 12 | `weight_reduction` | the reduction; see below |
| Computation 12.1 | `F1_excluded` to `F4_excluded`, `B1_excluded` to `B12_excluded`, `B1_no_invalid` to `B9_no_invalid`, `B1_no_core` to `B9_no_core`, `B5_baseOrderable` to `B9_baseOrderable` | the stated properties of F1–F4 and of the representatives of B1–B12; that the list is complete is stated as `CriticalList` and not proved |
| Computation 12.2 | `exists_split_transversal`, `BaseOrderable.split_transversal` | complete |
| Theorem 13 | `gluing_colourable`, `IsRerouting.prod`, `IsRerouting.exists_proper` |  |
| Proposition 13.2 | `isTrailCore_of_selfDual`, `IsTrailCore.isRerouting`, `IsRerouting.sUnion`, `exists_largest_rerouting` |  |
| Corollary 13.3 | `Reroutable.konig`, `Reroutable.common_cover` |  |
| Corollary 13.5 | `konig_of_criticalList` | with the completeness of the list in Computation 12.1, stated as `CriticalList`, as a hypothesis |
| Computation 13.4 | `B1_no_rerouting` to `B9_no_rerouting`, `B10_properties`, `B11_properties`, `B12_properties` | B1–B9 contain none, B10, B11 and B12 are rerouting systems |
| Theorem 14 | `B10_properties`, `B11_properties`, `B12_properties`, `B10_no_core`, `B11_no_core`, `B12_no_core`, `basesB11_eq`, `splitsB11_eq` |  |
| Proposition 14.2 | `exists_smaller_gluing` |  |
| Computation 15.1 | `relation_unique`, `relationImages_spec`, `relation_gluing` | complete |

The text of the proofs in `theory.md` and the formal proofs differ in some places. Gluings with several nodes are treated as one node with the product relation (`IsRerouting.prod`), so Theorem 13 is proved for one node. Proposition 3.4 is proved directly for typed graphs. In Theorem 8 the random choice is replaced by an exact count. The conclusion of Theorem 15 about polymatroids is proved directly and does not use the characterisation of generalised polymatroids by edge directions.

## Not formalised

- **Complexity.** The reductions behind Theorems 11, 12 and 16 are verified: a graph is constructed that satisfies the local condition, that has a proper colouring if and only if the instance of the classical problem has a solution, and whose size is bounded by a polynomial. That *n*-colourability of graphs for *n* ≥ 3 and 2-colourability of 3-uniform hypergraphs are NP-complete, that the problems are in NP, and that the constructions can be carried out in polynomial time is not formalised.
- **Quoted theorem.** For binary and ternary matroids Theorem 6 uses Theorem 7 of [BS23], which appears as the hypothesis of `classification_of_exclusion`.
- **Numbers from enumerations.** The numbers of blocks in Computation 6.1, the comparison on nine elements in Computation 6.1a, the number 482 in Computation 6.3, and the count of principal extensions in Problem D were obtained by programs, as described in `results.md`. No theorem depends on them.
- **Computation 12.1.** That the list of 41 matroids is complete rests on proofs of unsatisfiability of 10 GB in total, which were verified by the external program `lrat-check`. In Corollary 13.5, the only statement that depends on it, it is a hypothesis.
- **Computation 7.1** (uniqueness of X10) and **Computation 14.3** (reducible configurations for B1 to B11) are exhaustive computations by programs, each carried out in two ways. No theorem depends on them.
- **Tests.** Computations 2.2, 9.2, 10.1 and 10.5 are tests of theorems that are verified in general.
- **Running times** of algorithms.

## Building

```
cd lean
lake exe cache get   # downloads the compiled Mathlib
lake build
```

The largest files, which contain refutations, need about 5 GB of memory each. On a machine with less than 16 GB set `LEAN_NUM_THREADS=1`, so that files are compiled one at a time; the build then takes about 25 minutes. The last file, `Audit.lean`, stops the build if a statement of the table uses an axiom that is not listed above.

The compiled files can be checked a second time by the program `leanchecker`, which is part of the Lean distribution and passes every declaration to the kernel again: `lake env leanchecker Trailcore.Typed`, and likewise for the other files.
