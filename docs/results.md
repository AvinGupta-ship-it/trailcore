# Claims and evidence

**Kinds of evidence.** *Lean*: a formal proof, see `formalisation.md`. *Certified*: a certificate accepted by a standalone checker. *Exhaustive*: a complete enumeration of the stated finite domain by a program. *Proof-checked*: unsatisfiability of an explicit formula, with a stored proof that a standalone checker verifies. *Search*: a search with the stated scope, which supports no universal statement. *Open*: neither proved nor refuted.

All theorems have a written proof in `theory.md`. The text has not been refereed.

## Theorems

| Claim | Statement | Evidence | Further checks |
|---|---|---|---|
| Theorem 1 | K₂ implies Kₙ for all n | Lean | run as an algorithm on random graphs, `tests/test_typed.py` |
| Theorem 2 | A set system with K₂ is a matroid | Lean | 171 complexes refuted by SAT, `checks_theory.py nonmatroids` |
| Prop. 3.4 | Closure under minors, duality, direct sums | Lean | |
| Theorems 3, 13 | Trail theorem and rerouting theorem | Lean | algorithms run on random gluings, `tests/test_gluing.py`, `tests/test_rerouting.py` |
| Theorem 4 | Domination by self-dual matroids suffices | Lean | |
| Prop. 4.7 | Identically self-dual matroids of rank at most five without universally valid pairing: four matroids | Lean | enumeration, and test of the tables in [GHSV24], `e05_self_dual.py` |
| Theorem 5 | Pairs that no valid split separates obstruct the property | Lean | |
| Prop. 5.1, Comp. 5.2 | M(K4) and J fail | Lean | certified, `check/verify_obstruction.py` |
| Theorem 6 | Classification for rank or corank ≤ 4, ≤ 9 elements, binary, ternary | Lean; for binary and ternary matroids with Theorem 7 of [BS23] as hypothesis | exhaustive, two programs, `e01_e02_classification.py` |
| Theorem 7 | X10 has the property and is not SBRO | Lean | certified, `check/verify_core.py` |
| Theorem 8 | SBRO has infinitely many excluded minors | Lean | |
| Theorem 9 | Separated sparse paving matroids have the property | Lean | run as an algorithm, `checks_theory.py separated` |
| Theorem 10 | Weight sets with a Kőnig theorem | Lean | 133 gadgets confirmed by SAT for two colours, 121 for three, `checks_theory.py weights` |
| Theorem 11 | The two-colour problem of a matroid is trivial or NP-complete | reduction in Lean; NP-completeness of the source problem quoted | gadgets for M(K4), J and F1–F4, `checks_theory.py gadgets` |
| Theorems 12, 16 | NP-completeness for weights and integer systems | reductions in Lean; NP-completeness of the source problems quoted | |
| Theorem 14 | The K5 matroid (B11), B10 and B12 have the property, are base-orderable, not SBRO, and contain no trail core | Lean | `check/verify_rerouting.py`, `check/verify_rank5.py`, `check/verify_unsat.py` |
| Theorem 15 | Integer systems with Kₙ for some n ≥ 2 have a polymatroid as convex hull | Lean | 619 systems and 600 systems with gaps confirmed by SAT, `e09_integer_systems.py` |
| Prop. 14.2 | Reducible configurations do not occur in smallest uncolourable gluings | Lean | |

## Computations

| Claim | Statement | Evidence | Reproduce |
|---|---|---|---|
| Comp. 4.5 | For r ≤ 6, trail cores are the basis families of identically self-dual matroids | Lean; proof-checked | `check/verify_unsat.py`, `e08_cores_are_matroids.py` |
| Comp. 6.1 | 1, 3, 17, 730 blocks of rank 1 to 4; irreducible: M(K4) and 57 of rank 4, one of them (J) without M(K4) minor | exhaustive, two programs | `e01_e02_classification.py` |
| Comp. 6.1a | Theorem 6 on all matroids with nine elements | exhaustive | `e01_e02_classification.py` |
| Comp. 6.3 | Two reducible rank-4 blocks without M(K4) minor are not base-orderable | the two matroids: Lean; that there are no others: exhaustive | `checks_theory.py orderability` |
| Comp. 7.1 | X10 is the only rank-5 sparse paving matroid on ten elements without M(K4) minor that is not SBRO | exhaustive search; second proof by a refutation verified by `lrat-check` | `e04_x10_uniqueness.py` |
| Comp. 10.5 | Integer systems with small entries | exhaustive | `e09_integer_systems.py` |
| Comp. 12.1 | Exactly 41 rank-5 blocks without M(K4) and J minors have no self-dual matroid below them: F1–F4 and 37 with the relations B1–B12 | exhaustive, by proofs of unsatisfiability verified by `lrat-check`; the stated properties of F1–F4 and of the representatives of B1–B12: Lean | `e10_critical_blocks.py`, `check/verify_rank5.py` |
| Comp. 12.2 | F1–F4 are the only rank-5 blocks without M(K4) and J minors that have a universally invalid pairing | Lean; proof-checked; positive control by enumeration | `check/verify_unsat.py`, `e06_rank5_failures.py` |
| Cor. 13.5 | A matroid of rank or corank ≤ 5 or with ≤ 11 elements has the property if it has no minor among M(K4), J, F1–F4 and the 19 matroids with the relations B1–B9 | Lean, with the completeness of the list in Comp. 12.1 as hypothesis | |
| Comp. 13.4 | B1–B9 contain no rerouting system, B10, B11 and B12 are rerouting systems | Lean; deletion procedure | `tests/test_rerouting.py` |
| Comp. 14.3 | Every gluing of at most four copies of one of B1–B4, or five of one of B5–B11, has a proper colouring | exhaustive; the two-node part by two programs | `e03_critical.py`, `e03_explicit.py` |
| Comp. 15.1 | Relations on six ports that do not come from matroids | Lean | `checks_theory.py relations` |
| Problem D | All principal extensions of X10, B10, B11 and B12 by one element have the property | certificates found for all 195 | `e07_principal_extensions.py` |

## Criteria that do not settle B1 to B9

These attempts are recorded because each rules out a proof of a certain form.

| Criterion | Outcome |
|---|---|
| Trail cores | none in B1–B12 |
| Trail cores with a chosen subset of the possible exchanges | none in B1–B11; X10 has one |
| Rerouting systems (words, forward shortcuts) | B10, B11 and B12 only |
| Rerouting with unordered passes and arbitrary order of the pieces | B10 only |
| Search trees in which a new exit may be attached to any earlier entry | nothing beyond B10 and B11 |
| Positivity in the Fourier basis: a function T on the valid splits with (−1)^{\|S\|/2} T̂(S) ≥ 0 for all even S and T̂(∅) > 0 would make every colouring count of a gluing a sum of nonnegative terms | infeasible for B1–B11, and also for X10, so it is weaker than the trail theorem there |

## Open

- Conjecture A (single-copy principle), Problems B to F and 4.6 of `theory.md`.
- The Kőnig property of B1 to B9, which are the only open cases among rank-5 blocks. By Theorem 11 each of them has a trivial or an NP-complete two-colour problem. A negative answer for one of B5 to B9 would answer the question of Davies and McDiarmid on base-orderable matroids negatively.
