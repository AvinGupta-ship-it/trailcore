# Claims and evidence

**Kinds of evidence.** *Proved*: a written proof in `theory.md`. *Certified*: a certificate accepted by a standalone checker. *Exhaustive*: a complete enumeration of the stated finite domain. *Proof-checked*: unsatisfiability of an explicit formula, with a stored proof that a standalone checker verifies. *Search*: a search with the stated scope, which supports no universal statement. *Open*: neither proved nor refuted.

The proofs have been checked internally and, where they are algorithms, executed. They have not been refereed.

## Theorems

| Claim | Statement | Evidence | Reproduce |
|---|---|---|---|
| Theorem 1 | K₂ implies Kₙ for all n | proved; run as an algorithm on random graphs | `tests/test_typed.py` |
| Theorem 2 | A set system with K₂ is a matroid | proved; 171 complexes refuted by SAT | `checks_theory.py nonmatroids` |
| Prop. 3.4 | Closure under minors, duality, direct sums | proved | |
| Theorem 3, 13 | Trail theorem and rerouting theorem | proved; algorithms run on random gluings | `tests/test_gluing.py`, `tests/test_rerouting.py` |
| Theorem 4 | Domination by self-dual matroids suffices | proved | |
| Theorem 5 | Pairs that no valid split separates obstruct the property | proved | |
| Prop. 5.1, Comp. 5.2 | M(K4) and J fail | proved and certified | `check/verify_obstruction.py` |
| Theorem 6 | Classification for rank or corank ≤ 4, ≤ 9 elements, binary, ternary | proved from an exhaustive computation (two independent programs) and, for binary and ternary matroids, Corollary 8 of [BS23] | `e01_e02_classification.py` |
| Theorem 7 | X10 has the property and is not SBRO | certified | `check/verify_core.py` |
| Theorem 8 | SBRO has infinitely many excluded minors | proved | |
| Theorem 9 | Separated sparse paving matroids have the property | proved; run as an algorithm | `checks_theory.py separated` |
| Theorem 10 | Weight sets with a Kőnig theorem | proved; 133 gadgets confirmed by SAT for two colours, 121 for three | `checks_theory.py weights` |
| Theorems 11, 12, 16 | NP-completeness | proved; gadget properties checked | `checks_theory.py gadgets` |
| Theorem 14 | The K5 matroid (B11) and B10 have the property, are base-orderable, not SBRO, and contain no trail core | property certified, irreducibility of the K5 matroid proved, base-orderability checked, absence of a trail core proof-checked | `check/verify_rerouting.py`, `check/verify_rank5.py`, `check/verify_unsat.py` |
| Theorem 15 | Convex integer systems with Kₙ for some n ≥ 2 are polymatroids | proved; 619 systems confirmed by SAT | `e09_integer_systems.py` |

## Computations

| Claim | Statement | Evidence | Reproduce |
|---|---|---|---|
| Comp. 4.5 | For r ≤ 6, trail cores are the basis families of identically self-dual matroids | exhaustive for r ≤ 3, proof-checked for r = 3 to 6 | `e08_cores_are_matroids.py`, `check/verify_unsat.py` |
| Comp. 6.1 | 1, 3, 17, 730 blocks of rank 1 to 4; irreducible: M(K4) and 57 of rank 4, one of them (J) without M(K4) minor | exhaustive, two programs | `e01_e02_classification.py` |
| Comp. 6.1a | Theorem 6 on all matroids with nine elements | exhaustive | `e01_e02_classification.py` |
| Comp. 6.3 | Two reducible rank-4 blocks without M(K4) minor are not base-orderable | exhaustive | `checks_theory.py orderability` |
| Comp. 12.1 | 34 rank-5 blocks with no self-dual matroid below them; relations B1–B11 | search | representatives in `named.json`, `check/verify_rank5.py` |
| Comp. 12.2 | F1–F4 are the only rank-5 blocks without M(K4) and J minors that have a universally invalid pairing | proof-checked; positive control by enumeration | `check/verify_unsat.py`, `e06_rank5_failures.py` |
| Comp. 13.4 | Largest rerouting systems of the named blocks | exhaustive (deletion procedure) | `tests/test_rerouting.py` |
| Comp. 14.3 | Every gluing of at most four copies of one of B1–B4, or five of one of B5–B11, has a proper colouring | exhaustive; the two-node part by two programs | `e03_critical.py`, `e03_explicit.py` |
| Problem D | All principal extensions of X10, B10 and B11 by one element have the property | certificates found for all 142 | `e07_principal_extensions.py` |
| Comp. 10.5 | Integer systems with small entries | exhaustive | `e09_integer_systems.py` |
| Comp. 7.1 | X10 is the only rank-5 sparse paving matroid on ten elements without M(K4) minor that is not SBRO | proof of unsatisfiability verified by `lrat-check` (several gigabytes, not stored) | `e04_x10_uniqueness.py` |

## Criteria that do not settle B1 to B9

These attempts are recorded because each rules out a proof of a certain form.

| Criterion | Outcome |
|---|---|
| Trail cores | none in B1–B11 |
| Trail cores with a chosen subset of the possible exchanges | none in B1–B11; X10 has one |
| Rerouting systems (words, forward shortcuts) | B10 and B11 only |
| Rerouting with unordered passes and arbitrary order of the pieces | B10 only |
| Search trees in which a new exit may be attached to any earlier entry | nothing beyond B10 and B11 |
| Positivity in the Fourier basis: a function T on the valid splits with (−1)^{\|S\|/2} T̂(S) ≥ 0 for all even S and T̂(∅) > 0 would make every colouring count of a gluing a sum of nonnegative terms | infeasible for B1–B11, and also for X10, so it is weaker than the trail theorem there |

## Open

- Conjecture A (single-copy principle), Problems B to F and 4.6 of `theory.md`.
- The Kőnig property of B1 to B9. A negative answer for one of B5 to B9 would answer the question of Davies and McDiarmid on base-orderable matroids negatively.
