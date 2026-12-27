# Changelog

## 0.2.0

- Formal proofs of the theorems in Lean 4 (`lean/`, `docs/formalisation.md`).
- Theorem 11 is a dichotomy: for every matroid without the Kőnig property the two-colour problem is NP-complete. The earlier statement covered matroids with an M(K4) or J minor.
- Theorem 15: the proof covered the first step from an end of an edge of the convex hull, while the statement concerns all consecutive points. The missing case, a gap in the middle of an edge, is treated in Lemma 10.3b. The statement is unchanged.
- Theorem 16 holds under weaker assumptions, and Theorem 12 follows from it.
- Proposition 4.7: classification of the identically self-dual matroids of rank at most five without universally valid pairing.
- Computation 12.1: complete list of the 41 critical blocks of rank five, in place of a sample; the relation B12 is new and has the Kőnig property. Corollary 13.5 reduces the property for matroids of rank at most five to nine relations.
- Computation 7.1 (uniqueness of X10) has an exhaustive search as a second proof.
- Theorem 6 refers to Theorem 7 of Bérczi and Schwarcz (it was cited as Corollary 8); credits and references extended.
- `trailcore.systems.path_graph`; the four matroids of Proposition 4.7 in `trailcore.named`.

## 0.1.0

First release.

- Matroids, block minors, orderability properties, canonical forms, enumeration up to eight elements.
- Trail cores, self-dual matroids below a block, rerouting systems.
- Colouring of gluings and typed graphs; decision of the Kőnig property with certificates.
- Weight sets and integer systems with obstruction graphs.
- Standalone checkers, certificates, experiments with stored results, manuscripts.
