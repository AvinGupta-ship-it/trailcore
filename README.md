# trailcore

Exchange structure, certificates and colouring algorithms for Kőnig's edge-colouring theorem under general local constraints.

The edges of a bipartite multigraph carry types. In a proper colouring, the types of the edges of one colour at a vertex must form an independent set of a matroid (or a vector of a given integer system). The number of colours is at least the number of independent sets needed at a single vertex. A matroid has the **Kőnig property** if this local bound is always attained. For rank one this is Kőnig's theorem of 1916.

The package decides the property where the theory allows it, produces certificates for both answers, and colours graphs.

```python
from trailcore import Matroid, TypedGraph, colour, covering_number, koenig_status, named

koenig_status(named("X10")).answer  # 'yes'
koenig_status(named("M(K4)")).graph  # a typed graph that needs more colours than any vertex does
koenig_status(named("B9")).answer  # 'undecided': an open case, with the critical block minors listed

m = Matroid.uniform(2, 4)
g = TypedGraph.of([("u", "x", 0), ("u", "x", 1), ("u", "y", 2), ("v", "x", 2), ("v", "y", 2)])
colour(g, m, covering_number(m, g))  # one colour for each edge
```

```
$ trailcore status J --certificate J.json
$ trailcore weights 0.35 0.30
$ trailcore names
```

## Results behind the package

| Statement | Where |
|---|---|
| Two colours decide the property; it forces a matroid; it is closed under minors, duals, direct sums | `docs/theory.md`, Theorems 1 and 2, Proposition 3.4 |
| Rerouting theorem: a local condition under which augmenting trails can always be repaired | Theorem 13 |
| For rank or corank at most 4, at most 9 elements, binary, or ternary: Kőnig property ⇔ strongly base reorderable ⇔ no M(K4) or J minor | Theorem 6 |
| X10 and a matroid on the edges of K5 have the property without being strongly base reorderable | Theorems 7 and 14 |
| Strongly base reorderable matroids have infinitely many excluded minors | Theorem 8 |
| Integer systems: the property for one number n ≥ 2 of colours forces a polymatroid if the system is convex | Theorem 15 |
| Bin packing: complete list of the weight sets with a Kőnig theorem | Theorem 10 |
| NP-completeness outside these classes | Theorems 11, 12 and 16 |

`docs/results.md` lists for every claim the kind of evidence and the command that reproduces it. The proofs have been checked internally and have not been refereed.

## Installation

Python 3.11 or later.

```
pip install .            # the package; depends on python-sat
pip install '.[dev]'     # tests, type checks and linting
```

Some experiments compile C++17 programs with `g++`. New proofs of unsatisfiability, and the uniqueness of X10, need CaDiCaL and `lrat-check`; checking the stored proofs needs neither. The classification experiments read the package `matroid-database` (GPL-3.0-or-later), which is not included.

## Verification

```
make check        # standalone checkers, Python standard library only: about one minute
make test         # test suite: about one minute
make experiments  # all computations; about two hours
make paper        # manuscripts (needs LaTeX)
```

The checkers in `check/` share no code with the package. Each states in its header what it verifies.

## Documentation

- `docs/theory.md`: definitions, statements and proofs
- `docs/tutorial.md`: a walk through M(K4), X10 and the K5 matroid
- `docs/certificates.md`: file formats and what acceptance of a certificate proves
- `docs/results.md`: claims, evidence, commands and open cases
- `docs/sources.md`: literature and how it is used

## Limits

Block minors are handled up to ten elements in practice, because pairings and local words are enumerated. The answer `undecided` is returned when neither a certificate nor an obstruction exists; it is never replaced by a guess. The colouring algorithm needs a certificate for every block minor it meets.

## Licence

Code: MIT. Documentation, data and manuscripts: CC BY 4.0.
