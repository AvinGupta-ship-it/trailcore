# Formal proofs

Lean 4 development for the results of `../docs/theory.md`. `../docs/formalisation.md` lists the correspondence between statements and formal names, what is trusted, and what is not formalised.

```
lake exe cache get
lake build
```

| Files | Content |
|---|---|
| `Typed`, `Konig`, `Slots` | typed graphs, properties K_n, the constraint given by a matroid, construction of graphs from stars |
| `Rerouting`, `Core`, `Product`, `Map` | rerouting systems, trail cores, several nodes |
| `Criteria`, `Necessity`, `Closure`, `Obstruction` | sufficient conditions, the property forces a matroid, minors and duality, obstructions |
| `Separated`, `Hitting`, `Minors`, `Infinite` | sparse paving matroids, infinitely many excluded minors |
| `Clause`, `Systems`, `Realise`, `Dichotomy`, `TwoColour` | the two-colour problem of a fixed matroid |
| `Transducer`, `Broadcast`, `Path`, `Edges`, `Gaps`, `Improve`, `Consecutive`, `Polymatroid` | integer systems and their convex hulls |
| `TwoTypes`, `Weights`, `Lift`, `Reductions`, `Hole` | two types, weights, polymatroids and matroids, reductions, a system with a hole |
| `Sat`, `Masks`, `Blocks`, `Rules` | checker for refutations and the descriptions of clauses |
| `SmallRank`, `ListBlock`, `Proper`, `Excluded`, `Reroute`, `Tests`, `XTen`, `Orderable`, `Examples` | classification in small rank and named matroids |
| `Cores`, `CoresSix`, `SelfDual` | trail cores and identically self-dual matroids of small rank |
| `BOneToFour`, `BFiveToNine`, `BTen`, `BEleven`, `BTwelve`, `NoRerouting`, `NoReroutingB` | the matroids B1 to B12 |
| `FailRules`, `FailureOne`, `FailureTwo`, `Failures` | universally invalid pairings in rank five |
| `RankFive` | matroids of rank at most five |
| `Configurations` | reducible configurations |
| `Audit` | check of the axioms used by the main statements |

`scripts/refutations.py` writes the refutations in `Trailcore/data` with the SAT solver CaDiCaL, and `scripts/rerouting.py` writes `NoReroutingB.lean`. Neither is needed for the build.
