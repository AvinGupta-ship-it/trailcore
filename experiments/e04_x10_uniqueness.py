"""E04.  Is X10 the only rank-5 sparse paving matroid on ten elements that has no M(K4) minor and is not strongly base reorderable?

Variables: the circuit-hyperplanes, 5-subsets that pairwise share at most three elements.  The matroid is a block (rank 5, ten
elements); if it is not strongly base reorderable but all its proper block minors are, every pairing of the ground set has a
transversal T such that T or its complement is a circuit-hyperplane.  A minor M(K4) arises from two contracted elements and four
circuit-hyperplanes containing them.  All 10!/48 = 75600 labelled copies of X10 are excluded, and {0,1,2,3,4} is assumed to be a
circuit-hyperplane.  Unsatisfiability proves uniqueness.
"""

from __future__ import annotations

import argparse
import time
from itertools import combinations, permutations

from common import save
from pysat.solvers import Solver

from trailcore import named
from trailcore.bits import mask, members, pairings, transversals

N = 10
SETS = [mask(c) for c in combinations(range(N), 5)]
VAR = {x: i + 1 for i, x in enumerate(SETS)}


def formula() -> list[list[int]]:
    clauses = [[-VAR[a], -VAR[b]] for a, b in combinations(SETS, 2) if (a & b).bit_count() == 4]
    clauses += [[VAR[t] for t in transversals(p)] for p in pairings(N)]
    for z in combinations(range(N), 2):
        rest = [e for e in range(N) if e not in z]
        for six in combinations(rest, 6):
            triples = [frozenset(t) for t in combinations(six, 3)]
            for four in combinations(triples, 4):
                if all(len(a & b) == 1 for a, b in combinations(four, 2)):
                    clauses.append([-VAR[mask(z) | mask(t)] for t in four])
    clauses.append([VAR[0b11111]])
    return clauses


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical153")
    args = parser.parse_args()
    start = time.time()
    clauses = formula()
    x10 = named("X10")
    hyper = [members(x) for x in SETS if x not in x10.bases]
    copies = {frozenset(sum(1 << p[e] for e in h) for h in hyper) for p in permutations(range(N))}
    assert len(copies) == 75600
    print("clauses", len(clauses), "copies of X10", len(copies), f"{time.time() - start:.0f} s", flush=True)
    with Solver(name=args.solver, bootstrap_with=clauses) as solver:
        assert solver.solve()  # X10 itself
        for copy in copies:
            solver.add_clause([-VAR[x] for x in copy])
        answer = solver.solve()
        found = [members(x) for x in SETS if VAR[x] in {v for v in solver.get_model() if v > 0}] if answer else None
    seconds = round(time.time() - start)
    print("another matroid exists:", answer, f"{seconds} s", flush=True)
    save(
        "x10_uniqueness",
        {"another_matroid_exists": answer, "circuit_hyperplanes": found, "seconds": seconds, "solver": args.solver},
    )


if __name__ == "__main__":
    main()
