"""E09.  Down-closed integer systems without the Koenig property.

For every finite down-closed set D of vectors in the stated range that contains the unit vectors and is not the set of integer
points of a polymatroid, look for points P, Q with unique decompositions of 2P and P + Q and a forbidden step Q - P, build the
graph of Theorem 15, check that every star is a sum of two members of D, and confirm by SAT that there is no proper 2-colouring.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations, product

from common import save

from trailcore.systems import Vector, colouring, covered, is_polymatroid, transducer_graph, transducer_pair


def down_closed(types: int, bound: int) -> list[frozenset[Vector]]:
    """All down-closed sets with entries at most the bound that contain the unit vectors, up to permutation of types."""
    points = sorted(product(range(bound + 1), repeat=types), key=lambda x: (sum(x), x))
    seen: set[tuple[Vector, ...]] = set()
    out = []

    def rec(i: int, chosen: set[Vector]) -> None:
        if i == len(points):
            form = min(tuple(sorted(tuple(x[j] for j in p) for x in chosen)) for p in permutations(range(types)))
            if form not in seen:
                seen.add(form)
                out.append(frozenset(chosen))
            return
        x = points[i]
        below = [tuple(v - (j == k) for k, v in enumerate(x)) for j in range(types) if x[j]]
        allowed = all(y in chosen for y in below)
        if not (sum(x) <= 1):
            rec(i + 1, chosen)
        if allowed:
            chosen.add(x)
            rec(i + 1, chosen)
            chosen.remove(x)

    rec(0, set())
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=5, help="largest entry for two types")
    args = parser.parse_args()
    record = {}
    for types, bound in ((2, args.bound), (3, 2)):
        systems = down_closed(types, bound)
        tally: Counter[str] = Counter()
        unresolved = []
        for d in systems:
            if is_polymatroid(d):
                tally["polymatroid"] += 1
                continue
            pair = transducer_pair(d)
            if pair is None:
                unresolved.append(sorted(d))
                continue
            graph = transducer_graph(*pair, d)
            assert covered(graph, d, 2) and colouring(graph, d, 2) is None
            tally["refuted"] += 1
        record[f"{types} types, entries at most {bound}"] = {"systems": len(systems), **tally, "unresolved": unresolved}
        print(
            types,
            "types, entries at most",
            bound,
            "systems",
            len(systems),
            dict(tally),
            "unresolved",
            len(unresolved),
            flush=True,
        )
    save("integer_systems", record)


if __name__ == "__main__":
    main()
