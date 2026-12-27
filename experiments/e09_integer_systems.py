"""E09.  Down-closed integer systems without the Koenig property.

For every finite down-closed set D of vectors in the stated range that contains the unit vectors and is not the set of integer
points of a polymatroid, look for points P, Q with unique decompositions of 2P and P + Q and a forbidden step Q - P, build the
graph of Theorem 15, check that every star is a sum of two members of D, and confirm by SAT that there is no proper 2-colouring.

A second test concerns gaps in the middle of an edge of the convex hull, which do not occur in that range: the sets of all (x, y)
with x + y <= k from which some points with x + y = k were removed, but not (0, k), (1, k-1) and (k, 0), for 6 <= k <= 10 and two
colours, and for 6 <= k <= 8 and three colours.
"""

from __future__ import annotations

import argparse
from collections import Counter
from itertools import permutations, product

from common import save

from trailcore.systems import Vector, colouring, covered, is_polymatroid, path_graph, transducer_graph, transducer_pair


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


def gaps(k: int, n: int) -> Counter[str]:
    """The sets with gaps on the line x + y = k; the proof uses a rigid pair or a path, depending on the first gap."""
    tally: Counter[str] = Counter()
    below = {(x, y) for x in range(k) for y in range(k - x)}
    for choice in product((False, True), repeat=k - 2):
        on_line = [0, 1, *(x for x, c in zip(range(2, k), choice, strict=True) if c), k]
        if len(on_line) == k + 1:
            continue
        d = frozenset(below | {(x, k - x) for x in on_line})
        a = next(x for x in on_line if x + 1 not in on_line)
        b = next(x for x in on_line if x > a)
        kind = "rigid pair" if b > n * a else "path"
        graph = transducer_graph((0, k), (b, k - b), d, n) if b > n * a else path_graph((0, k), 0, 1, a, d, n)
        assert covered(graph, d, n) and colouring(graph, d, n) is None
        tally[kind] += 1
    return tally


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
    for n, largest in ((2, 10), (3, 8)):
        for k in range(6, largest + 1):
            tally = gaps(k, n)
            record[f"gaps on the line x + y = {k}, {n} colours"] = dict(tally)
            print("gaps on the line x + y =", k, "colours", n, dict(tally), flush=True)
    save("integer_systems", record)


if __name__ == "__main__":
    main()
