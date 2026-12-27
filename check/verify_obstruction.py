"""Checker for typed graphs without a proper 2-colouring.  Standard library only.

A certificate lists a matroid (bases) and the edges [left, right, type] of a bipartite multigraph.  Checked:
  1. basis exchange;
  2. left and right names are disjoint and every star is a union of two sets of distinct, independent types;
  3. no assignment of two colours makes all colour classes at all vertices independent, by exhaustive search over the
     local 2-colourings of the stars.
Together these show that the matroid does not have the Koenig property.

usage: python verify_obstruction.py FILE [FILE ...]
"""

import json
import sys
from itertools import combinations, product


def main(path):
    with open(path, encoding="utf-8") as handle:
        data = json.load(handle)
    bases = {frozenset(b) for b in data["bases"]}
    r = len(next(iter(bases)))
    assert all(len(b) == r for b in bases)
    assert all(any((a - {x}) | {y} in bases for y in b - a) for a in bases for b in bases for x in a - b), (
        "not a matroid"
    )
    independent = {frozenset(s) for b in bases for k in range(r + 1) for s in combinations(sorted(b), k)}
    edges = [tuple(e) for e in data["left_right_type_edges"]]
    left, right = {e[0] for e in edges}, {e[1] for e in edges}
    assert not left & right, "a vertex is on both sides"
    stars = {v: [i for i, e in enumerate(edges) if v in e[:2]] for v in left | right}

    def good(ids):
        types = [edges[i][2] for i in ids]
        return len(set(types)) == len(types) and frozenset(types) in independent

    local = {}
    for v, ids in stars.items():
        local[v] = []
        for colours in product((0, 1), repeat=len(ids)):
            if all(good([i for i, c in zip(ids, colours) if c == side]) for side in (0, 1)):
                local[v].append(dict(zip(ids, colours)))
        assert local[v], ("a star is not a union of two independent sets", v)

    def extend(order, colour):
        if not order:
            return True
        return any(
            all(colour.get(i, c) == c for i, c in choice.items()) and extend(order[1:], {**colour, **choice})
            for choice in local[order[0]]
        )

    # vertices next to coloured ones first: a breadth-first order from the largest star
    start = max(stars, key=lambda v: len(stars[v]))
    order, seen = [start], {start}
    for v in order:
        for i in stars[v]:
            for w in edges[i][:2]:
                if w not in seen:
                    seen.add(w)
                    order.append(w)
    assert len(order) == len(stars), "the graph is not connected"
    order.sort(key=lambda v: (v != start, len(stars[v]) == 1))
    assert not extend(order, {}), "a proper 2-colouring exists"
    print(
        f"{data['matroid']}: {len(stars)} vertices, {len(edges)} edges, every star 2-coverable, no proper 2-colouring.",
        "CERTIFICATE VERIFIED",
    )


if __name__ == "__main__":
    for name in sys.argv[1:]:
        main(name)
