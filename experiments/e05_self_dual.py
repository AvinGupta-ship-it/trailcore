"""E05.  Identically self-dual matroids of rank at most five without a universally valid pairing (Proposition 4.7).

The formula describes the families of rho-subsets of {0, ..., 2 rho - 1} that are closed under complement, satisfy the exchange
axiom, contain {0, ..., rho - 1} and contain no family of all transversals of a pairing.  Permutations that preserve the pair of
{0, ..., rho - 1} and its complement are used for symmetry breaking.  All solutions are enumerated and sorted into isomorphism
classes.

A second run, with the option --published, reads the tables of identically self-dual matroids of A. Geiger, S. Hashimoto,
B. Sturmfels and R. Vlad (https://github.com/sachihashimoto/self-dual), which contain the simple ones, and tests each of them.
Two parallel elements of an identically self-dual matroid form a component, so the others are direct sums of a simple one and
circuits with two elements, and they have a universally valid pairing if and only if the simple one has.
"""

from __future__ import annotations

import argparse
import ast
import json
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

from common import DATA, save
from pysat.solvers import Cadical153

from trailcore import Matroid, is_base_orderable, named
from trailcore.bits import mask, pairings, transversals
from trailcore.blocks import cube_pairing
from trailcore.named import SELF_DUAL

DEPTH = 5  # number of sets compared in the lexicographic conditions


def image(g: tuple[int, ...], x: int) -> int:
    return sum(1 << b for i, b in enumerate(g) if x >> i & 1)


def formula(rho: int) -> tuple[list[int], list[list[int]]]:
    """One member of each complementary pair, in the order of the variables 1, 2, ..., and the clauses."""
    n = 2 * rho
    full, first = (1 << n) - 1, (1 << rho) - 1
    half = [x for x in map(mask, combinations(range(n), rho)) if x & 1]
    half.sort(key=lambda x: (-(x & first).bit_count(), x))
    var = {y: i for i, x in enumerate(half, 1) for y in (x, full ^ x)}
    clauses = {(var[first],)}
    for a, b in permutations(var, 2):
        for i in range(n):
            if (a & ~b) >> i & 1:
                exchanged = {var[a ^ 1 << i ^ 1 << j] for j in range(n) if (b & ~a) >> j & 1}
                if not exchanged & {var[a], var[b]}:
                    clauses.add(tuple(sorted({-var[a], -var[b]} | exchanged)))
    for p in pairings(n):
        clauses.add(tuple(sorted({-var[x] for x in transversals(p)})))
    sides = list(permutations(range(rho)))
    for a, b in product(sides, sides):
        for g in ((*a, *(v + rho for v in b)), (*(v + rho for v in a), *b)):
            moved = [(var[x], y) for x in half if (y := var[image(g, x)]) != var[x]][:DEPTH]
            for k, (x, y) in enumerate(moved):
                for values in product((0, 1), repeat=k):
                    value: dict[int, int] = {}
                    if any(value.setdefault(z, v) != v for pair, v in zip(moved, values, strict=False) for z in pair):
                        continue
                    if value.setdefault(x, 0) == 0 and value.setdefault(y, 1) == 1:
                        clauses.add(tuple(sorted(-z if v else z for z, v in value.items())))
    return half, [list(c) for c in sorted(clauses, key=lambda c: (len(c), c))]


def enumerate_rank(rho: int) -> Counter[str]:
    known = {named(name).canonical_form(): name for name in SELF_DUAL}
    full = (1 << 2 * rho) - 1
    half, clauses = formula(rho)
    found: Counter[str] = Counter()
    with Cadical153(bootstrap_with=clauses) as solver:
        while solver.solve():
            true = {v for v in solver.get_model() if 0 < v <= len(half)}
            chosen = [x for i, x in enumerate(half, 1) if i in true]
            m = Matroid(2 * rho, [*chosen, *(full ^ x for x in chosen)])
            assert cube_pairing(m.bases, 2 * rho) is None and not is_base_orderable(m)
            found[known.get(m.canonical_form(), "new")] += 1
            solver.add_clause([-i if i in true else i for i in range(1, len(half) + 1)])
    return found


def published(directory: Path) -> dict[str, object]:
    """Test of the published tables; the uniform matroid of rank four is not contained in its table."""
    record: dict[str, object] = {"source": "https://github.com/sachihashimoto/self-dual"}
    known = {named(name).canonical_form(): name for name in SELF_DUAL}
    for rho, name, listed in ((4, "rk4matroidsnonbases", "nonbases"), (5, "rk5matroids", "bases")):
        full = (1 << 2 * rho) - 1
        tested, exceptions = 0, []
        for line in (directory / name).read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            family = {mask(e - 1 for e in s) for s in ast.literal_eval(line)}
            if listed == "nonbases":
                family = {x for x in map(mask, combinations(range(2 * rho), rho)) if x not in family and full ^ x not in family}
            assert all(full ^ x in family for x in family)
            m = Matroid(2 * rho, family)
            tested += 1
            if cube_pairing(m.bases, 2 * rho) is None:
                exceptions.append(known[m.canonical_form()])
        record[f"rank {rho}"] = {"tested": tested, "without_universally_valid_pairing": sorted(exceptions)}
    return record


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--published", type=Path, help="directory with the tables of Geiger, Hashimoto, Sturmfels and Vlad")
    args = parser.parse_args()
    ranks = {}
    for rho in range(1, 6):
        found = enumerate_rank(rho)
        print(f"rank {rho}:", dict(sorted(found.items())), flush=True)
        ranks[f"rank {rho}"] = {"classes": sorted(found), "solutions": sum(found.values())}
    assert [ranks[f"rank {rho}"]["classes"] for rho in range(1, 6)] == [[], [], [], ["AG(3,2)"], sorted(SELF_DUAL[1:])]
    record = {"complete": True, "ranks": ranks}
    if args.published:
        record["published"] = published(args.published)
        print(record["published"])
    elif (old := DATA / "self_dual.json").exists():
        record["published"] = json.loads(old.read_text(encoding="utf-8")).get("published")
    save("self_dual", record)


if __name__ == "__main__":
    main()
