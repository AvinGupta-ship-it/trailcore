"""E06.  Rank-5 blocks on ten elements without M(K4) and J minors that have a universally invalid pairing.

Up to isomorphism the pairing is {0,1}, {2,3}, {4,5}, {6,7}, {8,9}.  A matroid is encoded by one variable for each 5-subset with
basis exchange; for each of the 16 complementary pairs of transversals at least one is not a basis; some 5-subset and its
complement are bases; and no minor (two elements contracted and two deleted, or one contracted and one deleted) equals a
labelled copy of M(K4) or J.  The classes F1-F4 and all solutions found are excluded together with their images under the 3840
symmetries of the pairing.  If the formula becomes unsatisfiable, the list of isomorphism classes is complete.

Such a matroid that is connected is an excluded minor for the Koenig property: it fails by Theorem 5, and its proper block
minors have rank at most four and no minor M(K4) or J, so they are reducible by Theorem 6.
"""

from __future__ import annotations

import argparse
import time
from itertools import combinations, permutations, product

from common import save
from pysat.solvers import Solver

from trailcore import Matroid, named
from trailcore.bits import Pairing, mask, members, pairings, transversals
from trailcore.blocks import cube_pairing, empty_pairing, is_base_orderable, valid_splits

N, R, FULL = 10, 5, 1023
SETS = [mask(c) for c in combinations(range(N), R)]
VAR = {x: i + 1 for i, x in enumerate(SETS)}


def labelled_copies(matroid: Matroid) -> set[frozenset[int]]:
    n = matroid.ground
    out = set()
    for p in permutations(range(n)):
        out.add(frozenset(sum(1 << p[e] for e in members(b)) for b in matroid.bases))
    return out


def minor_clauses(matroid: Matroid) -> list[list[int]]:
    """No minor obtained by contracting two elements (rank 3) or one element (rank 4) equals the given matroid."""
    n, r = matroid.ground, matroid.rank
    copies = [c for c in labelled_copies(matroid)]
    out = []
    subsets = [mask(c) for c in combinations(range(n), r)]
    for z in combinations(range(N), R - r):
        rest = [e for e in range(N) if e not in z]
        for ground in combinations(rest, n):
            place = {x: VAR[mask(z) | sum(1 << ground[i] for i in members(x))] for x in subsets}
            out += [[-place[x] if x in copy else place[x] for x in subsets] for copy in copies]
    return out


def base_formula() -> list[list[int]]:
    clauses = []
    for a in SETS:
        for b in SETS:
            if (a & ~b).bit_count() > 1:
                for p in members(a & ~b):
                    clauses.append([-VAR[a], -VAR[b], *(VAR[a ^ 1 << p ^ 1 << q] for q in members(b & ~a))])
    return clauses


def symmetries() -> list[tuple[int, ...]]:
    out = []
    for order in permutations(range(5)):
        for flips in product((0, 1), repeat=5):
            p = [0] * 10
            for i in range(5):
                for s in (0, 1):
                    p[2 * i + s] = 2 * order[i] + (s ^ flips[i])
            out.append(tuple(p))
    return out


def invalid_pairings(m: Matroid) -> list[Pairing]:
    splits = valid_splits(m)
    return [p for p in pairings(N) if not any(t in splits for t in transversals(p))]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=float, default=600)
    parser.add_argument("--solver", default="cadical153", help="solver name known to python-sat")
    args = parser.parse_args()
    start = time.time()
    clauses = base_formula()
    for choice in product((0, 1), repeat=4):
        x = 1 | sum(1 << (2 * i + 2 + s) for i, s in enumerate(choice))
        clauses.append([-VAR[x], -VAR[FULL ^ x]])
    top = len(SETS)
    some = []
    for x in SETS:
        if x & 1:
            top += 1
            some.append(top)
            clauses += [[-top, VAR[x]], [-top, VAR[FULL ^ x]]]
    clauses.append(some)
    for name in ("M(K4)", "J"):
        clauses += minor_clauses(named(name))
    print("clauses", len(clauses), f"{time.time() - start:.0f} s", flush=True)
    group = symmetries()
    found: dict[bytes, Matroid] = {}
    solutions, complete = 0, False

    def exclude(solver: Solver, m: Matroid) -> None:
        images = set()
        for p in group:
            image = {sum(1 << p[e] for e in members(x)) for x in m.bases}
            images.add(tuple(-VAR[x] if x in image else VAR[x] for x in SETS))
        for clause in images:
            solver.add_clause(list(clause))

    with Solver(name=args.solver, bootstrap_with=clauses) as solver:
        for i in range(1, 5):  # the classes known before, for every invalid pairing moved to the standard position
            m = named(f"F{i}")
            found[m.canonical_form()] = m
            for pairing in invalid_pairings(m):
                exclude(solver, m.relabel([e for pair in pairing for e in pair]))
        print("known classes excluded", f"{time.time() - start:.0f} s", flush=True)
        while time.time() - start < args.seconds:
            if not solver.solve():
                complete = True
                break
            true = {v for v in solver.get_model() if v > 0}
            m = Matroid(N, [x for x in SETS if VAR[x] in true])
            solutions += 1
            splits = valid_splits(m)
            assert cube_pairing(splits, N) is None and empty_pairing(splits, N) is not None
            if m.is_connected():
                found.setdefault(m.canonical_form(), m)
            exclude(solver, m)
            if solutions % 10 == 1:
                print(solutions, "solutions,", len(found), "classes", f"{time.time() - start:.0f} s", flush=True)
    rows = []
    listed = {named(f"F{i}").canonical_form(): f"F{i}" for i in range(1, 5)}
    for form, m in sorted(found.items(), key=lambda kv: (len(kv[1].bases), kv[0])):
        rows.append(
            {
                "name": listed.get(form),
                "bases": len(m.bases),
                "valid_splits": len(valid_splits(m)) // 2,
                "base_orderable": is_base_orderable(m),
                "nonbases": [members(x) for x in SETS if x not in m.bases],
            }
        )
    print(
        "complete" if complete else "stopped",
        solutions,
        "solutions,",
        len(found),
        "connected classes; listed before:",
        sorted(r["name"] for r in rows if r["name"]),
        "base-orderable:",
        sum(r["base_orderable"] for r in rows),
    )
    save(
        f"rank5_failures_{args.solver}",
        {
            "solver": args.solver,
            "seconds": round(time.time() - start),
            "complete": complete,
            "solutions": solutions,
            "classes": rows,
            "scope": __doc__.split("\n\n")[1],
        },
    )


if __name__ == "__main__":
    main()
