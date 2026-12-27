"""E10.  Rank-5 blocks whose valid splits contain no self-dual matroid: the complete list (Computation 12.1).

usage: python e10_critical_blocks.py CADICAL [LRAT_CHECK] [--jobs N]

Let N be a matroid of rank 5 on E = {0, ..., 9} with a valid split, without minors M(K4) and J, without universally invalid
pairing (the matroids that have one are F1-F4, see E06), and without identically self-dual matroid all of whose bases are bases
of N.  By Proposition 4.7 the last condition says that N has no universally valid pairing and that its bases contain no copy of
the bases of AG(3,2)+U(1,2), D168 and D182.  All these conditions are invariant under duality.

For a valid split X with complement Y let G(X) be the bipartite graph of all pairs p in X, q in Y for which X - p + q is a basis.
Let k(N) be the least value of max(|G(X)|, |G(Y)|) over all valid splits, and choose the names such that it is attained for
X = {0,...,4}, Y = {5,...,9} and |G(X)| = k(N) >= |G(Y)|.  The graph G(X) is determined up to permutations of X and of Y, and up
to transposition, because the dual matroid with X and Y exchanged has the transposed graph.

Cases:  k(N) <= 16 in one formula; for k = 17, ..., 25 one formula for every bipartite graph with k edges, with the condition
that max(|G(X')|, |G(Y')|) >= k for every valid split X'.  Every graph G(X) of a valid split has a perfect matching.  The formulas
use the lexicographic conditions for the permutations that preserve the case.  Solutions are collected up to isomorphism, and
all labelled copies that belong to the case are excluded, until the formula is unsatisfiable.  With a second argument the last
proof of unsatisfiability of every case is verified by the external program lrat-check.
"""

from __future__ import annotations

import argparse
import subprocess
import time
from collections import Counter
from collections.abc import Iterable, Iterator
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np
from common import WORK, automorphisms, save

from trailcore import Matroid, invalid_pairing, is_base_orderable, named, reducing_pairing, valid_splits
from trailcore.bits import mask, members, pairings, transversals
from trailcore.blocks import relation_form
from trailcore.cores import self_dual_below
from trailcore.named import CRITICAL, SELF_DUAL

FULL = 1023
SETS = [mask(c) for c in combinations(range(10), 5)]
INDEX = {x: i for i, x in enumerate(SETS)}
X0, Y0 = SETS[0], FULL ^ SETS[0]
SMALL = 16
Clause = list[int]
Rows = tuple[int, ...]


def var(x: int) -> int:
    """The variable "x is a basis"."""
    return INDEX[x] + 1


def exchanges(x: int) -> list[int]:
    """The sets x - p + q; for x = X0 and x = Y0 the element of X0 comes first in the order."""
    pairs = product(members(x & X0) + members(x & Y0), members(~x & X0 & FULL) + members(~x & Y0))
    out = [(p, q) for p, q in pairs]
    if x == Y0:
        out.sort(key=lambda pair: (pair[1], pair[0]))
    return [x ^ 1 << p ^ 1 << q for p, q in out]


NEAR, OPPOSITE = exchanges(X0), exchanges(Y0)


# the group of all permutations that preserve X0, as an action on the 252 sets ------------------------------------------------


@cache
def group() -> tuple[np.ndarray, np.ndarray]:
    """Images of the sets, and inverse images, under the 14400 permutations."""
    sides = list(permutations(range(5)))
    elements = [(*a, *(5 + v for v in b)) for a in sides for b in sides]
    image = np.array([[INDEX[mask(g[e] for e in members(x))] for x in SETS] for g in elements], dtype=np.int16)
    inverse = np.empty_like(image)
    inverse[np.arange(len(elements))[:, None], image] = np.arange(252, dtype=np.int16)
    return image, inverse


def lexicographic(actions: Iterable[np.ndarray], order: list[int], depth: int = 6) -> list[Clause]:
    """At the first set, in the given order, at which the family differs from its image under g it contains the set.  Only the
    first sets that are moved by g are compared.  A family that is largest in its orbit for the order satisfies the clauses."""
    found: set[tuple[int, ...]] = set()
    done = set()
    for action in actions:
        moved = tuple((i + 1, int(action[i]) + 1) for i in order if action[i] != i)[:depth]
        if moved in done:
            continue
        done.add(moved)
        for k, (x, y) in enumerate(moved):
            for values in product((False, True), repeat=k):
                value: dict[int, bool] = {}
                if any(value.setdefault(z, v) != v for pair, v in zip(moved, values, strict=False) for z in pair):
                    continue
                if not value.setdefault(x, False) and value.setdefault(y, True):
                    found.add(tuple(sorted(-z if v else z for z, v in value.items())))
    short = [set(c) for c in found if len(c) <= 3]
    return [list(c) for c in sorted(found) if len(c) <= 3 or not any(s <= set(c) for s in short)]


# formulas ------------------------------------------------------------------------------------------------------------------


def copies(bases: Iterable[int]) -> set[frozenset[int]]:
    """All images of a family of subsets of {0, ..., 9} under permutations."""
    generators = [(1, 0, *range(2, 10)), (*range(1, 10), 0)]
    start = frozenset(bases)
    seen, todo = {start}, [start]
    while todo:
        family = todo.pop()
        for g in generators:
            other = frozenset(mask(g[e] for e in members(x)) for x in family)
            if other not in seen:
                seen.add(other)
                todo.append(other)
    return seen


def minors(name: str) -> Iterator[Clause]:
    """No minor is isomorphic to the named matroid."""
    pattern = named(name)
    size, extra = pattern.ground, 5 - pattern.rank
    outside = [x for x in map(mask, combinations(range(size), pattern.rank)) if x not in pattern.bases]
    group_size = len(automorphisms(pattern.bases, size))
    places = {}
    for g in permutations(range(size)):
        places.setdefault(frozenset(mask(g[e] for e in members(x)) for x in outside), g)
    assert len(places) * group_size == len(list(permutations(range(size))))
    for contracted in combinations(range(10), extra):
        base = mask(contracted)
        for ground in combinations([e for e in range(10) if e not in contracted], size):
            for g in places.values():
                place = [ground[v] for v in g]
                yield [
                    *(var(base | mask(place[e] for e in members(x))) for x in outside),
                    *(-var(base | mask(place[e] for e in members(x))) for x in pattern.bases),
                ]


class Counter25:
    """New variables with the property that they are false if fewer than k of 25 variables are true."""

    def __init__(self, top: int) -> None:
        self.top, self.clauses = top, []

    def new(self) -> int:
        self.top += 1
        return self.top

    def at_most_false(self, variables: list[int], bound: int, guard: int | None = None) -> None:
        """At most `bound` of the variables are false (if the guard is true)."""
        extra = [] if guard is None else [-guard]
        self.at_most([-v for v in variables], bound, extra)

    def at_most(self, literals: list[int], bound: int, extra: Clause) -> None:
        if bound >= len(literals):
            return
        if bound == 0:
            self.clauses += [[-v, *extra] for v in literals]
            return
        previous: list[int] = []
        for v in literals:
            current = [self.new() for _ in range(bound)]
            self.clauses.append([-v, current[0], *extra])
            for j in range(bound):
                if previous:
                    self.clauses.append([-previous[j], current[j], *extra])
                    if j + 1 < bound:
                        self.clauses.append([-v, -previous[j], current[j + 1], *extra])
            if previous:
                self.clauses.append([-v, -previous[bound - 1], *extra])
            previous = current


@cache
def common_part() -> tuple[int, str, int]:
    """Number of variables and clauses, and the text, of the conditions that do not depend on the case."""
    clauses: list[Clause] = []
    for a in SETS:
        for b in SETS:
            if (a & ~b).bit_count() > 1:
                for p in members(a & ~b):
                    exchanged = [var(a ^ 1 << p ^ 1 << q) for q in members(b & ~a)]
                    if var(b) not in exchanged:
                        clauses.append([-var(a), -var(b), *exchanged])
    split = {x: 253 + i for i, x in enumerate(x for x in SETS if x & 1)}
    split |= {FULL ^ x: v for x, v in split.items()}
    for x in SETS:
        clauses.append([-split[x], var(x)])
        if x & 1:
            clauses.append([split[x], -var(x), -var(FULL ^ x)])
    for p in pairings(10):
        crossing = list(transversals(p))
        clauses.append([-var(x) for x in crossing])
        clauses.append(sorted({split[x] for x in crossing}))
    for name in ("M(K4)", "J"):
        clauses += minors(name)
    for name in SELF_DUAL[1:]:
        clauses += [[-var(x) for x in family] for family in copies(named(name).bases)]
    clauses += [[var(X0)], [var(Y0)]]
    return 252 + 126, text(clauses), len(clauses)


def text(clauses: Iterable[Clause]) -> str:
    return "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)


@cache
def all_large(k: int) -> tuple[int, str, int]:
    """The common part with the condition max(|G(X)|, |G(Y)|) >= k for all valid splits."""
    top, start, number = common_part()
    counter = Counter25(top)
    split = {x: 253 + i for i, x in enumerate(x for x in SETS if x & 1)}
    large = {}
    for x in SETS:
        large[x] = counter.new()
        counter.at_most_false([var(y) for y in exchanges(x)], 25 - k, large[x])
    counter.clauses += [[-v, large[x], large[FULL ^ x]] for x, v in split.items()]
    return counter.top, start + text(counter.clauses), number + len(counter.clauses)


# exchange graphs ---------------------------------------------------------------------------------------------------------------


def transposed(rows: Rows) -> Rows:
    return tuple(sum((rows[i] >> j & 1) << i for i in range(5)) for j in range(5))


@cache
def column_permutations() -> list[list[int]]:
    return [[sum(1 << p[j] for j in range(5) if x >> j & 1) for x in range(32)] for p in permutations(range(5))]


def standard(rows: Rows) -> Rows:
    """The least matrix that arises by permutations of rows and columns."""
    return min(tuple(sorted(t[x] for x in rows)) for t in column_permutations())


def graphs() -> list[Rows]:
    """The 5x5 matrices with a transversal of ones, up to permutations of rows and columns and transposition."""
    out = set()
    for rows in combinations_with_replacement(range(32), 5):
        reached = {0}
        for x in rows:
            reached = {s | 1 << j for s in reached for j in range(5) if x >> j & 1 and not s >> j & 1}
        if reached and standard(rows) == rows:
            out.add(min(rows, standard(transposed(rows))))
    return sorted(out, key=lambda rows: (edges(rows), rows))


def edges(rows: Rows) -> int:
    return sum(x.bit_count() for x in rows)


def cells(rows: Rows) -> np.ndarray:
    return np.array([rows[p] >> q & 1 == 1 for p in range(5) for q in range(5)])


NEAR_INDEX = np.array([INDEX[x] for x in NEAR])
OPPOSITE_INDEX = np.array([INDEX[x] for x in OPPOSITE])


def placements(bases: frozenset[int]) -> dict[Rows, list[np.ndarray]]:
    """The copies of the matroid and of its dual for which X0 is a valid split with |G(X0)| = k(N) >= |G(Y0)| and G(X0) is one
    of the graphs in the list, one for every valid split."""
    _, inverse = group()
    out: dict[Rows, list[np.ndarray]] = {}
    for family in {bases, frozenset(FULL ^ x for x in bases)}:
        splits = [x for x in family if FULL ^ x in family]
        size = {x: sum(y in family for y in exchanges(x)) for x in splits}
        least = min(max(size[x], size[FULL ^ x]) for x in splits)
        for x in splits:
            if size[x] != least or size[FULL ^ x] > least:
                continue
            place = {e: i for i, e in enumerate((*members(x), *members(FULL ^ x)))}
            vector = np.zeros(252, dtype=bool)
            vector[[INDEX[mask(place[e] for e in members(y))] for y in family]] = True
            rows = tuple(sum(int(vector[NEAR_INDEX[5 * p + q]]) << q for q in range(5)) for p in range(5))
            form = standard(rows)
            if form <= standard(transposed(rows)):
                g = np.nonzero((vector[inverse[:, NEAR_INDEX]] == cells(form)).all(axis=1))[0][0]
                out.setdefault(form, []).append(vector[inverse[g]])
    return out


# solving -------------------------------------------------------------------------------------------------------------------


def solve(
    name: str, parts: tuple[int, str, int], clauses: list[Clause], tools: tuple[str, str | None]
) -> tuple[set[int] | None, int]:
    """The bases of a solution, or None; in the latter case also the size of the verified proof."""
    top, start, number = parts
    solver, checker = tools
    formula, proof = WORK / f"{name}.cnf", WORK / f"{name}.lrat"
    with formula.open("w", encoding="ascii") as out:
        out.write(f"p cnf {max(top, max(abs(v) for c in clauses for v in c))} {number + len(clauses)}\n{start}{text(clauses)}")
    options = ["--lrat", "--no-binary", str(formula), str(proof)] if checker else [str(formula)]
    result = subprocess.run([solver, "-q", *options], capture_output=True, text=True, check=False)
    size = 0
    if result.returncode == 20 and checker:
        size = proof.stat().st_size
        report = subprocess.run([checker, formula, proof], capture_output=True, text=True, check=False).stdout
        assert "VERIFIED" in report and "FAILED" not in report
    formula.unlink()
    proof.unlink(missing_ok=True)
    if result.returncode == 20:
        return None, size
    assert result.returncode == 10, result
    true = {int(v) for line in result.stdout.splitlines() if line.startswith("v") for v in line.split()[1:]}
    return {x for x in SETS if var(x) in true}, 0


def small_case(tools: tuple[str, str | None]) -> tuple[int, int]:
    """No matroid has a valid split with |G(X)| <= 16 and |G(Y)| <= 16."""
    top, start, number = common_part()
    counter = Counter25(top)
    for near in (NEAR, OPPOSITE):
        counter.at_most([var(x) for x in near], SMALL, [])
    image, _ = group()
    exchange = np.array([INDEX[mask((e + 5) % 10 for e in members(x))] for x in SETS])
    order = [*NEAR_INDEX, *OPPOSITE_INDEX]
    order += [i for i in range(252) if i not in set(order)]
    clauses = lexicographic([*image, *(exchange[g] for g in image)], [int(i) for i in order])
    solution, size = solve("small", (counter.top, start, number), counter.clauses + clauses, tools)
    assert solution is None
    return len(clauses), size


def case(rows: Rows, tools: tuple[str, str | None]) -> tuple[Rows, list[frozenset[int]], float, int]:
    """All matroids for which G(X0) is the given graph with k edges, |G(Y0)| <= k, and max(|G(X)|, |G(Y)|) >= k for every valid
    split X with complement Y."""
    start_time = time.time()
    k = edges(rows)
    image, inverse = group()
    target = cells(rows)
    vector = np.zeros(252, dtype=bool)
    vector[NEAR_INDEX] = target
    symmetric = np.nonzero((vector[inverse[:, NEAR_INDEX]] == target).all(axis=1))[0]
    order = [int(i) for i in OPPOSITE_INDEX]
    lexicographically = lexicographic(image[symmetric], order)
    top, start, number = all_large(k)
    counter = Counter25(top)
    counter.at_most([var(x) for x in OPPOSITE], k, [])
    fixed = [[var(x) if t else -var(x)] for x, t in zip(NEAR, target, strict=True)] + counter.clauses + lexicographically
    positive = np.zeros((252, len(lexicographically)), dtype=np.int32)
    negative = np.zeros(len(lexicographically), dtype=np.int32)
    for j, c in enumerate(lexicographically):
        for v in c:
            positive[abs(v) - 1, j] = 1 if v > 0 else -1
            negative[j] += v < 0

    def exclude(bases: frozenset[int]) -> set[bytes]:
        out = set()
        for family in placements(bases).get(rows, []):
            images = family[inverse[symmetric]]
            fits = ((images.astype(np.int32) @ positive + negative) > 0).all(axis=1)
            out |= {x.tobytes() for x in images[fits]}
        return out

    found: dict[bytes, frozenset[int]] = {}
    excluded: set[bytes] = set()
    for name in CRITICAL:
        excluded |= exclude(named(name).bases)
    while True:
        blocked = [[-i - 1 if b else i + 1 for i, b in enumerate(np.frombuffer(x, dtype=bool))] for x in sorted(excluded)]
        solution, size = solve("graph_" + "_".join(map(str, rows)), (counter.top, start, number), fixed + blocked, tools)
        if solution is None:
            return rows, list(found.values()), time.time() - start_time, size
        m = Matroid(10, solution)
        assert m.canonical_form() not in found
        found[m.canonical_form()] = m.bases
        new = exclude(m.bases)
        assert new, "the solution is excluded by its own clauses"
        excluded |= new


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("cadical")
    parser.add_argument("lrat_check", nargs="?")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    tools = (args.cadical, args.lrat_check)
    WORK.mkdir(exist_ok=True)
    clauses, proofs = small_case(tools)
    print("k <= 16: none;", clauses, "lexicographic clauses, proof of", proofs, "bytes", flush=True)
    cases = [rows for rows in graphs() if edges(rows) > SMALL]
    classes = {named(name).canonical_form(): named(name) for name in CRITICAL}
    number = Counter(edges(rows) for rows in cases)
    with ProcessPoolExecutor(args.jobs) as pool:
        for rows, found, seconds, size in pool.map(case, cases, [tools] * len(cases)):
            proofs += size
            for bases in found:
                for m in (Matroid(10, bases), Matroid(10, bases).dual()):
                    classes.setdefault(m.canonical_form(), m)
            if found or seconds > 60:
                print(edges(rows), "edges", rows, len(found), "solutions", round(seconds), "s; classes", len(classes), flush=True)
    for m in list(classes.values()):
        classes.setdefault(m.dual().canonical_form(), m.dual())
    relations = {relation_form(valid_splits(named(name)), 10): name for name in CRITICAL}
    rows_out = []
    for m in classes.values():
        assert reducing_pairing(m) is None and invalid_pairing(m) is None and self_dual_below(m) is None
        rows_out.append(
            {
                "relation": relations[relation_form(valid_splits(m), 10)],
                "number_of_bases": len(m.bases),
                "base_orderable": is_base_orderable(m),
                "nonbases": [list(members(x)) for x in SETS if x not in m.bases],
            }
        )
    rows_out.sort(key=lambda r: (int(str(r["relation"])[1:]), r["number_of_bases"], r["nonbases"]))
    tally = Counter(str(r["relation"]) for r in rows_out)
    print(len(rows_out), "matroids besides F1 to F4:", dict(tally))
    record: dict[str, object] = {
        "complete": True,
        "cases": {"k <= 16": 1, **{f"k = {k}": n for k, n in sorted(number.items())}},
        "matroids": rows_out,
        "number_by_relation": dict(tally),
    }
    if args.lrat_check:
        record["proofs"] = {"bytes": proofs, "verified_by": "lrat-check"}
    save("critical_blocks", record)


if __name__ == "__main__":
    main()
