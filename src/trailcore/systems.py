"""Integer systems: local constraints on the number of edges of each type in a colour class.

A system is a finite down-closed set D of vectors in N^T that contains the unit vectors.  In a colouring of a bipartite
multigraph with edge types in T, the type-count vector of every colour at every vertex must lie in D.  Set systems are the case
of 0/1 vectors; bin packing and multidimensional knapsacks are the sets {x : A x <= b}.

If the Koenig equality holds for some number n >= 2 of colours, all steps between consecutive points of D on edges of conv(D)
are unit vectors or differences of two unit vectors, so conv(D) is an integral polymatroid (Theorem 15 of the theory).  The
graphs behind the proof are built by :func:`transducer_graph`.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Collection, Hashable, Iterable
from fractions import Fraction
from functools import cache
from itertools import product

from pysat.solvers import Cadical153

Vector = tuple[int, ...]
System = frozenset[Vector]
TypedEdge = tuple[Hashable, Hashable, int]


def _plus(x: Vector, t: int, by: int = 1) -> Vector:
    return (*x[:t], x[t] + by, *x[t + 1 :])


def system(vectors: Iterable[Vector]) -> System:
    """Down-closure of a collection of vectors, with the unit vectors required to be members."""
    top = [tuple(v) for v in vectors]
    out = {x for v in top for x in product(*(range(k + 1) for k in v))}
    width = len(top[0])
    zero = (0,) * width
    if any(_plus(zero, t) not in out for t in range(width)):
        raise ValueError("every unit vector must be a member")
    return frozenset(out)


def knapsack(rows: Iterable[tuple[Collection[Fraction | int], Fraction | int]], types: int) -> System:
    """Integer points x >= 0 with a.x <= b for every row (a, b); a >= 0 and every type must be bounded by some row."""
    table = [(tuple(Fraction(v) for v in a), Fraction(b)) for a, b in rows]
    bound = []
    for t in range(types):
        limits = [int(b // a[t]) for a, b in table if a[t] > 0]
        if not limits or min(limits) < 1:
            raise ValueError(f"type {t} is unbounded or does not fit")
        bound.append(min(limits))
    return frozenset(
        x
        for x in product(*(range(k + 1) for k in bound))
        if all(sum(p * q for p, q in zip(a, x, strict=True)) <= b for a, b in table)
    )


def is_polymatroid(d: System) -> bool:
    """True if d is the set of integer points of an integral polymatroid (exchange property)."""
    return all(any(x[t] < y[t] and _plus(x, t) in d for t in range(len(x))) for x in d for y in d if sum(x) < sum(y))


def fits(star: Vector, d: System, n: int) -> bool:
    """True if the vector is a sum of n members of d."""

    @cache
    def solve(rest: Vector, k: int) -> bool:
        if rest in d:
            return True
        if k == 1:
            return False
        return any(
            any(x)
            and all(a <= b for a, b in zip(x, rest, strict=True))
            and solve(tuple(b - a for a, b in zip(x, rest, strict=True)), k - 1)
            for x in d
        )

    return solve(star, n)


def stars(edges: Iterable[TypedEdge], types: int) -> dict[tuple[int, Hashable], Vector]:
    """Type-count vector of every vertex; keys are (side, name)."""
    count: dict[tuple[int, Hashable], Counter[int]] = {}
    for u, v, t in edges:
        count.setdefault((0, u), Counter())[t] += 1
        count.setdefault((1, v), Counter())[t] += 1
    return {k: tuple(c[t] for t in range(types)) for k, c in count.items()}


def covered(edges: Iterable[TypedEdge], d: System, n: int) -> bool:
    """True if every star is a sum of n members of d."""
    return all(fits(s, d, n) for s in set(stars(edges, len(next(iter(d)))).values()))


def colouring(edges: Collection[TypedEdge], d: System, n: int) -> list[int] | None:
    """Proper colouring with n colours by a SAT solver, or None if there is none."""
    items = list(edges)
    width = len(next(iter(d)))
    beyond = {_plus(x, t) for x in d for t in range(width)} - d
    minimal = [x for x in beyond if all(x[t] == 0 or _plus(x, t, -1) in d for t in range(width))]
    top = len(items) * n
    clauses: list[list[int]] = []

    def var(i: int, c: int) -> int:
        return i * n + c + 1

    for i in range(len(items)):
        clauses.append([var(i, c) for c in range(n)])
        clauses += [[-var(i, c), -var(i, b)] for c in range(n) for b in range(c)]
    at: dict[tuple[int, Hashable], dict[int, list[int]]] = {}
    for i, (u, v, t) in enumerate(items):
        at.setdefault((0, u), {}).setdefault(t, []).append(i)
        at.setdefault((1, v), {}).setdefault(t, []).append(i)
    limit = [max(x[t] for x in d) + 1 for t in range(width)]
    for groups in at.values():
        for c in range(n):
            reached: dict[int, list[int]] = {}
            for t, group in groups.items():
                # row[k] is implied by "at least k edges of the group have colour c"
                row = [0]
                for i in group:
                    new = [0]
                    for k in range(1, min(len(row), limit[t]) + 1):
                        top += 1
                        new.append(top)
                        if k < len(row):
                            clauses.append([-row[k], top])
                        clauses.append([-var(i, c), top] if k == 1 else [-var(i, c), -row[k - 1], top])
                    row = new
                reached[t] = row
            for x in minimal:
                clause = []
                for t in range(width):
                    if x[t]:
                        row = reached.get(t, [0])
                        if x[t] >= len(row):
                            break
                        clause.append(-row[x[t]])
                else:
                    clauses.append(clause)
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {v for v in solver.get_model() if v > 0}
    return [next(c for c in range(n) if var(i, c) in true) for i in range(len(items))]


def is_proper(edges: Collection[TypedEdge], colours: Collection[int], d: System) -> bool:
    """True if the type-count vector of every colour at every vertex lies in d."""
    width = len(next(iter(d)))
    for c in set(colours):
        part = [e for e, k in zip(edges, colours, strict=True) if k == c]
        if any(s not in d for s in stars(part, width).values()):
            return False
    return True


def _decompositions(star: Vector, d: System) -> int:
    pairs = set()
    for x in d:
        y = tuple(b - a for a, b in zip(x, star, strict=True))
        if y in d:
            pairs.add(frozenset((x, y)))
    return len(pairs)


def transducer_pair(d: System) -> tuple[Vector, Vector] | None:
    """Points P, Q such that 2P and P + Q have a unique decomposition into two members and Q - P is not a good step.

    Good steps are unit vectors, their negatives and differences of two unit vectors.  A set d that contains all
    integer points of its convex hull has no such pair if and only if it is a polymatroid.
    """
    order = sorted(d)
    simple = [x for x in order if _decompositions(tuple(2 * v for v in x), d) == 1]
    for p in simple:
        for q in order:
            step = [b - a for a, b in zip(p, q, strict=True)]
            if sum(map(abs, step)) < 3 or min(step) >= 0 or max(step) <= 0:
                continue
            if _decompositions(tuple(a + b for a, b in zip(p, q, strict=True)), d) == 1:
                return p, q
    return None


def transducer_graph(p: Vector, q: Vector, d: System, n: int = 2) -> list[TypedEdge]:
    """Graph of Theorem 15.

    If n p and (n-1) p + q have only the decompositions {p, ..., p} and {p, ..., p, q} into n members, every star is a
    sum of n members and there is no proper n-colouring.
    """
    types = range(len(p))
    plus = [max(0, b - a) for a, b in zip(p, q, strict=True)]
    minus = [max(0, a - b) for a, b in zip(p, q, strict=True)]
    if sum(plus) + sum(minus) < 3 or not any(plus) or not any(minus):
        raise ValueError("the step is a unit vector or a difference of two unit vectors, or it has only one sign")
    # end u has star (n-1) p + q and free edges `plus`; end v has star n p and free edges `minus`; all free edges get one colour
    join_end, collect_end = ("v", "u") if sum(minus) >= 2 else ("u", "v")
    joins, collect = (minus, plus) if join_end == "v" else (plus, minus)
    first, second = [t for t in types for _ in range(joins[t])][:2]
    kind = next(t for t in types if collect[t])
    capacity = max(x[kind] for x in d if sum(x) == x[kind])
    number = -(-(capacity + 1) // collect[kind])
    edges: list[TypedEdge] = []
    free: dict[tuple[str, int, str], list[int]] = {}

    def add(end: str, other: str, on_left: bool, t: int, times: int = 1) -> None:
        edges.extend([(end, other, t) if on_left else (other, end, t)] * times)

    for name, count in (("s", number), ("t", number - 1)):  # kind s has u on the left, kind t on the right
        for i in range(count):
            for t in types:
                add(f"{name}{i}u", f"{name}{i}v", name == "s", t, n * p[t] - minus[t])
            free[name, i, "u"], free[name, i, "v"] = list(plus), list(minus)
    for i in range(number - 1):
        for j, t in ((i, first), (i + 1, second)):
            add(f"s{j}{join_end}", f"t{i}{join_end}", join_end == "u", t)
            free["s", j, join_end][t] -= 1
            free["t", i, join_end][t] -= 1
    left = capacity + 1
    for i in range(number):
        use = min(left, collect[kind])
        add(f"s{i}{collect_end}", "z", collect_end == "u", kind, use)
        free["s", i, collect_end][kind] -= use
        left -= use
    for (name, i, end), rest in free.items():
        for t, k in enumerate(rest):
            for c in range(k):
                add(f"{name}{i}{end}", f"leaf.{name}{i}{end}.{t}.{c}", (name == "s") == (end == "u"), t)
    return edges


def path_graph(p: Vector, s: int, t: int, a: int, d: System, n: int = 2) -> list[TypedEdge]:
    """Graph for a gap in the middle of an edge (Theorem 15).

    Let p be an end of an edge of the convex hull of d with direction e_s - e_t, let the points p + j (e_s - e_t) be in d for
    0 <= j <= a and not for j = a + 1, and let the next one in d belong to some j <= n a.  Then the star n p + j (e_s - e_t) of
    the vertex number j is a sum of n members of d for 0 <= j <= n a + 1, and there is no proper n-colouring.
    """
    last = n * a + 1
    star = [[n * p[k] + j * ((k == s) - (k == t)) for k in range(len(p))] for j in range(last + 1)]
    edges: list[TypedEdge] = []

    def ends(j: int, other: Hashable) -> tuple[Hashable, Hashable]:
        return (f"v{j}", other) if j % 2 == 0 else (other, f"v{j}")

    used = [[0] * len(p) for _ in star]
    for j in range(last):
        kind = s if j % 2 == 0 else t
        number = min(star[j][kind], star[j + 1][kind])
        edges += [(*ends(j, f"v{j + 1}"), kind)] * number
        used[j][kind] += number
        used[j + 1][kind] += number
    for j, vector in enumerate(star):
        for k, number in enumerate(vector):
            edges += [(*ends(j, f"leaf.{j}.{k}.{c}"), k) for c in range(number - used[j][k])]
    return edges
