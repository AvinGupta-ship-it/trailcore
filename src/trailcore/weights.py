"""Edge weights in (0, 1] and unit bins: the weight sets with a Koenig theorem."""

from __future__ import annotations

from collections.abc import Collection, Hashable, Iterable
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import pairwise
from math import floor, gcd

from pysat.solvers import Cadical153

WeightedEdge = tuple[Hashable, Hashable, Fraction]


@dataclass(frozen=True)
class WeightReport:
    """Result of the criterion.  ``pair`` is a violating pair of weights if ``koenig`` is false."""

    koenig: bool
    k: int | None = None
    pair: tuple[Fraction, Fraction] | None = None


def koenig_weights(weights: Collection[Fraction | int | str]) -> WeightReport:
    """Apply the criterion of Theorem 10 to a finite set of weights.

    With k = floor(1/w) for the smallest weight, the set satisfies a Koenig theorem if and only if all
    floors equal k, or all are k or k-1 and (k-1) * max(heavy) + max(light) <= 1.
    """
    ws = sorted({Fraction(w) for w in weights})
    if not ws or ws[0] <= 0 or ws[-1] > 1:
        raise ValueError("weights lie in (0, 1]")
    k = floor(1 / ws[0])
    light = [w for w in ws if floor(1 / w) == k]
    heavy = [w for w in ws if floor(1 / w) < k]
    if not heavy:
        return WeightReport(True, k)
    if floor(1 / heavy[-1]) == k - 1 and (k - 1) * heavy[-1] + light[-1] <= 1:
        return WeightReport(True, k)
    return WeightReport(False, None, (heavy[-1], light[-1]))


def profile(a: Fraction, b: Fraction) -> tuple[int, ...]:
    """Largest number of weights b that fit beside x weights a, for x = 0, ..., floor(1/a); a > b."""
    return tuple(floor((1 - x * a) / b) for x in range(floor(1 / a) + 1))


def is_two_type_polymatroid(g: tuple[int, ...]) -> bool:
    """True if {(x, y): y <= g(x)} is the set of integer points of a polymatroid."""
    points = {(x, y) for x, h in enumerate(g) for y in range(h + 1)}
    return all(
        (p[0] < q[0] and (p[0] + 1, p[1]) in points) or (p[1] < q[1] and (p[0], p[1] + 1) in points)
        for p in points
        for q in points
        if sum(p) < sum(q)
    )


def hull_edges(g: tuple[int, ...]) -> list[tuple[tuple[int, int], int, int]]:
    """Edges of the upper hull of the profile as (left end, beta, alpha) with direction (beta, -alpha)."""
    hull: list[tuple[int, int]] = []
    for q in enumerate(g):
        while len(hull) >= 2:
            (x1, y1), (x2, y2) = hull[-2:]
            if (y2 - y1) * (q[0] - x2) <= (q[1] - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append(q)
    out = []
    for (x1, y1), (x2, y2) in pairwise(hull):
        d = gcd(x2 - x1, y1 - y2)
        out.append(((x1, y1), (x2 - x1) // d, (y1 - y2) // d))
    return out


def gadget(a: Fraction, b: Fraction, n: int = 2) -> list[WeightedEdge]:
    """Weighted graph that fits into n bins at every vertex and has no proper n-colouring (a > b)."""
    g = profile(a, b)
    steep = [e for e in hull_edges(g) if e[2] > e[1]]
    if not steep:
        raise ValueError("the pair satisfies the criterion")
    (x0, y0), beta, alpha = steep[0]
    p = len(g) - 1
    count = -(-(p + 1) // beta)
    edges: list[WeightedEdge] = []

    def add(u: str, v: str, w: Fraction, times: int = 1) -> None:
        for _ in range(times):
            edges.append((u, v, w))

    free_a: dict[str, int] = {}
    free_b: dict[str, int] = {}
    for kind, number in (("s", count), ("t", count - 1)):
        for i in range(number):
            # kind s: a-ends on the left, b-ends on the right; kind t: the reverse
            top, bottom = f"{kind}{i}.a", f"{kind}{i}.b"
            u, v = (top, bottom) if kind == "s" else (bottom, top)
            add(u, v, a, n * x0)
            add(u, v, b, n * y0 - alpha)
            free_a[top], free_b[bottom] = beta, alpha
    for i in range(count - 1):
        for j in (i, i + 1):
            add(f"t{i}.b", f"s{j}.b", b)
            free_b[f"t{i}.b"] -= 1
            free_b[f"s{j}.b"] -= 1
    left = p + 1
    for i in range(count):
        use = min(beta, left)
        add(f"s{i}.a", "sink", a, use)
        free_a[f"s{i}.a"] -= use
        left -= use
    for table, w in ((free_a, a), (free_b, b)):
        for end, k in table.items():
            on_left = end.startswith("s") == end.endswith(".a")
            for q in range(k):
                leaf = f"leaf.{end}.{q}"
                add(*((end, leaf) if on_left else (leaf, end)), w)
    return edges


def bins_needed(weights: Iterable[Fraction]) -> int:
    """Exact number of unit bins for a multiset of weights."""
    kinds = sorted(set(ws := list(weights)), reverse=True)
    counts = tuple(ws.count(w) for w in kinds)

    @cache
    def solve(left: tuple[int, ...]) -> int:
        if not any(left):
            return 0
        best = sum(left)

        def fill(i: int, room: Fraction, rest: tuple[int, ...]) -> None:
            nonlocal best
            if i == len(kinds):
                if rest != left:
                    best = min(best, 1 + solve(rest))
                return
            for used in range(min(left[i], floor(room / kinds[i])), -1, -1):
                fill(i + 1, room - used * kinds[i], (*rest, left[i] - used))

        fill(0, Fraction(1), ())
        return best

    return solve(counts)


def bin_packing_number(edges: Iterable[WeightedEdge]) -> int:
    """Largest number of unit bins needed at a vertex."""
    stars: dict[tuple[int, Hashable], list[Fraction]] = {}
    for u, v, w in edges:
        stars.setdefault((0, u), []).append(w)
        stars.setdefault((1, v), []).append(w)
    return max((bins_needed(s) for s in stars.values()), default=0)


def is_proper(edges: Collection[WeightedEdge], colouring: Collection[int]) -> bool:
    """True if every colour has total weight at most one at every vertex."""
    load: dict[tuple[int, Hashable, int], Fraction] = {}
    for (u, v, w), c in zip(edges, colouring, strict=True):
        for key in ((0, u, c), (1, v, c)):
            load[key] = load.get(key, Fraction(0)) + w
    return all(x <= 1 for x in load.values())


def colour_by_groups(edges: list[WeightedEdge], n: int) -> list[int]:
    """Proper n-colouring for a weight set satisfying the criterion, by the proof of Theorem 10."""
    report = koenig_weights({w for *_, w in edges})
    if not report.koenig or report.k is None:
        raise ValueError(f"the weights violate the criterion: {report.pair}")
    if bin_packing_number(edges) > n:
        raise ValueError(f"some vertex does not fit into {n} bins")
    k = report.k
    split: list[list[Hashable]] = [[], []]
    for side in (0, 1):
        stars: dict[Hashable, list[int]] = {}
        for i, e in enumerate(edges):
            stars.setdefault(e[side], []).append(i)
        name: dict[int, Hashable] = {}
        for vertex, star in stars.items():
            star.sort(key=lambda i: floor(1 / edges[i][2]) == k)  # heavy edges first
            for position, i in enumerate(star):
                name[i] = (vertex, position // n)
        split[side] = [name[i] for i in range(len(edges))]
    colouring = koenig_edge_colouring(list(zip(split[0], split[1], strict=True)), n)
    if not is_proper(edges, colouring):
        raise AssertionError("grouping produced an overfull colour")
    return colouring


def koenig_edge_colouring(edges: list[tuple[Hashable, Hashable]], n: int) -> list[int]:
    """Proper edge colouring of a bipartite multigraph of maximum degree at most n by alternating paths."""
    at: dict[tuple[int, Hashable], dict[int, int]] = {}
    colour = [-1] * len(edges)
    for i, (u, v) in enumerate(edges):
        x, y = (0, u), (1, v)
        cx, cy = at.setdefault(x, {}), at.setdefault(y, {})
        a = next(c for c in range(n) if c not in cx)
        b = next(c for c in range(n) if c not in cy)
        if a in cy:
            # flip the a/b path starting at y; it cannot reach x
            path = []
            vertex, c = y, a
            while c in at[vertex]:
                j = at[vertex][c]
                path.append(j)
                s = 1 - vertex[0]
                vertex, c = (s, edges[j][s]), a + b - c
            for j in path:
                for s in (0, 1):
                    del at[(s, edges[j][s])][colour[j]]
            for j in path:
                colour[j] = a + b - colour[j]
                for s in (0, 1):
                    at[(s, edges[j][s])][colour[j]] = j
        colour[i] = a
        at[x][a] = i
        at[y][a] = i
    return colour


def colour_exact(edges: Collection[WeightedEdge], n: int) -> list[int] | None:
    """Proper n-colouring by a SAT solver, or None if none exists.  Small graphs only."""
    items = list(edges)

    def var(i: int, c: int) -> int:
        return i * n + c + 1

    clauses = []
    for i in range(len(items)):
        clauses.append([var(i, c) for c in range(n)])
        clauses += [[-var(i, c), -var(i, d)] for c in range(n) for d in range(c)]
    stars: dict[tuple[int, Hashable], list[int]] = {}
    for i, (u, v, _) in enumerate(items):
        stars.setdefault((0, u), []).append(i)
        stars.setdefault((1, v), []).append(i)
    for star in stars.values():
        for heavy in _minimal_overfull([(items[i][2], i) for i in star]):
            clauses += [[-var(i, c) for i in heavy] for c in range(n)]
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {x for x in solver.get_model() if x > 0}
    return [next(c for c in range(n) if var(i, c) in true) for i in range(len(items))]


def _minimal_overfull(star: list[tuple[Fraction, int]]) -> list[tuple[int, ...]]:
    star = sorted(star, reverse=True)
    out: list[tuple[int, ...]] = []

    def rec(i: int, total: Fraction, chosen: tuple[int, ...]) -> None:
        if total > 1:
            out.append(chosen)
            return
        for j in range(i, len(star)):
            rec(j + 1, total + star[j][0], (*chosen, star[j][1]))

    rec(0, Fraction(0), ())
    return out
