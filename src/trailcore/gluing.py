"""Gluings of relations and their proper colourings.

A gluing has nodes with ports; the red ports at a node must form a member of the node's relation, and
the two ports of a link must receive different colours.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Collection, Iterable, Sequence
from dataclasses import dataclass, field

from pysat.solvers import Cadical153

from .blocks import Relation
from .errors import NoTrail

Port = tuple[int, int]
Link = tuple[Port, Port]


@dataclass(frozen=True)
class Gluing:
    """Nodes with ``sizes[v]`` ports and relations ``relations[v]``, joined by links."""

    sizes: tuple[int, ...]
    relations: tuple[Relation, ...]
    links: tuple[Link, ...] = field(default=())

    def __post_init__(self) -> None:
        if len(self.sizes) != len(self.relations):
            raise ValueError("one size for each relation")
        seen: set[Port] = set()
        for link in self.links:
            for v, p in link:
                if not (0 <= v < len(self.sizes) and 0 <= p < self.sizes[v]):
                    raise ValueError(f"no port {(v, p)}")
                if (v, p) in seen:
                    raise ValueError(f"port {(v, p)} is linked twice")
                seen.add((v, p))
        for n, rel in zip(self.sizes, self.relations, strict=True):
            full = (1 << n) - 1
            if not rel or any(x.bit_count() * 2 != n or full ^ x not in rel for x in rel):
                raise ValueError("relations are nonempty, balanced and closed under complement")

    @classmethod
    def copies(cls, relation: Collection[int], n: int, count: int, links: Iterable[Link]) -> Gluing:
        """A gluing of ``count`` copies of one relation."""
        return cls((n,) * count, (frozenset(relation),) * count, tuple(links))

    def is_proper(self, red: Sequence[int]) -> bool:
        """Check a colouring given by the red set at every node."""
        return all(x in rel for x, rel in zip(red, self.relations, strict=True)) and all(
            (red[v] >> p ^ red[w] >> q) & 1 for (v, p), (w, q) in self.links
        )


def colour_by_trails(gluing: Gluing, cores: Sequence[Collection[int]]) -> list[int]:
    """Proper colouring by augmenting trails, given a trail core in every relation.

    Links are added one at a time; each conflict is resolved by one breadth-first search.
    """
    fams = [frozenset(c) for c in cores]
    for core, rel in zip(fams, gluing.relations, strict=True):
        if not core <= rel:
            raise ValueError("a core is not contained in its relation")
    red = [min(c) for c in fams]
    full = [(1 << n) - 1 for n in gluing.sizes]
    mate: dict[Port, Port] = {}
    for a, b in gluing.links:
        colour_a = red[a[0]] >> a[1] & 1
        if colour_a == red[b[0]] >> b[1] & 1:
            if not colour_a:
                red = [f ^ x for f, x in zip(full, red, strict=True)]
            parent: dict[Port, tuple[Port, Port] | None] = {a: None}
            queue = deque([a])
            last: tuple[Port, Port] | None = None
            while queue and last is None:
                v, p = queue.popleft()
                x = red[v]
                for q in range(gluing.sizes[v]):
                    if x >> q & 1 or x ^ 1 << p ^ 1 << q not in fams[v]:
                        continue
                    out = (v, q)
                    if out not in mate:
                        last = ((v, p), out)
                        break
                    if mate[out] not in parent:
                        parent[mate[out]] = ((v, p), out)
                        queue.append(mate[out])
            if last is None:
                raise NoTrail(f"no trail for link {(a, b)}")
            step: tuple[Port, Port] | None = last
            while step is not None:
                (v, p), (_, q) = step
                red[v] ^= 1 << p ^ 1 << q
                step = parent[(v, p)]
            if any(x not in c for x, c in zip(red, fams, strict=True)):
                raise NoTrail("a trail left a core; the families are not trail cores")
        mate[a] = b
        mate[b] = a
    return red


def colour_by_sat(gluing: Gluing) -> list[int] | None:
    """Proper colouring found by a SAT solver, or None if none exists."""
    offset = [0]
    for n in gluing.sizes:
        offset.append(offset[-1] + n)
    top = offset[-1]
    clauses: list[list[int]] = []
    for v, rel in enumerate(gluing.relations):
        selectors = []
        for x in sorted(rel):
            top += 1
            selectors.append(top)
            for p in range(gluing.sizes[v]):
                port = offset[v] + p + 1
                clauses.append([-top, port if x >> p & 1 else -port])
        clauses.append(selectors)
    for (v, p), (w, q) in gluing.links:
        s, t = offset[v] + p + 1, offset[w] + q + 1
        clauses += [[s, t], [-s, -t]]
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {x for x in solver.get_model() if x > 0}
    return [sum(1 << p for p in range(n) if offset[v] + p + 1 in true) for v, n in enumerate(gluing.sizes)]


def count_colourings(gluing: Gluing) -> int:
    """Number of proper colourings by exhaustive search over nodes."""
    links_at: list[list[tuple[int, int, int]]] = [[] for _ in gluing.sizes]
    for (v, p), (w, q) in gluing.links:
        if v == w:
            links_at[v].append((p, v, q))
        else:
            first, second = ((v, p), (w, q)) if v < w else ((w, q), (v, p))
            links_at[second[0]].append((second[1], *first))
    red = [0] * len(gluing.sizes)

    def extend(v: int) -> int:
        if v == len(red):
            return 1
        total = 0
        for x in gluing.relations[v]:
            red[v] = x
            if all((x >> p ^ red[w] >> q) & 1 for p, w, q in links_at[v]):
                total += extend(v + 1)
        return total

    return extend(0)


def composite(gluing: Gluing) -> tuple[list[Port], Relation]:
    """Free ports of a gluing and the relation of their colourings that extend properly."""
    linked = {p for link in gluing.links for p in link}
    free = [(v, p) for v, n in enumerate(gluing.sizes) for p in range(n) if (v, p) not in linked]
    links_at: list[list[tuple[int, int, int]]] = [[] for _ in gluing.sizes]
    for (v, p), (w, q) in gluing.links:
        first, second = ((v, p), (w, q)) if v <= w else ((w, q), (v, p))
        links_at[second[0]].append((second[1], *first))
    red = [0] * len(gluing.sizes)
    out: set[int] = set()

    def extend(v: int) -> None:
        if v == len(red):
            out.add(sum((red[w] >> p & 1) << i for i, (w, p) in enumerate(free)))
            return
        for x in gluing.relations[v]:
            red[v] = x
            if all((x >> p ^ red[w] >> q) & 1 for p, w, q in links_at[v]):
                extend(v + 1)

    extend(0)
    return free, frozenset(out)
