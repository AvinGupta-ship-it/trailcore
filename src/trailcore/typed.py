"""Edge colouring of bipartite multigraphs whose edges carry matroid elements as types."""

from __future__ import annotations

from collections import Counter, deque
from collections.abc import Callable, Hashable, Iterable, Sequence
from dataclasses import dataclass
from functools import lru_cache

from pysat.solvers import Cadical153

from .bits import mask, members
from .blocks import Relation
from .errors import NotCoverable, NoTrail
from .gluing import Gluing, Link, Port, colour_by_trails
from .matroid import Matroid
from .rerouting import ReroutingSystem, colour_by_rerouting

Edge = tuple[Hashable, Hashable, int]
CertificateFinder = Callable[[Matroid], tuple[str, Relation] | None]


@dataclass(frozen=True)
class TypedGraph:
    """Bipartite multigraph; every edge is (left vertex, right vertex, type)."""

    edges: tuple[Edge, ...]

    @classmethod
    def of(cls, edges: Iterable[Edge]) -> TypedGraph:
        """Build from any iterable of edges."""
        return cls(tuple(edges))

    def stars(self) -> dict[tuple[int, Hashable], list[int]]:
        """Edge indices at every vertex; the key is (side, name) with side 0 for left."""
        out: dict[tuple[int, Hashable], list[int]] = {}
        for i, (u, v, _) in enumerate(self.edges):
            out.setdefault((0, u), []).append(i)
            out.setdefault((1, v), []).append(i)
        return out

    def is_proper(self, matroid: Matroid, colouring: Sequence[int]) -> bool:
        """True if every colour class at every vertex consists of distinct, independent types."""
        for star in self.stars().values():
            classes: dict[int, int] = {}
            for i in star:
                t = 1 << self.edges[i][2]
                if classes.get(colouring[i], 0) & t:
                    return False
                classes[colouring[i]] = classes.get(colouring[i], 0) | t
            if not all(matroid.is_independent(c) for c in classes.values()):
                return False
        return True


def partition_star(matroid: Matroid, types: Sequence[int], n: int) -> list[int] | None:
    """Partition a multiset of types into n independent sets (matroid partition algorithm).

    Returns the class of every position, or None if there is no such partition.
    """
    classes = [0] * n
    where: list[int] = [-1] * len(types)
    at: list[dict[int, int]] = [{} for _ in range(n)]
    for start in range(len(types)):
        parent: dict[int, tuple[int, int] | None] = {start: None}
        queue = deque([start])
        found: tuple[int, int] | None = None
        while queue and found is None:
            i = queue.popleft()
            bit = 1 << types[i]
            for c in range(n):
                if where[i] == c:
                    continue
                if not classes[c] & bit and matroid.is_independent(classes[c] | bit):
                    found = (i, c)
                    break
                for t, j in at[c].items():
                    if j in parent:
                        continue
                    rest = classes[c] ^ 1 << t
                    if not rest & bit and matroid.is_independent(rest | bit):
                        parent[j] = (i, c)
                        queue.append(j)
        if found is None:
            return None
        step: tuple[int, int] | None = found
        moves = []
        while step is not None:
            moves.append(step)
            step = parent[step[0]]
        for i, _ in moves:
            if where[i] >= 0:
                classes[where[i]] ^= 1 << types[i]
                del at[where[i]][types[i]]
        for i, c in moves:
            where[i] = c
            classes[c] |= 1 << types[i]
            at[c][types[i]] = i
        if not all(matroid.is_independent(c) for c in classes):
            raise AssertionError("matroid partition produced a dependent class")
    return where


def covering_number(matroid: Matroid, graph: TypedGraph) -> int:
    """Largest number of independent sets needed at a vertex (Edmonds' formula)."""
    worst = 1
    for star in graph.stars().values():
        count = Counter(graph.edges[i][2] for i in star)
        support = mask(count)
        if support & matroid.loops:
            raise NotCoverable("loops cannot be coloured")
        sub = support
        while sub:
            weight = sum(count[t] for t in members(sub))
            worst = max(worst, -(-weight // matroid.rank_of(sub)))
            sub = (sub - 1) & support
    return worst


def to_gluing(
    matroid: Matroid, graph: TypedGraph, halves: dict[tuple[int, Hashable], tuple[int, int]]
) -> tuple[Gluing, list[tuple[Port, int]], list[Matroid]]:
    """Gluing whose proper colourings give proper two-colourings of the graph.

    ``halves`` gives two independent sets covering the star of a vertex; vertices without an entry are
    unconstrained.  Each half is extended to a basis, and types in both bases get a node with two ports.
    The second value lists for every edge a port and a flip: the edge has colour (port is red) XOR flip.
    """

    def basis_above(x: int) -> int:
        for e in range(matroid.ground):
            if not x >> e & 1 and matroid.is_independent(x | 1 << e):
                x |= 1 << e
        return x

    full = (1 << matroid.ground) - 1
    sizes: list[int] = []
    relations: list[Relation] = []
    blocks: list[Matroid] = []
    slots: dict[tuple[tuple[int, Hashable], int], list[Port]] = {}
    pair = frozenset({1, 2})
    two = Matroid.uniform(1, 2)
    for vertex, (x, y) in halves.items():
        a, b = basis_above(x), basis_above(y)
        z, s = a & b, a ^ b
        if s:
            block = matroid.minor(contract=z, delete=full ^ z ^ s)
            top = (1 << block.ground) - 1
            sizes.append(block.ground)
            relations.append(frozenset(c for c in block.bases if top ^ c in block.bases))
            blocks.append(block)
            for i, t in enumerate(members(s)):
                slots[(vertex, t)] = [(len(sizes) - 1, i)]
        for t in members(z):
            sizes.append(2)
            relations.append(pair)
            blocks.append(two)
            slots[(vertex, t)] = [(len(sizes) - 1, 0), (len(sizes) - 1, 1)]
    links: list[Link] = []
    ports: list[tuple[Port, int]] = []
    for u, v, t in graph.edges:
        p = slots[((0, u), t)].pop() if (0, u) in halves else None
        q = slots[((1, v), t)].pop() if (1, v) in halves else None
        if p is not None and q is not None:
            links.append((p, q))
        if p is not None:
            ports.append((p, 0))
        elif q is not None:
            ports.append((q, 1))
        else:
            raise ValueError("an edge has no constrained end")
    return Gluing(tuple(sizes), tuple(relations), tuple(links)), ports, blocks


@lru_cache(maxsize=256)
def _system(family: Relation, n: int) -> ReroutingSystem:
    return ReroutingSystem(family, n)


def _two_colour(
    matroid: Matroid,
    graph: TypedGraph,
    halves: dict[tuple[int, Hashable], tuple[int, int]],
    find_certificate: CertificateFinder,
) -> list[int]:
    gluing, ports, blocks = to_gluing(matroid, graph, halves)
    found = []
    for block in blocks:
        certificate = find_certificate(block)
        if certificate is None:
            raise NoTrail(f"no certificate for a block minor of rank {block.rank} with {len(block.bases)} bases")
        found.append(certificate)
    if all(kind != "rerouting" for kind, _ in found):
        red = colour_by_trails(gluing, [family for _, family in found])
    else:
        # every trail core is a rerouting system, so the two kinds can be mixed
        red = colour_by_rerouting(
            gluing, [_system(family, b.ground) for (_, family), b in zip(found, blocks, strict=True)]
        )
    return [(red[v] >> p & 1) ^ flip for (v, p), flip in ports]


def colour(graph: TypedGraph, matroid: Matroid, n: int, find_certificate: CertificateFinder | None = None) -> list[int]:
    """Proper colouring with n colours by the algorithm behind Theorems 1, 3 and 13.

    Start with partitions of all left stars and of all right stars into n independent sets.  Every step
    takes an edge on which the two disagree, recolours the two colours involved so that both sides agree
    on all edges they share, and increases the number of agreements.  Raises NotCoverable if some star
    needs more than n sets and NoTrail if a block minor without a certificate is met.
    """
    if find_certificate is None:
        from .status import certificate_of_block

        find_certificate = certificate_of_block
    side: list[dict[int, int]] = [{}, {}]
    for (s, name), star in graph.stars().items():
        parts = partition_star(matroid, [graph.edges[i][2] for i in star], n)
        if parts is None:
            raise NotCoverable(f"the star at {name!r} needs more than {n} independent sets", name)
        side[s].update(zip(star, parts, strict=True))
    left, right = side
    while True:
        bad = next((i for i in range(len(graph.edges)) if left[i] != right[i]), None)
        if bad is None:
            return [left[i] for i in range(len(graph.edges))]
        i0, j0 = left[bad], right[bad]
        in_left = [i for i, c in left.items() if c in (i0, j0)]
        in_right = {i for i, c in right.items() if c in (i0, j0)}
        shared = [i for i in in_left if i in in_right]
        agree = sum(left[i] == right[i] for i in shared)
        # private ends: only the constrained end of an edge outside the intersection matters
        halves: dict[tuple[int, Hashable], tuple[int, int]] = {}
        sub: list[Edge] = []
        origin: list[tuple[int, bool, bool]] = []
        for i in sorted(set(in_left) | in_right):
            u, v, t = graph.edges[i]
            keep_left, keep_right = left[i] in (i0, j0), right[i] in (i0, j0)
            sub.append((u if keep_left else ("leaf", i), v if keep_right else ("leaf", i), t))
            origin.append((i, keep_left, keep_right))
        for k, (i, keep_left, keep_right) in enumerate(origin):
            t = 1 << sub[k][2]
            for s, keep, colours in ((0, keep_left, left), (1, keep_right, right)):
                if keep:
                    key = (s, sub[k][s])
                    x, y = halves.get(key, (0, 0))
                    halves[key] = (x | t, y) if colours[i] == i0 else (x, y | t)
        new = _two_colour(matroid, TypedGraph(tuple(sub)), halves, find_certificate)
        for k, (i, keep_left, keep_right) in enumerate(origin):
            c = i0 if new[k] else j0
            if keep_left:
                left[i] = c
            if keep_right:
                right[i] = c
        if sum(left[i] == right[i] for i in shared) <= agree:
            raise AssertionError("the number of agreements did not increase")


def colour_exact(graph: TypedGraph, matroid: Matroid, n: int) -> list[int] | None:
    """Proper colouring with n colours found by a SAT solver, or None if none exists."""
    m = len(graph.edges)

    def var(i: int, c: int) -> int:
        return i * n + c + 1

    clauses = []
    for i in range(m):
        clauses.append([var(i, c) for c in range(n)])
        clauses += [[-var(i, c), -var(i, d)] for c in range(n) for d in range(c)]
    for star in graph.stars().values():
        by_type: dict[int, list[int]] = {}
        for i in star:
            by_type.setdefault(graph.edges[i][2], []).append(i)
        for group in by_type.values():
            clauses += [[-var(i, c), -var(j, c)] for a, i in enumerate(group) for j in group[:a] for c in range(n)]
        support = mask(by_type)
        for circuit in _circuits_inside(matroid, support):
            pools = [by_type[t] for t in members(circuit)]
            for c in range(n):
                stack: list[list[int]] = [[]]
                for pool in pools:
                    stack = [[*s, -var(i, c)] for s in stack for i in pool]
                clauses += stack
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        true = {x for x in solver.get_model() if x > 0}
    return [next(c for c in range(n) if var(i, c) in true) for i in range(m)]


def _circuits_inside(matroid: Matroid, x: int) -> list[int]:
    out: list[int] = []
    subs = sorted((s for s in _nonempty_submasks(x) if not matroid.is_independent(s)), key=int.bit_count)
    for s in subs:
        if not any(c & s == c for c in out):
            out.append(s)
    return out


def _nonempty_submasks(x: int) -> Iterable[int]:
    s = x
    while s:
        yield s
        s = (s - 1) & x


def obstruction_graph(matroid: Matroid, z: int, s: int, pairs: Iterable[tuple[int, int]]) -> TypedGraph:
    """Typed graph of Theorem 5 for the block minor (M / z) | s and disjoint pairs in s.

    It has no proper 2-colouring if no valid split of the block separates every pair.  Element labels
    are those of ``matroid``, which must be connected.
    """
    edges: list[Edge] = []
    pending = {t: 1 for t in members(s)} | {t: 2 for t in members(z)}
    for i, (a, b) in enumerate(pairs):
        circuit = matroid.circuit_through(a, b)
        if circuit is None:
            raise ValueError("the matroid is not connected")
        vertex = f"r{i}"
        for t in (a, b):
            edges.append(("centre", vertex, t))
            pending[t] -= 1
        for t in members(circuit):
            if t not in (a, b):
                edges += [(f"l{i}.{t}.{k}", vertex, t) for k in range(2)]
    for t, k in pending.items():
        edges += [("centre", f"leaf{t}.{j}", t) for j in range(k)]
    return TypedGraph(tuple(edges))
