"""Trail cores: verification and search.

A complement-closed family C of r-subsets of a 2r-set is a trail core if every member X satisfies
Hall's condition for the exchanges X -> X - p + q inside C, and every sequence of exchanges without
forward shortcuts can be carried out simultaneously inside C.
"""

from __future__ import annotations

from collections.abc import Collection, Sequence
from dataclasses import dataclass
from itertools import combinations, permutations

from pysat.solvers import Cadical153

from .bits import mask, members
from .blocks import Relation, valid_splits
from .matroid import Matroid, exchange_violation

Exchange = tuple[int, int]


@dataclass(frozen=True)
class CoreReport:
    """Outcome of a core check.

    ``reason`` names the first violated condition, ``split`` the member at which it fails, ``ports`` a set
    violating Hall's condition and ``sequence`` a shortcut-free sequence that cannot be carried out.
    """

    is_core: bool
    reason: str = ""
    split: tuple[int, ...] = ()
    ports: tuple[int, ...] = ()
    sequence: tuple[Exchange, ...] = ()
    sequences_checked: int = 0


def _exchanges(core: Collection[int], x: int, full: int) -> dict[int, set[int]]:
    outside = members(full ^ x)
    return {p: {q for q in outside if x ^ 1 << p ^ 1 << q in core} for p in members(x)}


def verify_core(splits: Collection[int], core: Collection[int], r: int) -> CoreReport:
    """Check every condition of the definition of a trail core contained in ``splits``."""
    n = 2 * r
    full = (1 << n) - 1
    fam = frozenset(core)
    if not fam:
        return CoreReport(False, "empty")
    for x in sorted(fam):
        if x.bit_count() != r or x >> n:
            return CoreReport(False, "wrong size", tuple(members(x)))
        if full ^ x not in fam:
            return CoreReport(False, "not closed under complement", tuple(members(x)))
        if x not in splits:
            return CoreReport(False, "not a valid split", tuple(members(x)))
    count = 0
    for x in sorted(fam):
        arcs = _exchanges(fam, x, full)
        for k in range(1, r + 1):
            for chosen in combinations(arcs, k):
                if len(set().union(*(arcs[p] for p in chosen))) < k:
                    return CoreReport(False, "Hall condition", tuple(members(x)), ports=chosen)
        stack: list[tuple[tuple[Exchange, ...], int]] = [((), x)]
        while stack:
            seq, y = stack.pop()
            if len(seq) >= 2:
                count += 1
                if y not in fam:
                    return CoreReport(
                        False, "shortcut-free sequence", tuple(members(x)), sequence=seq, sequences_checked=count
                    )
            for p in arcs:
                if any(p == a for a, _ in seq):
                    continue
                for q in arcs[p]:
                    if all(q != b and q not in arcs[a] for a, b in seq):
                        stack.append(((*seq, (p, q)), y ^ 1 << p ^ 1 << q))
    return CoreReport(True, sequences_checked=count)


def is_self_dual_family(family: Collection[int], n: int) -> bool:
    """True if the family is the basis family of an identically self-dual matroid."""
    full = (1 << n) - 1
    fam = frozenset(family)
    return bool(fam) and all(full ^ x in fam for x in fam) and exchange_violation(fam) is None


def _representatives(relation: Relation, n: int) -> dict[int, int]:
    full = (1 << n) - 1
    index: dict[int, int] = {}
    for i, x in enumerate(sorted(y for y in relation if y & 1), 1):
        index[x] = i
        index[full ^ x] = i
    return index


def _model_family(index: dict[int, int], model: Sequence[int]) -> Relation:
    true = {v for v in model if v > 0}
    return frozenset(x for x, v in index.items() if v in true)


def self_dual_below_relation(relation: Collection[int], n: int) -> Relation | None:
    """Bases of an identically self-dual matroid contained in the relation, or None if there is none.

    The search is complete: basis exchange restricted to the relation is encoded for a SAT solver.
    """
    rel = frozenset(relation)
    index = _representatives(rel, n)
    clauses = [sorted(set(index.values()))]
    for a in rel:
        for b in rel:
            for p in members(a & ~b):
                clause = {-index[a], -index[b]}
                for q in members(b & ~a):
                    c = a ^ 1 << p ^ 1 << q
                    if c in rel:
                        clause.add(index[c])
                if not any(-v in clause for v in clause):
                    clauses.append(sorted(clause))
    with Cadical153(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        return _model_family(index, solver.get_model())


def self_dual_below(block: Matroid) -> Matroid | None:
    """An identically self-dual matroid whose bases are bases of ``block``, or None."""
    found = self_dual_below_relation(valid_splits(block), block.ground)
    return None if found is None else Matroid(block.ground, found)


def trail_core_of_relation(relation: Collection[int], n: int) -> Relation | None:
    """A trail core contained in the relation, or None if there is none (complete search).

    Hall's condition and shortcut-free sequences of length two are encoded in advance; longer
    sequences are added when a candidate violates them.
    """
    rel = frozenset(relation)
    r = n // 2
    full = (1 << n) - 1
    index = _representatives(rel, n)
    clauses: list[list[int]] = [sorted(set(index.values()))]

    def implication(positive: list[int], negative: list[int], conclusion: int) -> None:
        clause = set()
        for x in positive:
            if x not in index:
                return
            clause.add(-index[x])
        clause.update(index[x] for x in negative if x in index)
        if conclusion in index:
            clause.add(index[conclusion])
        if not any(-v in clause for v in clause):
            clauses.append(sorted(clause))

    for x in rel:
        inside, outside = members(x), members(full ^ x)
        for k in range(1, r + 1):
            for chosen in combinations(inside, k):
                for rest in combinations(outside, r + 1 - k):
                    clause = {-index[x]}
                    for p in chosen:
                        for q in rest:
                            y = x ^ 1 << p ^ 1 << q
                            if y in index:
                                clause.add(index[y])
                    if index[x] not in clause:
                        clauses.append(sorted(clause))
        for p1, p2 in permutations(inside, 2):
            for q1, q2 in permutations(outside, 2):
                first = x ^ 1 << p1 ^ 1 << q1
                second = x ^ 1 << p2 ^ 1 << q2
                implication([x, first, second], [x ^ 1 << p1 ^ 1 << q2], first ^ 1 << p2 ^ 1 << q2)
    with Cadical153(bootstrap_with=clauses) as solver:
        while solver.solve():
            core = _model_family(index, solver.get_model())
            report = verify_core(rel, core, r)
            if report.is_core:
                return core
            if report.reason != "shortcut-free sequence":
                raise AssertionError(f"encoding error: {report.reason}")
            x = mask(report.split)
            violated = report.sequence
            clause = {-index[x]}
            total = x
            for i, (p, q) in enumerate(violated):
                clause.add(-index[x ^ 1 << p ^ 1 << q])
                total ^= 1 << p ^ 1 << q
                for _, later in violated[i + 1 :]:
                    y = x ^ 1 << p ^ 1 << later
                    if y in index:
                        clause.add(index[y])
            if total in index:
                clause.add(index[total])
            solver.add_clause(sorted(clause))
    return None


def trail_core(block: Matroid) -> Relation | None:
    """A trail core among the valid splits of a block, or None after a complete search."""
    return trail_core_of_relation(valid_splits(block), block.ground)
