"""Decision of the Koenig property as far as the theory reaches."""

from __future__ import annotations

from dataclasses import dataclass, field
from functools import lru_cache
from typing import Literal

from .bits import Pairing, mask, members
from .blocks import Relation, block_minors, cube_pairing, empty_pairing, labelled_block_minors, valid_splits
from .cores import self_dual_below_relation, trail_core_of_relation
from .matroid import Matroid
from .rerouting import largest_rerouting_system
from .typed import TypedGraph, obstruction_graph

Answer = Literal["yes", "no", "undecided"]
LocalCertificate = tuple[str, Relation]


@dataclass(frozen=True)
class KoenigStatus:
    """Answer with evidence.

    ``yes``: every block minor contains a trail core or a rerouting system; ``methods`` counts the block
    minors by the kind of certificate.
    ``no``: ``graph`` is a typed graph with covering number two and no proper 2-colouring.
    ``undecided``: ``critical`` lists the block minors with neither a certificate nor a universally
    invalid pairing.
    """

    answer: Answer
    methods: dict[str, int] = field(default_factory=dict)
    graph: TypedGraph | None = None
    pairing: Pairing | None = None
    critical: tuple[Matroid, ...] = ()


@lru_cache(maxsize=4096)
def _certificate(relation: Relation, n: int) -> LocalCertificate | None:
    pairing = cube_pairing(relation, n)
    if pairing is not None:
        cube = {0}
        for a, b in pairing:
            cube = {x | 1 << e for x in cube for e in (a, b)}
        return "pairing", frozenset(cube)
    found = self_dual_below_relation(relation, n)
    if found is not None:
        return "self-dual", found
    if empty_pairing(relation, n) is not None:
        return None
    found = trail_core_of_relation(relation, n)
    if found is not None:
        return "trail core", found
    found = largest_rerouting_system(relation, n)
    return None if found is None else ("rerouting", found)


def certificate_of_block(block: Matroid) -> LocalCertificate | None:
    """The first certificate found among a pairing cube, a self-dual family, a trail core and a rerouting
    system, with its kind.  All four searches are complete, so None means that none exists."""
    return _certificate(valid_splits(block), block.ground)


def koenig_status(matroid: Matroid) -> KoenigStatus:
    """Decide the Koenig property if every block minor has a certificate or some block minor is obstructed.

    Loops are removed first, and a disconnected matroid is treated component by component, because the
    property holds for a direct sum if and only if it holds for every summand.
    """
    if matroid.loops:
        return koenig_status(matroid.minor(delete=matroid.loops))
    methods: dict[str, int] = {}
    critical: dict[bytes, Matroid] = {}
    for part in components(matroid):
        full = (1 << matroid.ground) - 1
        piece = matroid.minor(delete=full ^ part)
        names = members(part)
        for block in block_minors(piece):
            found = _certificate(valid_splits(block), block.ground)
            if found is not None:
                methods[found[0]] = methods.get(found[0], 0) + 1
                continue
            if empty_pairing(valid_splits(block), block.ground) is not None:
                graph, pairing = _obstruction(piece, block.canonical_form())
                relabelled = TypedGraph(tuple((u, v, names[t]) for u, v, t in graph.edges))
                return KoenigStatus("no", methods, relabelled, pairing)
            critical.setdefault(block.canonical_form(), block)
    if critical:
        return KoenigStatus("undecided", methods, critical=tuple(critical.values()))
    return KoenigStatus("yes", methods)


def _obstruction(matroid: Matroid, form: bytes) -> tuple[TypedGraph, Pairing]:
    full = (1 << matroid.ground) - 1
    for z, s in labelled_block_minors(matroid):
        block = matroid.minor(contract=z, delete=full ^ z ^ s)
        if block.canonical_form() == form:
            pairing = empty_pairing(valid_splits(block), block.ground)
            if pairing is None:
                raise AssertionError("canonical form mismatch")
            names = members(s)
            pairs = tuple((names[a], names[b]) for a, b in pairing)
            return obstruction_graph(matroid, z, s, pairs), pairs
    raise AssertionError("block minor not found")


def components(matroid: Matroid) -> list[int]:
    """Ground sets of the connected components, as bitmasks."""
    left = (1 << matroid.ground) - 1
    out = []
    while left:
        low = left & -left
        rest = left ^ low
        # smallest separator containing the lowest remaining element
        best = left
        sub = rest
        while True:
            x = sub | low
            if x.bit_count() < best.bit_count() and matroid.rank_of(x) + matroid.rank_of(left ^ x) == matroid.rank_of(
                left
            ):
                best = x
            if sub == 0:
                break
            sub = (sub - 1) & rest
        out.append(best)
        left ^= best
    return out


def has_minor(matroid: Matroid, target: Matroid) -> bool:
    """True if some minor is isomorphic to ``target`` (exhaustive)."""
    from itertools import combinations

    k = matroid.rank - target.rank
    if k < 0 or matroid.ground - k < target.ground:
        return False
    full = (1 << matroid.ground) - 1
    form = target.canonical_form()
    seen: set[Matroid] = set()
    for zs in combinations(range(matroid.ground), k):
        z = mask(zs)
        if not matroid.is_independent(z):
            continue
        rest = [e for e in range(matroid.ground) if not z >> e & 1]
        for keep in combinations(rest, target.ground):
            s = mask(keep)
            if matroid.rank_of(z | s) != matroid.rank:
                continue
            minor = matroid.minor(contract=z, delete=full ^ z ^ s)
            if len(minor.bases) != len(target.bases) or minor in seen:
                continue
            seen.add(minor)
            if minor.canonical_form() == form:
                return True
    return False
