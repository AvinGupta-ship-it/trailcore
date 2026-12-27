"""Reducible configurations in gluings.

A connected part of a gluing with a set of free ports is *reducible* if its composite relation contains
a pairing cube on the free ports.  Then it can be replaced by plain links: a gluing without a proper
colouring stays one, and it has fewer nodes.  So a gluing without a proper colouring that has the fewest
nodes contains no reducible configuration.

This module is the reference implementation.  The exhaustive runs use ``experiments/native/pairs.cpp``,
which is tested against it.
"""

from __future__ import annotations

from collections.abc import Collection, Iterable, Iterator
from itertools import combinations, permutations

from .bits import Pairing
from .blocks import Relation, contract_link, cube_pairing, relation_form
from .gluing import Gluing, Link, composite


def pair_configuration(
    first: Collection[int], n: int, second: Collection[int], m: int, bijection: Iterable[tuple[int, int]]
) -> Gluing:
    """Two nodes joined by links between port i of the first and port j of the second."""
    links: tuple[Link, ...] = tuple(((0, i), (1, j)) for i, j in bijection)
    return Gluing((n, m), (frozenset(first), frozenset(second)), links)


def reducing_pairing_of(gluing: Gluing) -> Pairing | None:
    """A pairing cube in the composite relation on the free ports, or None if the configuration is irreducible."""
    free, relation = composite(gluing)
    if not relation:
        return None
    return () if not free else cube_pairing(relation, len(free))


def bijections(n: int, m: int, t: int) -> Iterator[tuple[tuple[int, int], ...]]:
    """All ways to join t ports of an n-port node to t ports of an m-port node."""
    for a in combinations(range(n), t):
        for b in permutations(range(m), t):
            yield tuple(zip(a, b, strict=True))


def irreducible_self_links(relation: Collection[int], n: int) -> dict[bytes, tuple[tuple[int, int], Relation]]:
    """Links of a node to itself whose contraction contains no pairing cube, one for each isomorphism class."""
    out: dict[bytes, tuple[tuple[int, int], Relation]] = {}
    for a, b in combinations(range(n), 2):
        rest = contract_link(relation, n, a, b)
        if rest and cube_pairing(rest, n - 2) is None:
            out.setdefault(relation_form(rest, n - 2), ((a, b), rest))
    return out
