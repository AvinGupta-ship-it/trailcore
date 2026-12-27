"""Subsets of {0, ..., n-1} as integers."""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from functools import cache
from itertools import combinations


def mask(elements: Iterable[int]) -> int:
    """Bitmask of a collection of elements."""
    out = 0
    for e in elements:
        out |= 1 << e
    return out


def members(x: int) -> list[int]:
    """Elements of a bitmask in increasing order."""
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def subsets_of_size(n: int, r: int) -> Iterator[int]:
    """All r-subsets of {0, ..., n-1}."""
    for c in combinations(range(n), r):
        yield mask(c)


def submasks(x: int) -> Iterator[int]:
    """All submasks of ``x``, from ``x`` down to 0."""
    s = x
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & x


def compress(x: int, positions: list[int]) -> int:
    """Relabel the bits of ``x`` at ``positions`` to 0, 1, 2, ..."""
    out = 0
    for i, p in enumerate(positions):
        out |= (x >> p & 1) << i
    return out


Pairing = tuple[tuple[int, int], ...]


@cache
def pairings(n: int) -> tuple[Pairing, ...]:
    """All partitions of {0, ..., n-1} into pairs."""

    def rec(left: tuple[int, ...]) -> Iterator[Pairing]:
        if not left:
            yield ()
            return
        a = left[0]
        for i in range(1, len(left)):
            for rest in rec(left[1:i] + left[i + 1 :]):
                yield ((a, left[i]), *rest)

    return tuple(rec(tuple(range(n))))


def transversals(pairing: Pairing) -> list[int]:
    """All transversals of a pairing as bitmasks."""
    out = [0]
    for a, b in pairing:
        out = [x | 1 << a for x in out] + [x | 1 << b for x in out]
    return out
