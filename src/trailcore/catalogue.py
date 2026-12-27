"""Enumeration of small matroids by single-element extension."""

from __future__ import annotations

from collections.abc import Iterator
from functools import cache

from .matroid import Matroid

# number of matroids of rank r on n elements up to isomorphism, n <= 8 (row n, column r)
KNOWN_COUNTS: tuple[tuple[int, ...], ...] = (
    (1,),
    (1, 1),
    (1, 2, 1),
    (1, 3, 3, 1),
    (1, 4, 7, 4, 1),
    (1, 5, 13, 13, 5, 1),
    (1, 6, 23, 38, 23, 6, 1),
    (1, 7, 37, 108, 108, 37, 7, 1),
    (1, 8, 58, 325, 940, 325, 58, 8, 1),
)


def extensions(matroid: Matroid) -> Iterator[Matroid]:
    """All single-element extensions of the same rank, one for each modular cut.

    A modular cut is determined by the hyperplanes it contains; these form a linear subclass: for every
    corank-two flat, either all, at most one, of the hyperplanes above it are chosen.
    """
    n, r = matroid.ground, matroid.rank
    if r == 0:
        yield Matroid(n + 1, matroid.bases, check=False)
        return
    flats: list[set[int]] = [set() for _ in range(r + 1)]
    for x in range(1 << n):
        c = matroid.closure(x)
        flats[matroid.rank_of(x)].add(c)
    hyperplanes = sorted(flats[r - 1])
    lines = []
    if r >= 2:
        for f in flats[r - 2]:
            above = [i for i, h in enumerate(hyperplanes) if h & f == f]
            if len(above) >= 3:
                lines.append(above)
    at: list[list[int]] = [[] for _ in hyperplanes]
    for i, line in enumerate(lines):
        for h in line:
            at[h].append(i)
    chosen = [0] * len(lines)
    refused = [0] * len(lines)
    pick: list[int] = []

    def search(h: int) -> Iterator[frozenset[int]]:
        if h == len(hyperplanes):
            yield frozenset(hyperplanes[i] for i in pick)
            return
        for table, take in ((refused, False), (chosen, True)):
            for i in at[h]:
                table[i] += 1
            if take:
                pick.append(h)
            if all(chosen[i] < 2 or not refused[i] for i in at[h]):
                yield from search(h + 1)
            if take:
                pick.pop()
            for i in at[h]:
                table[i] -= 1

    new = 1 << n
    independent = [x for x in range(1 << n) if x.bit_count() == r - 1 and matroid.is_independent(x)]
    span = {x: matroid.closure(x) for x in independent}
    for cut in search(0):
        yield Matroid(n + 1, matroid.bases | {x | new for x in independent if span[x] not in cut}, check=False)


@cache
def matroids(n: int, r: int) -> tuple[Matroid, ...]:
    """All matroids of rank r on n elements up to isomorphism.  Practical for n <= 8."""
    if not 0 <= r <= n:
        return ()
    if n == 0:
        return (Matroid(0, [0]),)
    if 2 * r > n:
        return tuple(m.dual() for m in matroids(n, n - r))
    found: dict[bytes, Matroid] = {}
    for m in matroids(n - 1, r - 1):
        with_coloop = Matroid(n, (b | 1 << (n - 1) for b in m.bases), check=False)
        found.setdefault(with_coloop.canonical_form(), with_coloop)
    for m in matroids(n - 1, r):
        for e in extensions(m):
            found.setdefault(e.canonical_form(), e)
    return tuple(found[k] for k in sorted(found))
