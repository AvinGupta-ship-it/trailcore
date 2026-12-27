"""Canonical forms of set families under permutations of the ground set.

The search refines an ordered partition of the ground set by degree invariants, individualises
elements of the first cell of size at least two, and returns the least relabelled family over all
leaves.  Elements exchanged by a transposition that preserves the family are equivalent, so one
representative of each such class is enough at every branching.
"""

from __future__ import annotations

from collections.abc import Collection

Cells = list[list[int]]


def _twins(n: int, family: frozenset[int]) -> list[int]:
    rep = list(range(n))
    for i in range(n):
        if rep[i] != i:
            continue
        for j in range(i + 1, n):
            if rep[j] != j:
                continue
            a, b = 1 << i, 1 << j
            if all((x & a != 0) == (x & b != 0) or x ^ a ^ b in family for x in family):
                rep[j] = i
    return rep


def _refine(cells: Cells, family: list[int]) -> Cells:
    while True:
        masks = [sum(1 << e for e in cell) for cell in cells]
        signature: dict[int, dict[tuple[int, ...], int]] = {e: {} for cell in cells for e in cell}
        for x in family:
            profile = tuple((x & m).bit_count() for m in masks)
            for e, sig in signature.items():
                if x >> e & 1:
                    sig[profile] = sig.get(profile, 0) + 1
        out: Cells = []
        for cell in cells:
            groups: dict[tuple[tuple[tuple[int, ...], int], ...], list[int]] = {}
            for e in cell:
                groups.setdefault(tuple(sorted(signature[e].items())), []).append(e)
            out.extend(groups[key] for key in sorted(groups))
        if len(out) == len(cells):
            return out
        cells = out


def canonical_family(n: int, family: Collection[int]) -> bytes:
    """Canonical form of a family of subsets of {0, ..., n-1}."""
    fam = frozenset(family)
    ordered = sorted(fam)
    twin = _twins(n, fam)
    best: list[int] | None = None

    def leaf(cells: Cells) -> list[int]:
        position = {cell[0]: i for i, cell in enumerate(cells)}
        image = []
        for x in ordered:
            y = 0
            while x:
                low = x & -x
                x ^= low
                y |= 1 << position[low.bit_length() - 1]
            image.append(y)
        image.sort()
        return image

    def search(cells: Cells) -> None:
        nonlocal best
        cells = _refine(cells, ordered)
        target = next((i for i, c in enumerate(cells) if len(c) > 1), None)
        if target is None:
            image = leaf(cells)
            if best is None or image < best:
                best = image
            return
        used = set()
        for e in cells[target]:
            if twin[e] in used:
                continue
            used.add(twin[e])
            rest = [f for f in cells[target] if f != e]
            search([*cells[:target], [e], rest, *cells[target + 1 :]])

    search([list(range(n))] if n else [])
    width = max(1, (n + 7) // 8)
    head = bytes([n]) + len(ordered).to_bytes(4, "big")
    return head + b"".join(x.to_bytes(width, "big") for x in (best or []))
