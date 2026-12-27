"""Blocks, valid splits, pairings and orderability properties.

A block is a matroid whose ground set is the disjoint union of two bases.  A valid split is a basis
with a basis complement.  A family of valid splits is always handled as a frozenset of bitmasks that is
closed under complement; it is called a relation when the matroid it came from does not matter.
"""

from __future__ import annotations

from collections.abc import Collection, Iterator
from functools import cache
from itertools import combinations, permutations

from .bits import Pairing, mask, members, pairings, transversals
from .canonical import canonical_family
from .errors import NotABlock
from .matroid import Matroid

Relation = frozenset[int]


def valid_splits(block: Matroid) -> Relation:
    """Bases of ``block`` whose complement is a basis."""
    if block.ground != 2 * block.rank:
        raise NotABlock(f"{block.ground} elements and rank {block.rank}")
    full = (1 << block.ground) - 1
    out = frozenset(b for b in block.bases if full ^ b in block.bases)
    if not out:
        raise NotABlock("no two disjoint bases")
    return out


@cache
def _transversal_table(n: int) -> tuple[tuple[Pairing, tuple[int, ...]], ...]:
    # one transversal of every complementary pair: relations are closed under complement
    return tuple((p, tuple(t for t in transversals(p) if t & 1)) for p in pairings(n))


def cube_pairing(relation: Collection[int], n: int) -> Pairing | None:
    """A pairing all of whose transversals lie in the relation, or None if there is none."""
    rel = relation if isinstance(relation, frozenset | set) else frozenset(relation)
    for p, ts in _transversal_table(n):
        if all(t in rel for t in ts):
            return p
    return None


def empty_pairing(relation: Collection[int], n: int) -> Pairing | None:
    """A pairing none of whose transversals lies in the relation, or None if there is none."""
    rel = relation if isinstance(relation, frozenset | set) else frozenset(relation)
    for p, ts in _transversal_table(n):
        if not any(t in rel for t in ts):
            return p
    return None


def reducing_pairing(block: Matroid) -> Pairing | None:
    """A universally valid pairing of a block, or None after checking all pairings."""
    return cube_pairing(valid_splits(block), block.ground)


def invalid_pairing(block: Matroid) -> Pairing | None:
    """A universally invalid pairing of a block, or None after checking all pairings."""
    return empty_pairing(valid_splits(block), block.ground)


def labelled_block_minors(matroid: Matroid) -> Iterator[tuple[int, int]]:
    """Pairs (Z, S) such that (M / Z) | S is a block minor; Z is the intersection of two bases."""
    seen = set()
    bases = sorted(matroid.bases)
    for a, b in combinations(bases, 2):
        key = (a & b, a ^ b)
        if key not in seen:
            seen.add(key)
            yield key


def block_minors(matroid: Matroid, up_to_isomorphism: bool = True) -> Iterator[Matroid]:
    """All block minors of rank at least one."""
    seen: set[bytes] = set()
    full = (1 << matroid.ground) - 1
    for z, s in labelled_block_minors(matroid):
        block = matroid.minor(contract=z, delete=full ^ z ^ s)
        if up_to_isomorphism:
            key = block.canonical_form()
            if key in seen:
                continue
            seen.add(key)
        yield block


def is_sbro(matroid: Matroid) -> bool:
    """Strong base reorderability: every block minor has a universally valid pairing."""
    return all(reducing_pairing(b) is not None for b in block_minors(matroid))


def _exchange_bijection(left: list[int], right: list[int], ok: set[tuple[int, int]]) -> bool:
    match: dict[int, int] = {}

    def augment(x: int, seen: set[int]) -> bool:
        for y in right:
            if (x, y) in ok and y not in seen:
                seen.add(y)
                if y not in match or augment(match[y], seen):
                    match[y] = x
                    return True
        return False

    return all(augment(x, set()) for x in left)


def is_base_orderable(matroid: Matroid) -> bool:
    """Every two bases have a bijection all of whose single exchanges are symmetric."""
    family = matroid.bases
    for a, b in combinations(sorted(family), 2):
        left, right = members(a & ~b), members(b & ~a)
        ok = {(x, y) for x in left for y in right if a ^ 1 << x ^ 1 << y in family and b ^ 1 << x ^ 1 << y in family}
        if not _exchange_bijection(left, right, ok):
            return False
    return True


def is_strongly_base_orderable(matroid: Matroid) -> bool:
    """Every two bases have a bijection all of whose multiple exchanges are symmetric."""
    family = matroid.bases
    for a, b in combinations(sorted(family), 2):
        left, right = members(a & ~b), members(b & ~a)

        def works(image: tuple[int, ...], a: int = a, b: int = b, left: list[int] = left) -> bool:
            for k in range(1, len(left)):
                for idx in combinations(range(len(left)), k):
                    d = mask(left[i] for i in idx) | mask(image[i] for i in idx)
                    if a ^ d not in family or b ^ d not in family:
                        return False
            return True

        if not any(works(p) for p in permutations(right)):
            return False
    return True


def contract_link(relation: Collection[int], n: int, a: int, b: int) -> Relation:
    """Relation on the other ports after linking ports a and b (they receive different colours)."""
    keep = [i for i in range(n) if i not in (a, b)]
    out = set()
    for x in relation:
        if (x >> a ^ x >> b) & 1:
            out.add(sum((x >> p & 1) << i for i, p in enumerate(keep)))
    return frozenset(out)


def relation_form(relation: Collection[int], n: int) -> bytes:
    """Canonical form of a relation."""
    return canonical_family(n, relation)
