"""Matroids given by their bases."""

from __future__ import annotations

from collections.abc import Collection, Iterable
from functools import cached_property
from itertools import combinations

from .bits import compress, mask, members, subsets_of_size
from .canonical import canonical_family
from .errors import NotAMatroid


def exchange_violation(bases: Collection[int]) -> tuple[int, int, int] | None:
    """A triple (A, B, p) with p in A - B and no exchange into B, or None."""
    family = set(bases)
    for a in family:
        for b in family:
            d = a & ~b
            while d:
                p = d & -d
                d ^= p
                c = b & ~a
                while c:
                    q = c & -c
                    c ^= q
                    if a ^ p | q in family:
                        break
                else:
                    return a, b, p.bit_length() - 1
    return None


class Matroid:
    """A matroid on {0, ..., ground-1} stored as the set of its bases (bitmasks)."""

    __slots__ = ("__dict__", "bases", "ground", "rank")

    def __init__(self, ground: int, bases: Iterable[int], check: bool = True) -> None:
        family = frozenset(bases)
        if not family:
            raise NotAMatroid("a matroid has at least one basis")
        sizes = {b.bit_count() for b in family}
        if len(sizes) != 1:
            raise NotAMatroid("bases of different sizes", sorted(sizes))
        if max(family) >> ground:
            raise NotAMatroid("basis outside the ground set")
        if check:
            bad = exchange_violation(family)
            if bad is not None:
                raise NotAMatroid("basis exchange fails", bad)
        self.ground = ground
        self.rank = sizes.pop()
        self.bases = family

    # ---- constructors ---------------------------------------------------------

    @classmethod
    def from_bases(cls, n: int, bases: Iterable[Collection[int]]) -> Matroid:
        """Matroid from bases given as collections of elements."""
        return cls(n, (mask(b) for b in bases))

    @classmethod
    def uniform(cls, r: int, n: int) -> Matroid:
        """The uniform matroid U(r, n)."""
        return cls(n, subsets_of_size(n, r), check=False)

    @classmethod
    def sparse_paving(cls, n: int, r: int, circuit_hyperplanes: Iterable[Collection[int]]) -> Matroid:
        """All r-subsets are bases except the listed ones, which pairwise share at most r-2 elements."""
        hyper = {mask(h) for h in circuit_hyperplanes}
        for h in hyper:
            if h.bit_count() != r:
                raise NotAMatroid("circuit-hyperplane of wrong size", members(h))
        for g, h in combinations(hyper, 2):
            if (g & h).bit_count() > r - 2:
                raise NotAMatroid("circuit-hyperplanes too close", (members(g), members(h)))
        return cls(n, (b for b in subsets_of_size(n, r) if b not in hyper), check=False)

    @classmethod
    def linear(cls, columns: Iterable[Collection[int]], p: int) -> Matroid:
        """Column matroid of a matrix over GF(p), p prime."""
        cols = [tuple(x % p for x in c) for c in columns]
        n = len(cols)

        def rank_of(idx: Iterable[int]) -> int:
            rows = [list(cols[i]) for i in idx]
            rk = 0
            width = len(rows[0]) if rows else 0
            for c in range(width):
                piv = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
                if piv is None:
                    continue
                rows[rk], rows[piv] = rows[piv], rows[rk]
                inv = pow(rows[rk][c], -1, p)
                rows[rk] = [x * inv % p for x in rows[rk]]
                for i in range(len(rows)):
                    if i != rk and rows[i][c]:
                        f = rows[i][c]
                        rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk], strict=True)]
                rk += 1
            return rk

        r = rank_of(range(n))
        return cls(n, (mask(c) for c in combinations(range(n), r) if rank_of(c) == r), check=False)

    @classmethod
    def graphic(cls, edges: Iterable[tuple[int, int]]) -> Matroid:
        """Cycle matroid of a graph given by its edge list."""
        edge_list = list(edges)
        vertices = sorted({v for e in edge_list for v in e})
        index = {v: i for i, v in enumerate(vertices)}
        columns = []
        for u, v in edge_list:
            column = [0] * len(vertices)
            if u != v:
                column[index[u]] = 1
                column[index[v]] = 1
            columns.append(column)
        return cls.linear(columns, 2)

    # ---- rank function --------------------------------------------------------

    @cached_property
    def _rank_table(self) -> bytearray:
        table = bytearray(1 << self.ground)
        for b in self.bases:
            table[b] = self.rank
        full = 1 << self.ground
        # independent subsets of bases
        independent = set(self.bases)
        layer = set(self.bases)
        while layer:
            below = set()
            for x in layer:
                y = x
                while y:
                    low = y & -y
                    y ^= low
                    below.add(x ^ low)
            for x in below:
                table[x] = x.bit_count()
            independent |= below
            layer = below if below != {0} else set()
        for x in range(1, full):
            if x in independent:
                continue
            best = 0
            y = x
            while y:
                low = y & -y
                y ^= low
                value = table[x ^ low]
                if value > best:
                    best = value
            table[x] = best
        return table

    def rank_of(self, x: int | Collection[int]) -> int:
        """Rank of a set given as a bitmask or a collection."""
        return self._rank_table[x if isinstance(x, int) else mask(x)]

    def is_independent(self, x: int) -> bool:
        """True if the set with bitmask ``x`` is independent."""
        return self._rank_table[x] == x.bit_count()

    def closure(self, x: int) -> int:
        """Closure of ``x``."""
        rk = self._rank_table[x]
        out = x
        for e in range(self.ground):
            if self._rank_table[x | 1 << e] == rk:
                out |= 1 << e
        return out

    @cached_property
    def loops(self) -> int:
        """Bitmask of the loops."""
        return self.closure(0)

    def circuit_through(self, s: int, t: int) -> int | None:
        """A circuit containing both elements, or None."""
        table = self._rank_table
        both = 1 << s | 1 << t
        for size in range(2, self.rank + 2):
            for x in subsets_of_size(self.ground, size):
                if x & both == both and table[x] == size - 1:
                    y = x
                    while y:
                        low = y & -y
                        y ^= low
                        if table[x ^ low] != size - 1:
                            break
                    else:
                        return x
        return None

    def is_connected(self) -> bool:
        """True if no proper nonempty set is a separator."""
        full = (1 << self.ground) - 1
        table = self._rank_table
        return all(table[x] + table[full ^ x] > self.rank for x in range(1, full, 2) if x != full)

    # ---- operations -----------------------------------------------------------

    def dual(self) -> Matroid:
        """The dual matroid."""
        full = (1 << self.ground) - 1
        return Matroid(self.ground, (full ^ b for b in self.bases), check=False)

    def minor(self, contract: int | Collection[int] = 0, delete: int | Collection[int] = 0) -> Matroid:
        """M / contract \\ delete, with the remaining elements relabelled in increasing order."""
        z = contract if isinstance(contract, int) else mask(contract)
        d = delete if isinstance(delete, int) else mask(delete)
        if z & d:
            raise ValueError("contracted and deleted sets intersect")
        keep = [e for e in range(self.ground) if not (z | d) >> e & 1]
        rest = mask(keep)
        table = self._rank_table
        rz = table[z]
        target = table[z | rest] - rz
        out = []
        for x in subsets_of_size(len(keep), target):
            y = mask(keep[i] for i in members(x))
            if table[z | y] - rz == target:
                out.append(x)
        return Matroid(len(keep), out, check=False)

    def direct_sum(self, other: Matroid) -> Matroid:
        """Direct sum; the elements of ``other`` are shifted by ``self.ground``."""
        n = self.ground
        return Matroid(n + other.ground, (a | b << n for a in self.bases for b in other.bases), check=False)

    def principal_extension(self, x: int | Collection[int]) -> Matroid:
        """Add one element freely to the flat spanned by ``x``."""
        s = self.closure(x if isinstance(x, int) else mask(x))
        table = self._rank_table
        new = 1 << self.ground
        out = set(self.bases)
        for y in subsets_of_size(self.ground, self.rank - 1):
            if table[y] == self.rank - 1 and table[y | s] == self.rank:
                out.add(y | new)
        return Matroid(self.ground + 1, out, check=False)

    def relabel(self, order: Collection[int]) -> Matroid:
        """Element ``order[i]`` of this matroid becomes element i."""
        positions = list(order)
        return Matroid(self.ground, (compress(b, positions) for b in self.bases), check=False)

    # ---- comparison -----------------------------------------------------------

    @cached_property
    def _canonical(self) -> bytes:
        return canonical_family(self.ground, self.bases)

    def canonical_form(self) -> bytes:
        """Equal for two matroids if and only if they are isomorphic."""
        return self._canonical

    def is_isomorphic(self, other: Matroid) -> bool:
        """Isomorphism test through canonical forms."""
        return (
            self.ground == other.ground
            and self.rank == other.rank
            and len(self.bases) == len(other.bases)
            and self._canonical == other._canonical
        )

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Matroid) and self.ground == other.ground and self.bases == other.bases

    def __hash__(self) -> int:
        return hash((self.ground, self.bases))

    def __repr__(self) -> str:
        return f"Matroid(ground={self.ground}, rank={self.rank}, bases={len(self.bases)})"

    def basis_lists(self) -> list[list[int]]:
        """Bases as sorted lists, in lexicographic order."""
        return sorted(members(b) for b in self.bases)
