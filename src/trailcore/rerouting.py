"""Rerouting systems: a criterion for the Koenig property that contains trail cores.

Let C be a complement-closed family of r-subsets of a 2r-set.  A *word* at X in C is a sequence
(p1, q1), ..., (pm, qm) with distinct p's in X and distinct q's outside X.  It describes a trail that
passes a node m times, entering at p_i and leaving at q_i; the exchange of all its ports changes X into
X - {p's} + {q's}.  A *shortcut* of the word is

    (p1, q_a), (p_{a+1}, q_b), (p_{b+1}, q_c), ..., (p_{z+1}, qm)      with a < b < ... < z < m

and fewer than m pairs: the trail skips the pieces between the chosen passes.  Two families are computed.

* W(X), the *tame* words: all words obtained by deleting one pass are tame, and the exchange leads to C
  or some shortcut is tame.
* E(X), the *extendable* words: tame words of length r, and shorter tame words s such that for every
  unused p there is an unused q with s(p, q) extendable.

C is a rerouting system if the empty word is extendable at every X in C.  Then every gluing of relations
that contain rerouting systems has a proper colouring (Theorem 13 of the theory).  Enlarging C only helps
the members already present, so every relation has a largest rerouting system, found by deletion.
"""

from __future__ import annotations

from collections.abc import Collection, Sequence
from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations

from .bits import members
from .blocks import Relation
from .errors import NoTrail
from .gluing import Gluing, Port

Word = tuple[tuple[int, int], ...]


def shortcuts(word: Word) -> list[Word]:
    """All shortcuts of a word."""
    m = len(word)
    out: list[Word] = []

    def extend(entry: int, done: Word) -> None:
        if len(done) + 1 < m:
            out.append((*done, (word[entry][0], word[m - 1][1])))
        for leave in range(entry, m - 1):
            extend(leave + 1, (*done, (word[entry][0], word[leave][1])))

    extend(0, ())
    return out


@dataclass(frozen=True)
class _Table:
    """Words on r entries and r exits with their deletions, shortcuts and extensions as indices."""

    words: tuple[Word, ...]
    index: dict[Word, int]
    deletions: tuple[tuple[int, ...], ...]
    shortcuts: tuple[tuple[int, ...], ...]
    extensions: tuple[tuple[tuple[int, ...], ...], ...]


@lru_cache(maxsize=8)
def _table(r: int) -> _Table:
    words: list[Word] = []
    for m in range(r + 1):
        for ps in permutations(range(r), m):
            words.extend(tuple(zip(ps, qs, strict=True)) for qs in permutations(range(r), m))
    index = {w: i for i, w in enumerate(words)}
    deletions = tuple(tuple(index[w[:i] + w[i + 1 :]] for i in range(len(w))) for w in words)
    short = tuple(tuple(index[s] for s in shortcuts(w)) if len(w) > 1 else () for w in words)
    extensions = []
    for w in words:
        used_p, used_q = {p for p, _ in w}, {q for _, q in w}
        extensions.append(
            tuple(tuple(index[(*w, (p, q))] for q in range(r) if q not in used_q) for p in range(r) if p not in used_p)
        )
    return _Table(tuple(words), index, deletions, short, tuple(extensions))


def tame_and_extendable(family: Collection[int], x: int, n: int) -> tuple[bytearray, bytearray]:
    """Indicator vectors of the tame and of the extendable words at ``x``, indexed as in the word table."""
    table = _table(n // 2)
    inside, outside = members(x), members(((1 << n) - 1) ^ x)
    size = len(table.words)
    image = [x] * size
    tame = bytearray(size)
    for i, w in enumerate(table.words):  # increasing length: deletions and shortcuts come first
        if w:
            p, q = w[-1]
            image[i] = image[table.deletions[i][-1]] ^ 1 << inside[p] ^ 1 << outside[q]
            if not all(tame[j] for j in table.deletions[i]):
                continue
        if image[i] in family or any(tame[j] for j in table.shortcuts[i]):
            tame[i] = 1
    extendable = bytearray(size)
    for i in range(size - 1, -1, -1):
        if tame[i] and all(any(extendable[j] for j in options) for options in table.extensions[i]):
            extendable[i] = 1
    return tame, extendable


def largest_rerouting_system(relation: Collection[int], n: int) -> Relation | None:
    """The largest rerouting system contained in a relation, or None if there is none."""
    full = (1 << n) - 1
    family = {x for x in relation if full ^ x in relation}
    while family:
        failing = {x for x in family if not tame_and_extendable(family, x, n)[1][0]}
        if not failing:
            return frozenset(family)
        family -= failing | {full ^ x for x in failing}
    return None


class ReroutingSystem:
    """A rerouting system with the word families needed by the colouring algorithm."""

    def __init__(self, family: Collection[int], n: int) -> None:
        self.family = frozenset(family)
        self.ports = n
        self._words: dict[int, tuple[bytearray, bytearray]] = {}
        full = (1 << n) - 1
        if not self.family or any(full ^ x not in self.family for x in self.family):
            raise ValueError("the family is nonempty and closed under complement")

    def _at(self, x: int) -> tuple[bytearray, bytearray]:
        if x not in self._words:
            self._words[x] = tame_and_extendable(self.family, x, self.ports)
            if not self._words[x][1][0]:
                raise NoTrail("the family is not a rerouting system")
        return self._words[x]

    def _local(self, x: int, word: Sequence[tuple[int, int]]) -> int:
        inside, outside = members(x), members(((1 << self.ports) - 1) ^ x)
        code = tuple((inside.index(p), outside.index(q)) for p, q in word)
        return _table(self.ports // 2).index[code]

    def exit(self, x: int, word: Sequence[tuple[int, int]], p: int) -> int:
        """An exit q for the entry p that keeps the word extendable."""
        extendable = self._at(x)[1]
        used = {q for _, q in word}
        for q in range(self.ports):
            if not x >> q & 1 and q not in used and extendable[self._local(x, (*word, (p, q)))]:
                return q
        raise AssertionError("an extendable word has an exit for every entry")

    def repair(self, x: int, word: Word) -> list[int] | None:
        """None if the exchange stays in the family; otherwise the exits used by a tame shortcut.

        The value [a, b, ..., m-1] means: enter at pass 0 and leave at a, enter at a+1 and leave at b, ...
        """
        y = x
        for p, q in word:
            y ^= 1 << p ^ 1 << q
        if y in self.family:
            return None
        tame = self._at(x)[0]
        m = len(word)

        def extend(entry: int, exits: list[int]) -> list[int] | None:
            if len(exits) + 1 < m:
                plan = [*exits, m - 1]
                starts = [0, *(e + 1 for e in exits)]
                short = [(word[s][0], word[e][1]) for s, e in zip(starts, plan, strict=True)]
                if tame[self._local(x, short)]:
                    return plan
            for leave in range(entry, m - 1):
                found = extend(leave + 1, [*exits, leave])
                if found is not None:
                    return found
            return None

        plan = extend(0, [])
        if plan is None:
            raise AssertionError("a tame word leaves the family and has no tame shortcut")
        return plan


def colour_by_rerouting(gluing: Gluing, systems: Sequence[ReroutingSystem]) -> list[int]:
    """Proper colouring of a gluing whose relations contain the given rerouting systems."""
    for system, rel in zip(systems, gluing.relations, strict=True):
        if not system.family <= rel:
            raise ValueError("a system is not contained in its relation")
    red = [min(s.family) for s in systems]
    full = [(1 << n) - 1 for n in gluing.sizes]
    mate: dict[Port, Port] = {}
    for a, b in gluing.links:
        colour_a = red[a[0]] >> a[1] & 1
        if colour_a == red[b[0]] >> b[1] & 1:
            if not colour_a:
                red = [f ^ x for f, x in zip(full, red, strict=True)]
            trail: list[tuple[int, int, int]] = []  # node, entry, exit
            words: dict[int, list[tuple[int, int]]] = {}
            port: Port | None = a
            while port is not None:
                v, p = port
                word = words.setdefault(v, [])
                q = systems[v].exit(red[v], word, p)
                word.append((p, q))
                trail.append((v, p, q))
                port = mate.get((v, q))
            trail = _reroute(trail, red, systems)
            for v, p, q in trail:
                red[v] ^= 1 << p ^ 1 << q
        mate[a] = b
        mate[b] = a
    return red


def _reroute(
    trail: list[tuple[int, int, int]], red: Sequence[int], systems: Sequence[ReroutingSystem]
) -> list[tuple[int, int, int]]:
    while True:
        passes: dict[int, list[int]] = {}
        for i, (v, _, _) in enumerate(trail):
            passes.setdefault(v, []).append(i)
        for v, at in passes.items():
            plan = systems[v].repair(red[v], tuple((trail[i][1], trail[i][2]) for i in at))
            if plan is None:
                continue
            # keep the start, the piece after every chosen exit up to the next entry, and the end
            new = trail[: at[0]]
            entry = 0
            for leave in plan:
                new.append((v, trail[at[entry]][1], trail[at[leave]][2]))
                stop = at[leave + 1] if leave + 1 < len(at) else len(trail)
                new.extend(trail[at[leave] + 1 : stop])
                entry = leave + 1
            if len(new) >= len(trail):
                raise AssertionError("a shortcut did not shorten the trail")
            trail = new
            break
        else:
            return trail
