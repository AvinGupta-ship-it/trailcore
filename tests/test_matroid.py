import random
from itertools import combinations

import pytest

from trailcore import Matroid, NotAMatroid, named
from trailcore.bits import mask, members, pairings, transversals
from trailcore.catalogue import KNOWN_COUNTS, matroids
from trailcore.status import components, has_minor


def random_matroid(rng: random.Random, n: int, r: int, p: int = 3) -> Matroid:
    while True:
        m = Matroid.linear([[rng.randrange(p) for _ in range(r)] for _ in range(n)], p)
        if m.rank == r:
            return m


def test_pairings_and_transversals():
    assert [len(pairings(n)) for n in (0, 2, 4, 6, 8, 10)] == [1, 1, 3, 15, 105, 945]
    ts = transversals(((0, 3), (1, 2)))
    assert sorted(ts) == sorted(map(mask, [(0, 1), (0, 2), (3, 1), (3, 2)]))


def test_invalid_input_has_a_witness():
    with pytest.raises(NotAMatroid) as info:
        Matroid.from_bases(4, [(0, 1), (2, 3)])
    a, b, p = info.value.witness
    assert {tuple(members(a)), tuple(members(b))} == {(0, 1), (2, 3)} and p in members(a)
    with pytest.raises(NotAMatroid):
        Matroid(3, [])
    with pytest.raises(NotAMatroid):
        Matroid.from_bases(3, [(0,), (1, 2)])
    with pytest.raises(NotAMatroid):
        Matroid.sparse_paving(6, 3, [(0, 1, 2), (0, 1, 3)])


def test_rank_function_against_definition(rng):
    for _ in range(20):
        m = random_matroid(rng, 7, 3)
        for x in range(1 << 7):
            assert m.rank_of(x) == max((x & b).bit_count() for b in m.bases)


def test_minor_against_definition(rng):
    for _ in range(20):
        m = random_matroid(rng, 7, 4)
        z, d = 1 << rng.randrange(3), 1 << rng.randrange(3, 7)
        keep = [e for e in range(7) if not (z | d) >> e & 1]
        minor = m.minor(contract=z, delete=d)
        for x in range(1 << 5):
            y = mask(keep[i] for i in members(x))
            assert minor.rank_of(x) == m.rank_of(y | z) - m.rank_of(z)


def test_duality(rng):
    for _ in range(20):
        m = random_matroid(rng, 8, 3)
        assert m.dual().dual() == m
        e = rng.randrange(8)
        assert m.minor(delete=[e]).dual() == m.dual().minor(contract=[e])


def test_canonical_form_is_invariant_and_separates(rng):
    for m in (named("X10"), named("J"), named("B7"), Matroid.uniform(5, 10), random_matroid(rng, 9, 4)):
        for _ in range(3):
            order = list(range(m.ground))
            rng.shuffle(order)
            assert m.relabel(order).is_isomorphic(m)
    names = [f"B{i}" for i in range(1, 12)] + ["F1", "F2", "F3", "F4", "X10"]
    assert len({named(x).canonical_form() for x in names}) == len(names)


def test_enumeration_matches_published_counts():
    for n in range(8):
        assert tuple(len(matroids(n, r)) for r in range(n + 1)) == KNOWN_COUNTS[n]


def test_named_matroids():
    assert named("M(K4)").dual().is_isomorphic(named("M(K4)"))
    assert named("J").dual().is_isomorphic(named("J"))
    assert has_minor(named("Fano"), named("M(K4)"))
    assert not has_minor(named("J"), named("M(K4)"))
    assert not has_minor(named("X10"), named("M(K4)"))


def test_components():
    m = Matroid.uniform(1, 2).direct_sum(named("M(K4)")).direct_sum(Matroid.uniform(1, 1))
    assert sorted(components(m)) == sorted([0b11, 0b11111100, 1 << 8])
    assert named("X10").is_connected()
    assert not m.is_connected()


def test_principal_extension_is_a_matroid(rng):
    for _ in range(10):
        m = random_matroid(rng, 6, 3)
        s = [e for e in range(6) if rng.random() < 0.5]
        ext = m.principal_extension(s)
        Matroid(7, ext.bases)
        assert ext.minor(delete=[6]) == m
        assert ext.rank_of([*s, 6]) == m.rank_of(s)
        # a flat F absorbs the new element exactly when it contains s
        for k in range(4):
            for f in combinations(range(6), k):
                x = mask(f)
                if m.closure(x) == x:
                    absorbed = ext.rank_of(x | 1 << 6) == ext.rank_of(x)
                    assert absorbed == (mask(s) & ~x == 0)
