import json
from itertools import combinations, permutations
from pathlib import Path

import pytest

from trailcore import (
    Matroid,
    NotABlock,
    block_minors,
    invalid_pairing,
    is_base_orderable,
    is_sbro,
    is_strongly_base_orderable,
    named,
    reducing_pairing,
    valid_splits,
)
from trailcore.bits import mask, members, subsets_of_size, transversals
from trailcore.blocks import contract_link, cube_pairing, relation_form
from trailcore.catalogue import matroids
from trailcore.named import CRITICAL, FAILURES, SELF_DUAL, x10_core

ROOT = Path(__file__).resolve().parent.parent


def test_valid_splits():
    assert len(valid_splits(named("M(K4)"))) == 12
    assert len(valid_splits(named("J"))) == 36
    assert len(valid_splits(named("X10"))) == 224
    with pytest.raises(NotABlock):
        valid_splits(Matroid.uniform(2, 5))
    with pytest.raises(NotABlock):
        valid_splits(Matroid.from_bases(4, [(0, 1), (0, 2), (0, 3)]))


def test_blocks_of_small_rank():
    counts, irreducible = [], []
    for r in (1, 2, 3):
        blocks = []
        for m in matroids(2 * r, r):
            try:
                valid_splits(m)
            except NotABlock:
                continue
            blocks.append(m)
        counts.append(len(blocks))
        irreducible += [m for m in blocks if reducing_pairing(m) is None]
    assert counts == [1, 3, 17]
    assert len(irreducible) == 1 and irreducible[0].is_isomorphic(named("M(K4)"))


def test_pairings_of_named_blocks():
    for name in ("M(K4)", "J", *FAILURES):
        m = named(name)
        splits = valid_splits(m)
        assert reducing_pairing(m) is None
        pairing = invalid_pairing(m)
        assert pairing is not None and not any(t in splits for t in transversals(pairing))
    for name in ("X10", *CRITICAL):
        assert reducing_pairing(named(name)) is None and invalid_pairing(named(name)) is None


def test_self_dual_matroids_without_universally_valid_pairing():
    affine, sum_with_circuit, d168, d182 = map(named, SELF_DUAL)
    for m in (affine, sum_with_circuit, d168, d182):
        assert valid_splits(m) == m.bases and reducing_pairing(m) is None
        assert any(n.is_isomorphic(named("M(K4)")) for n in block_minors(m))
    assert affine.is_isomorphic(Matroid.linear([[1, i & 1, i >> 1 & 1, i >> 2 & 1] for i in range(8)], 2))
    assert [len(m.bases) for m in (affine, sum_with_circuit, d168, d182)] == [56, 112, 168, 182]
    legs = [1 << i | 1 << i + 5 for i in range(5)]
    for x in subsets_of_size(10, 5):
        pairs = sum(x & leg == leg for leg in legs)
        assert (x in d182.bases) == (pairs == 1 or (pairs == 0 and (x & 31).bit_count() not in (1, 4)))
    assert Matroid(10, x10_core()).is_isomorphic(d168)


def test_list_of_critical_blocks():
    """Computation 12.1: the stored matroids have the stated relations, and the list is closed under duality."""
    rows = json.loads((ROOT / "data" / "critical_blocks.json").read_text(encoding="utf-8"))["matroids"]
    relations = {name: relation_form(valid_splits(named(name)), 10) for name in CRITICAL}
    listed = {}
    for row in rows:
        missing = {mask(b) for b in row["nonbases"]}
        m = Matroid(10, (x for x in subsets_of_size(10, 5) if x not in missing))
        assert relation_form(valid_splits(m), 10) == relations[row["relation"]]
        assert is_base_orderable(m) == row["base_orderable"] == (int(row["relation"][1:]) > 4)
        listed[m.canonical_form()] = m
    assert len(listed) == len(rows) == 37
    assert all(m.dual().canonical_form() in listed for m in listed.values())
    assert all(named(name).canonical_form() in listed for name in CRITICAL)


def test_orderability_hierarchy():
    for r in (2, 3):
        for m in matroids(2 * r, r):
            sbo, bo, sbro = is_strongly_base_orderable(m), is_base_orderable(m), is_sbro(m)
            assert not sbo or (bo and sbro)
            assert bo == sbro == sbo  # they agree in rank at most three on six elements
    assert is_base_orderable(named("X10")) and not is_sbro(named("X10"))
    orderable = [name for name in CRITICAL if is_base_orderable(named(name))]
    assert orderable == [f"B{i}" for i in range(5, 13)]


def test_sbro_is_closed_under_duality_and_minors():
    for m in matroids(7, 3)[::7]:
        value = is_sbro(m)
        assert is_sbro(m.dual()) == value
        if value:
            assert all(is_sbro(m.minor(delete=[e])) and is_sbro(m.minor(contract=[e])) for e in range(7))


def test_proper_block_minors_of_critical_matroids_are_reducible():
    for name in ("B1", "B11", "F1"):
        for block in block_minors(named(name)):
            assert block.rank == 5 or reducing_pairing(block) is not None


def test_contract_link():
    splits = valid_splits(named("M(K4)"))
    for a, b in combinations(range(6), 2):
        rest = contract_link(splits, 6, a, b)
        assert all(x.bit_count() == 2 and 15 ^ x in rest for x in rest)
    cube = frozenset(transversals(((0, 1), (2, 3), (4, 5))))
    assert cube_pairing(contract_link(cube, 6, 1, 2), 4) is not None
    assert members(min(contract_link(cube, 6, 0, 1))) == [0, 2]


def test_b11_is_the_k5_matroid():
    edges = list(combinations(range(5), 2))
    index = {e: i for i, e in enumerate(edges)}
    stars = [mask(i for i, e in enumerate(edges) if v in e) for v in range(5)]

    def cycle(p):
        return mask(index[min(p[i], p[(i + 1) % 5]), max(p[i], p[(i + 1) % 5])] for i in range(5))

    def even(p):
        return sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0

    orbit = {cycle(p) for p in permutations(range(5)) if even(p)}
    cycles = {cycle(p) for p in permutations(range(5))}
    assert len(orbit) == 6 and len(cycles) == 12 and all((1023 ^ x in cycles) and (1023 ^ x not in orbit) for x in orbit)
    free = [x for x in subsets_of_size(10, 5) if not any(x & s == s for s in stars)]
    bonds = Matroid.graphic(edges).dual()
    assert set(free) == {x for x in subsets_of_size(10, 5) if bonds.is_independent(x)}
    m = Matroid(10, [x for x in free if x not in orbit])
    assert m.is_isomorphic(named("B11"))
    expected = {x for x in free if 1023 ^ x in set(free) and x not in cycles}
    assert valid_splits(m) == expected and len(expected) == 180
