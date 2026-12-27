from fractions import Fraction as F
from itertools import pairwise, product

import pytest

from trailcore import Matroid, named
from trailcore.bits import members
from trailcore.systems import (
    colouring,
    covered,
    is_polymatroid,
    is_proper,
    knapsack,
    path_graph,
    system,
    transducer_graph,
    transducer_pair,
)
from trailcore.weights import koenig_weights


def refuted(d, n=2):
    pair = transducer_pair(d)
    if pair is None:
        return False
    graph = transducer_graph(*pair, d, n)
    assert covered(graph, d, n) and colouring(graph, d, n) is None
    more = colouring(graph, d, n + 1)
    assert more is not None and is_proper(graph, more, d)
    return True


def test_all_two_type_systems_with_small_entries():
    count = 0
    for heights in product(range(4), repeat=4):
        if heights[0] == 0 or heights[1] < 0 or any(a < b for a, b in pairwise(heights)):
            continue
        for p in range(1, 5):
            d = frozenset((x, y) for x in range(p) for y in range(heights[x] + 1)) | {(1, 0)}
            assert refuted(d) == (not is_polymatroid(d))
            count += 1
    assert count > 50


def test_matroids_are_the_convex_zero_one_systems():
    m = named("M(K4)")
    vectors = [tuple(int(e in members(b)) for e in range(6)) for b in m.bases]
    assert is_polymatroid(system(vectors)) and transducer_pair(system(vectors)) is None
    d = system([(1, 0, 0), (0, 1, 1)])  # a and {b, c}: not a matroid
    assert not is_polymatroid(d) and refuted(d) and refuted(d, 3)
    assert is_polymatroid(
        system([tuple(int(i in c) for i in range(4)) for c in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3))])
    )
    assert Matroid.uniform(2, 4).rank == 2


def test_vector_bin_packing():
    # two resources; items (1/2, 1/4), (1/4, 1/2)
    d = knapsack([((F(1, 2), F(1, 4)), 1), ((F(1, 4), F(1, 2)), 1)], 2)
    assert (1, 1) in d and (2, 0) in d and (2, 1) not in d
    assert is_polymatroid(d) and not refuted(d)
    d = knapsack([((F(1, 2), F(1, 5)), 1), ((F(1, 4), F(1, 4)), 1)], 2)
    assert is_polymatroid(d) != refuted(d)
    assert refuted(knapsack([((3, 1, 1), 3), ((1, 1, 2), 4)], 3))


def test_agreement_with_the_one_dimensional_criterion():
    values = sorted({F(p, q) for q in range(1, 9) for p in range(1, q + 1) if F(p, q) >= F(1, 5)})
    for a in values:
        for b in values:
            if a > b:
                d = knapsack([((a, b), 1)], 2)
                assert koenig_weights([a, b]).koenig == is_polymatroid(d) == (transducer_pair(d) is None)


def test_a_hand_made_graph():
    d = system([(2, 2, 0), (1, 1, 1)])
    graph = [("u", "m", 2), ("w", "m", 2), ("n", "x", 2), ("n", "y", 2)]
    graph += [("u", "x", 0), ("w", "y", 0), ("u", "y", 1), ("w", "x", 1)] * 3
    assert covered(graph, d, 2) and colouring(graph, d, 2) is None


def test_the_smallest_system_with_a_hole():
    d = frozenset(x for x in product(range(4), repeat=3) if sum(x) <= 3 and x != (1, 1, 1))
    assert not is_polymatroid(d) and transducer_pair(d) is None
    graph = [("l1", "r1", 0)] * 2 + [("l0", "r2", 0)] + [("l1", "r2", 0)] * 2
    graph += [(f"f{i}", "r0", 0) for i in range(3)] + [("l0", "r2", 1)] * 3 + [("l1", "r0", 1)] * 2
    graph += [(f"g{i}", "r1", 1) for i in range(3)] + [("l0", "r1", 2), ("l0", "r0", 2)]
    assert covered(graph, d, 2) and colouring(graph, d, 2) is None


def test_a_gap_in_the_middle_of_an_edge():
    points = [(j, 6 - j) for j in (0, 1, 2, 4, 5, 6)]
    d = system([*points, *((x, 5 - x) for x in range(6))])
    assert (3, 3) not in d and transducer_pair(d) is None
    graph = path_graph((0, 6), 0, 1, 2, d)
    assert covered(graph, d, 2) and colouring(graph, d, 2) is None
    more = colouring(graph, d, 3)
    assert more is not None and is_proper(graph, more, d)


def test_validation():
    with pytest.raises(ValueError):
        system([(2, 0)])
    with pytest.raises(ValueError):
        knapsack([((1, 0), 1)], 2)
    with pytest.raises(ValueError):
        transducer_graph((1, 0), (0, 1), system([(1, 0), (0, 1)]))
